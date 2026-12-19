/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Π-clans presented in an ambient category with pullbacks

A Π-clan is presented here by a class `R` of display maps and a class `O` of contexts in an
ambient category `C` with all pullbacks. Use the ambient slices to present full subcategories. A
`PiPreclan R` asks that the displays contain the isomorphisms, be closed under composition and
stable under pullback along any map, and have dependent products along every display, given as
data (`Products`): a partial right adjoint to pullback. The product adjunction tests against
*all* arrows into the base, as in Hua–Xu, Definitions 3.2 and 3.3. No lifting structure is
imposed on slice maps. A `PiClan R O` adds that the terminal object is a context, that the map
from a context to it is a display, and that the domain of a display into a context is a context.

For such a presentation, the displays between contexts (`PiClan.arrows`) contain the isomorphisms
and are closed under composition and stable under pullback in the full subcategory of contexts,
which has a terminal object; `PiClan.homEquiv` is the product adjunction in its slices, natural
in both variables. A model category with dependent products along fibrations gives a
presentation whose displays are the fibrations and whose contexts are the fibrant objects
(`ofModel`).

Our `PiClan R O` carries Π as data and tests it against every arrow of the slice. HoTTLean pull
request #178 has instead `CategoryTheory.PiClan R`, a `Prop`-valued class on a morphism property.
The bridge in `interop/pr178` proves `CategoryTheory.PiClan KanDisplay`, for the Kan complexes
and all Kan fibrations between them, by a construction that works for any presentation
`PiClan R O`; `docs/PR178.md` records the correspondence.

## Main definitions

* `displays`: the objects of a slice whose structure map is a display.
* `Products`: dependent products along a map, as a partial right adjoint to pullback.
* `PiPreclan`, `PiClan`: presentations of a π-preclan and of a Π-clan.
* `ofAdjunction`: dependent products given by a right adjoint to pullback that preserves
  displays.
* `fibrantContexts`, `ofModel`: the presentation given by a model category with dependent products
  along its fibrations.
* `PiClan.arrows`: the displays between contexts.
* `PiClan.unitContext`, `PiClan.contextsOver`, `PiClan.inclusion`, `PiClan.reindex`: the
  terminal context, the slices of contexts, the inclusion of the displays into them, and pullback
  along a display between them.

## Main results

* `PiClan.isTerminal`, `PiClan.from_terminal`: the unit context is terminal, and maps to it are
  displays.
* `PiClan.exists_pullback`, `PiClan.stable`, `PiClan.iso_mem`, `PiClan.comp_mem`: pullbacks of
  displays between contexts, and the closure properties of these displays.
* `PiClan.context_pullback`, `PiClan.context_product`: the pullback of a context along a display,
  and the dependent product of a display along a display into a context, are contexts.
* `PiClan.homEquiv`, `PiClan.homEquiv_left`, `PiClan.homEquiv_right`: the product adjunction in
  the slices of contexts, natural in both variables.

## References

* Hua and Xu, *Polynomial Functors in π-clans for the Semantics of Type Theory*,
  arXiv:2602.05689, Definitions 3.2 and 3.3.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace SimplicialHoTT.ClanPresentation
universe u v

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The displays over `B`: the objects of the slice over `B` whose structure map is in `R`. -/
def displays (R : MorphismProperty C) (B : C) : ObjectProperty (Over B) :=
  fun X => R X.hom

/-- The partial right adjoint in the ambient slices, including naturality
in the arbitrary test arrow T and in the display Q. -/
structure Products (R : MorphismProperty C) {X Y : C} (p : X ⟶ Y) where
  /-- The dependent product `Π_p`, from displays over `X` to displays over `Y`. -/
  push : (displays R X).FullSubcategory ⥤ (displays R Y).FullSubcategory
  /-- The adjunction bijection between maps `p* T ⟶ Q` over `X` and maps `T ⟶ Π_p Q` over `Y`,
  for every object `T` of the slice over `Y` and every display `Q` over `X`. -/
  transpose (T : Over Y) (Q : (displays R X).FullSubcategory) :
    ((Over.pullback p).obj T ⟶ Q.obj) ≃ (T ⟶ (push.obj Q).obj)
  /-- Naturality of `transpose` in the test arrow `T`. -/
  left {S T : Over Y} (f : S ⟶ T) (Q : (displays R X).FullSubcategory)
    (g : (Over.pullback p).obj T ⟶ Q.obj) :
    transpose S Q ((Over.pullback p).map f ≫ g) = f ≫ transpose T Q g
  /-- Naturality of `transpose` in the display `Q`. -/
  right (T : Over Y) {Q Q' : (displays R X).FullSubcategory}
    (g : (Over.pullback p).obj T ⟶ Q.obj) (h : Q ⟶ Q') :
    transpose T Q' (g ≫ h.hom) = transpose T Q g ≫ (push.map h).hom

/-- A presentation of a π-preclan in an ambient category with all pullbacks. -/
structure PiPreclan (R : MorphismProperty C) where
  /-- Isomorphisms are displays. -/
  iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → R f
  /-- Displays are closed under composition. -/
  comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), R f → R g → R (f ≫ g)
  /-- A pullback of a display along any map is a display. -/
  baseChange : ∀ {X Y T P : C} {p : X ⟶ Y} {f : T ⟶ Y} {s : P ⟶ X} {r : P ⟶ T},
    IsPullback s r p f → R p → R r
  /-- Dependent products along every display. -/
  products : ∀ {X Y : C} (p : X ⟶ Y), R p → Products R p

/-- Restrict to the full subcategory on O. The closure condition ensures
that the domains of all displays over these contexts are again contexts. -/
structure PiClan (R : MorphismProperty C) (O : ObjectProperty C) [HasTerminal C]
    extends PiPreclan R where
  /-- The terminal object is a context. -/
  terminalObj : O (⊤_ C)
  /-- The map from a context to the terminal object is a display. -/
  toTerminal : ∀ {X : C}, O X → R (terminal.from X)
  /-- The domain of a display into a context is a context. -/
  domain : ∀ {X Y : C} {p : X ⟶ Y}, O Y → R p → O X

/-- Dependent products along `p` given by a right adjoint `P` to pullback along `p` on the whole
slice that sends displays to displays: `push` restricts `P` to the displays and `transpose` is the
bijection of the adjunction. -/
def ofAdjunction (R : MorphismProperty C) {X Y : C} (p : X ⟶ Y)
    (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P)
    (h : ∀ Q : Over X, R Q.hom → R (P.obj Q).hom) : Products R p where
  push := (displays R Y).lift ((displays R X).ι ⋙ P) (fun Q => h Q.obj Q.property)
  transpose T Q := adj.homEquiv T Q.obj
  left f _Q g := adj.homEquiv_naturality_left f g
  right _T {_ _} g h := adj.homEquiv_naturality_right g h.hom

section Model
variable {D : Type u} [Category.{v} D] [ModelCategory D]

/-- The fibrant objects of a model category, as contexts. -/
def fibrantContexts : ObjectProperty D := fun X => IsFibrant X

/-- The presentation of a Π-clan given by a model category `D` with dependent products `push`
along its fibrations: the displays are the fibrations and the contexts the fibrant objects. -/
def ofModel (push : ∀ {X Y : D} (p : X ⟶ Y), Fibration p → Products (fibrations D) p) :
    PiClan (fibrations D) fibrantContexts where
  iso f _ := (fibrations D).of_isIso f
  comp f g := (fibrations D).comp_mem f g
  baseChange h := (fibrations D).of_isPullback h
  products p hp := push p ((fibration_iff _).mpr hp)
  terminalObj := by
    change Fibration (terminal.from (⊤_ D))
    rw [Subsingleton.elim (terminal.from (⊤_ D)) (𝟙 (⊤_ D))]
    exact (fibration_iff _).mpr ((fibrations D).of_isIso _)
  toTerminal hx := (fibration_iff _).mp hx
  domain {X Y p} hy hp := by
    have : Fibration p := (fibration_iff _).mpr hp
    have : IsFibrant Y := hy
    exact isFibrant_of_fibration p

end Model

namespace PiClan
variable [HasTerminal C] {O : ObjectProperty C} {R : MorphismProperty C}
  (M : PiClan R O) {X Y : C}

/-- Displays between contexts, with no structure on the maps between them. -/
abbrev arrows (R : MorphismProperty C) (O : ObjectProperty C) :
    MorphismProperty O.FullSubcategory := R.inverseImage O.ι

/-- The terminal object of `C`, as a context. -/
def unitContext : O.FullSubcategory := ⟨⊤_ C, M.terminalObj⟩

/-- The unit context is terminal in the full subcategory of contexts. -/
def isTerminal : IsTerminal M.unitContext := by
  letI (X : O.FullSubcategory) : Unique (X ⟶ M.unitContext) :=
    ⟨⟨ObjectProperty.homMk (terminal.from X.obj)⟩,
      fun _ => ObjectProperty.hom_ext _ (terminalIsTerminal.hom_ext _ _)⟩
  exact IsTerminal.ofUnique _

theorem from_terminal (X : O.FullSubcategory) :
    arrows R O (M.isTerminal.from X) := by
  change R ((M.isTerminal.from X).hom)
  rw [terminalIsTerminal.hom_ext (M.isTerminal.from X).hom (terminal.from X.obj)]
  exact M.toTerminal X.property

include M in
theorem exists_pullback {A B T : O.FullSubcategory} (p : A ⟶ B) (f : T ⟶ B)
    (hp : arrows R O p) :
    ∃ (P : O.FullSubcategory) (s : P ⟶ A) (r : P ⟶ T),
      IsPullback s r p f ∧ arrows R O r := by
  have h := IsPullback.of_hasPullback p.hom f.hom
  have hr := M.baseChange h hp
  let P : O.FullSubcategory := ⟨pullback p.hom f.hom, M.domain T.property hr⟩
  refine ⟨P, ObjectProperty.homMk (pullback.fst _ _), ObjectProperty.homMk (pullback.snd _ _),
    ?_, hr⟩
  exact IsPullback.of_map_of_faithful O.ι h

include M in
theorem stable : (arrows R O).IsStableUnderBaseChange := by
  constructor
  intro T A P B f p s r h hp
  obtain ⟨P', s', r', h', hr⟩ := M.exists_pullback p f hp
  let e := h.isoIsPullback _ _ h'
  have hcomp : e.hom ≫ r' = r := h.isoIsPullback_hom_snd _ _ h'
  rw [← hcomp]
  exact M.comp (O.ι.map e.hom) r'.hom (M.iso _ (by infer_instance)) hr

include M in
theorem iso_mem {A B : O.FullSubcategory} (i : A ⟶ B) [IsIso i] :
    arrows R O i := M.iso (O.ι.map i) (by infer_instance)

include M in
theorem comp_mem {A B D : O.FullSubcategory} (i : A ⟶ B) (j : B ⟶ D) :
    arrows R O i → arrows R O j → arrows R O (i ≫ j) :=
  M.comp i.hom j.hom

/-- A slice of the full subcategory, presented by arrows in C with domain in O. -/
def contextsOver (O : ObjectProperty C) (Y : C) : ObjectProperty (Over Y) :=
  fun T => O T.left

include M in
/-- The ambient pullback of a test T along a display is again a context.
There is no display condition on T. -/
theorem context_pullback (p : X ⟶ Y) (hp : R p)
    (T : (contextsOver O Y).FullSubcategory) :
    O ((Over.pullback p).obj T.obj).left := by
  exact M.domain T.property
    (M.baseChange (IsPullback.of_hasPullback T.obj.hom p).flip hp)

/-- The dependent product stays in the context category. -/
theorem context_product (hY : O Y) (p : X ⟶ Y) (hp : R p)
    (Q : (displays R X).FullSubcategory) :
    O (((M.products p hp).push.obj Q).obj.left) :=
  M.domain hY ((M.products p hp).push.obj Q).property

/-- The inclusion of displays into the full slice on contexts. -/
def inclusion (hY : O Y) : (displays R Y).FullSubcategory ⥤
    (contextsOver O Y).FullSubcategory :=
  (contextsOver O Y).lift (displays R Y).ι (fun Q => M.domain hY Q.property)

/-- Pullback along a display `p : X ⟶ Y`, from contexts over `Y` to contexts over `X`; the
ambient pullback of a context is a context (`context_pullback`). -/
def reindex (p : X ⟶ Y) (hp : R p) :
    (contextsOver O Y).FullSubcategory ⥤ (contextsOver O X).FullSubcategory :=
  (contextsOver O X).lift ((contextsOver O Y).ι ⋙ Over.pullback p)
    (fun T => M.context_pullback p hp T)

/-- The restricted hom equivalence in the full subcategory: for a display `p : X ⟶ Y` into a
context `Y`, maps from the pullback `p* T` to `Q` over `X` correspond to maps from `T` to `Π_p Q`
over `Y`, for every context `T` over `Y` (not only displays) and every display `Q` over `X`. It
is natural in `T` (`homEquiv_left`) and in `Q` (`homEquiv_right`). -/
def homEquiv (hY : O Y) (p : X ⟶ Y) (hp : R p)
    (T : (contextsOver O Y).FullSubcategory) (Q : (displays R X).FullSubcategory) :
    ((M.reindex p hp).obj T ⟶ (M.inclusion (M.domain hY hp)).obj Q) ≃
      (T ⟶ (M.inclusion hY).obj ((M.products p hp).push.obj Q)) where
  toFun f := ObjectProperty.homMk ((M.products p hp).transpose T.obj Q f.hom)
  invFun f := ObjectProperty.homMk (((M.products p hp).transpose T.obj Q).symm f.hom)
  left_inv f := ObjectProperty.hom_ext _
      (((M.products p hp).transpose T.obj Q).symm_apply_apply f.hom)
  right_inv f := ObjectProperty.hom_ext _
      (((M.products p hp).transpose T.obj Q).apply_symm_apply f.hom)

theorem homEquiv_left (hY : O Y) (p : X ⟶ Y) (hp : R p)
    {S T : (contextsOver O Y).FullSubcategory} (f : S ⟶ T)
    (Q : (displays R X).FullSubcategory)
    (g : (M.reindex p hp).obj T ⟶ (M.inclusion (M.domain hY hp)).obj Q) :
    M.homEquiv hY p hp S Q ((M.reindex p hp).map f ≫ g) = f ≫ M.homEquiv hY p hp T Q g :=
  ObjectProperty.hom_ext _ ((M.products p hp).left f.hom Q g.hom)

theorem homEquiv_right (hY : O Y) (p : X ⟶ Y) (hp : R p)
    (T : (contextsOver O Y).FullSubcategory) {Q Q' : (displays R X).FullSubcategory}
    (g : (M.reindex p hp).obj T ⟶ (M.inclusion (M.domain hY hp)).obj Q) (f : Q ⟶ Q') :
    M.homEquiv hY p hp T Q' (g ≫ (M.inclusion (M.domain hY hp)).map f) =
      M.homEquiv hY p hp T Q g ≫ (M.inclusion hY).map ((M.products p hp).push.map f) :=
  ObjectProperty.hom_ext _ ((M.products p hp).right T.obj g.hom f)

end PiClan

end SimplicialHoTT.ClanPresentation
