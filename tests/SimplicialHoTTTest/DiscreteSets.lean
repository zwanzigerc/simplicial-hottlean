/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.PathTypes.VerticalFibration

/-!
# Discrete simplicial sets

A simplicial set is discrete (`IsDiscreteSSet`) if any two simplicial operators between the same
dimensions act on it in the same way. Then every operator acts bijectively, and the simplicial set
is isomorphic to the constant simplicial set on its vertices (`IsDiscreteSSet.toVertices`); constant
simplicial sets are discrete. Equivalently, every map from a standard simplex to it is constant
(`IsDiscreteSSet.comp_eq_comp`, `IsDiscreteSSet.of_comp_eq_comp`).

Discrete simplicial sets are closed under the constructions that the type formers of a universe of
Kan fibrations use: pullbacks (`IsDiscreteSSet.of_isPullback`), objects of vertical paths
(`IsDiscreteSSet.paths`) and dependent products (`IsDiscreteSSet.of_adjunction`). For the last two,
let `Z` be the pullback of a map `p : X ⟶ Y` to a standard simplex, with `Y` discrete. A map from
`Z` to a discrete simplicial set depends only on the projection to `X`
(`IsDiscreteSSet.comp_eq_comp_of_isPullback`), because two vertices of `Z` over the same vertex of
`X` lie on a common section of the projection to the standard simplex.

The negative controls `SimplicialHoTTTest.DiscreteUniverse` and `SimplicialHoTTTest.DiscreteTower`
use these lemmas for universes whose codes and terms form discrete simplicial sets.

## Main definitions

* `IsDiscreteSSet`: a simplicial set on which any two operators between the same dimensions act in
  the same way.
* `IsDiscreteSSet.toVertices`: the isomorphism of a discrete simplicial set with the constant
  simplicial set on its vertices.

## Main results

* `IsDiscreteSSet.of_isPullback`, `IsDiscreteSSet.paths`, `IsDiscreteSSet.of_adjunction`: closure
  under pullbacks, objects of vertical paths and dependent products.
* `IsDiscreteSSet.fibration`: a map from a Kan complex to a discrete simplicial set is a Kan
  fibration.
* `IsDiscreteSSet.isPullback_toVertices`: a map of discrete simplicial sets is a pullback of the map
  of constant simplicial sets on its vertices.
-/

universe u

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
open CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen Simplicial

noncomputable section

namespace SimplicialHoTT

/-- A simplicial set is discrete if any two simplicial operators between the same dimensions act on
it in the same way. Up to isomorphism these are the constant simplicial sets
(`IsDiscreteSSet.isIso_toVertices`). -/
def IsDiscreteSSet (X : SSet.{u}) : Prop :=
  ∀ ⦃n m : SimplexCategoryᵒᵖ⦄ (f g : n ⟶ m) (x : X.obj n), X.map f x = X.map g x

/-- Constant simplicial sets are discrete. -/
theorem isDiscreteSSet_const (S : Type u) :
    IsDiscreteSSet ((Functor.const SimplexCategoryᵒᵖ).obj S) :=
  fun _ _ _ _ _ ↦ rfl

/-- The terminal simplicial set is discrete. -/
theorem isDiscreteSSet_terminal : IsDiscreteSSet (⊤_ SSet.{u}) := by
  intro n m f g x
  apply (SSet.yonedaEquiv (n := m.unop)).symm.injective
  exact terminalIsTerminal.hom_ext _ _

/-- The constant simplicial set functor sends pullback squares of sets to pullback squares. -/
theorem isPullback_const {P S T Q : Type u} {t : P ⟶ S} {l : P ⟶ T} {r : S ⟶ Q} {b : T ⟶ Q}
    (h : IsPullback t l r b) :
    IsPullback ((Functor.const SimplexCategoryᵒᵖ).map t) ((Functor.const SimplexCategoryᵒᵖ).map l)
      ((Functor.const SimplexCategoryᵒᵖ).map r) ((Functor.const SimplexCategoryᵒᵖ).map b) :=
  IsPullback.of_forall_isPullback_app fun _ ↦ h

namespace IsDiscreteSSet

variable {E T X Y Z : SSet.{u}}

/-- An operator from a dimension to itself acts as the identity. -/
theorem map_self (hX : IsDiscreteSSet X) {n : SimplexCategoryᵒᵖ} (f : n ⟶ n) (x : X.obj n) :
    X.map f x = x := by
  rw [hX f (𝟙 n), X.map_id_apply]

/-- Every operator acts injectively: an operator in the opposite direction acts as its inverse. -/
theorem map_injective (hX : IsDiscreteSSet X) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    Function.Injective (X.map f) := by
  have h (x : X.obj n) : X.map (SimplexCategory.const n.unop m.unop 0).op (X.map f x) = x := by
    rw [← X.map_comp_apply, hX.map_self]
  exact Function.LeftInverse.injective h

/-- A simplicial set with two jointly injective maps to discrete simplicial sets is discrete. -/
theorem of_jointly_injective (hY : IsDiscreteSSet Y) (hZ : IsDiscreteSSet Z) (f : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ n (x y : X.obj n), f.app n x = f.app n y → g.app n x = g.app n y → x = y) :
    IsDiscreteSSet X := by
  intro n m a b x
  apply h
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hY a b]
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hZ a b]

/-- A pullback of discrete simplicial sets is discrete. The base may be any simplicial set. -/
theorem of_isPullback {f : Z ⟶ X} {g : Z ⟶ Y} {p : X ⟶ T} {q : Y ⟶ T} (h : IsPullback f g p q)
    (hX : IsDiscreteSSet X) (hY : IsDiscreteSSet Y) : IsDiscreteSSet Z :=
  of_jointly_injective hX hY f g fun n _ _ ↦
    Types.ext_of_isPullback (h.map ((evaluation _ _).obj n))

/-! ## Maps from standard simplices -/

/-- A map from a standard simplex to a discrete simplicial set is constant: its composites with any
two maps into the standard simplex agree. -/
theorem comp_eq_comp (hX : IsDiscreteSSet X) {n : SimplexCategory} (h : SSet.stdSimplex.obj n ⟶ X)
    (f g : T ⟶ SSet.stdSimplex.obj n) : f ≫ h = g ≫ h := by
  have e (m : SimplexCategoryᵒᵖ) (x : (SSet.stdSimplex.obj n).obj m) :
      h.app m x = X.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv h) := by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply h]
    rfl
  ext m x
  exact (e m _).trans ((hX _ _ _).trans (e m _).symm)

/-- A simplicial set is discrete if every map to it from a standard simplex has equal composites
with any two maps from another standard simplex. -/
theorem of_comp_eq_comp
    (h : ∀ ⦃n m : SimplexCategory⦄ (x : SSet.stdSimplex.obj n ⟶ X)
      (f g : SSet.stdSimplex.obj m ⟶ SSet.stdSimplex.obj n), f ≫ x = g ≫ x) : IsDiscreteSSet X := by
  intro n m f g x
  have := congrArg SSet.yonedaEquiv
    (h (SSet.yonedaEquiv.symm x) (SSet.stdSimplex.map f.unop) (SSet.stdSimplex.map g.unop))
  rwa [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- Two maps from a standard simplex to a discrete simplicial set are equal if they agree after
composition with a map from a nonempty simplicial set. -/
theorem hom_ext (hY : IsDiscreteSSet Y) {n : SimplexCategory} {a b : SSet.stdSimplex.obj n ⟶ Y}
    (f : X ⟶ SSet.stdSimplex.obj n) (x : X _⦋0⦌) (h : f ≫ a = f ≫ b) : a = b := by
  rw [← Category.id_comp a, ← Category.id_comp b, hY.comp_eq_comp a _ (SSet.const x ≫ f),
    hY.comp_eq_comp b _ (SSet.const x ≫ f), Category.assoc, Category.assoc, h]

/-- Two maps to a discrete simplicial set are equal if they agree on vertices. -/
theorem ext_vertices (hY : IsDiscreteSSet Y) {f g : X ⟶ Y}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext m x
  apply hY.map_injective (SimplexCategory.const ⦋0⦌ m.unop 0).op
  exact (NatTrans.naturality_apply f _ x).symm.trans
    ((h _).trans (NatTrans.naturality_apply g _ x))

/-- Let `Z` be the pullback of `p : X ⟶ Y` to a standard simplex, with `Y` discrete. The composites
of a map from `Z` to a discrete simplicial set with two maps into `Z` agree if the two maps have
the same projection to `X`. It is enough to compare vertices of `Z`. Two vertices over the same
vertex `v` of `X` lie on the section of the projection to the standard simplex whose projection to
`X` is constant at `v`, and a map from a standard simplex to a discrete simplicial set is
constant. -/
theorem comp_eq_comp_of_isPullback (hE : IsDiscreteSSet E) (hY : IsDiscreteSSet Y)
    {n : SimplexCategory} {a : Z ⟶ SSet.stdSimplex.obj n} {q : Z ⟶ X}
    {b : SSet.stdSimplex.obj n ⟶ Y} {p : X ⟶ Y} (h : IsPullback a q b p) (F : Z ⟶ E)
    {t u : T ⟶ Z} (e : t ≫ q = u ≫ q) : t ≫ F = u ≫ F := by
  refine hE.ext_vertices fun x ↦ ?_
  -- The section `ℓ` of `a` that is constant at the common projection `v` of the two vertices.
  let v := q.app _ (t.app _ x)
  have hv : 𝟙 _ ≫ b = SSet.const v ≫ p := by
    rw [hY.comp_eq_comp b (𝟙 _) (SSet.const (a.app _ (t.app _ x))), SSet.const_comp,
      SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) _)
  let ℓ : SSet.stdSimplex.obj n ⟶ Z := h.lift (𝟙 _) (SSet.const v) hv
  have hℓ (z : Z _⦋0⦌) (hz : q.app _ z = v) : ℓ.app _ (a.app _ z) = z :=
    Types.ext_of_isPullback (h.map ((evaluation _ _).obj _))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (h.lift_fst ..) _) _)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (h.lift_snd ..) _) _).trans (by simp [hz]))
  -- `F` takes the same value at the two vertices, because `ℓ ≫ F` is constant.
  calc F.app _ (t.app _ x) = F.app _ (ℓ.app _ (a.app _ (t.app _ x))) := congrArg _ (hℓ _ rfl).symm
    _ = F.app _ (ℓ.app _ (a.app _ (u.app _ x))) := ConcreteCategory.congr_hom
      (NatTrans.congr_app (hE.comp_eq_comp (ℓ ≫ F) (t ≫ a) (u ≫ a)) _) x
    _ = F.app _ (u.app _ x) :=
      congrArg _ (hℓ _ (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x).symm)

/-- A map from the product of a standard simplex and `X` to a discrete simplicial set is constant
along the standard simplex. -/
theorem whiskerRight_comp_eq (hE : IsDiscreteSSet E) {n : SimplexCategory}
    (F : SSet.stdSimplex.obj n ⊗ X ⟶ E) (f g : T ⟶ SSet.stdSimplex.obj n) :
    f ▷ X ≫ F = g ▷ X ≫ F := by
  have h : IsPullback (fst (SSet.stdSimplex.obj n) X) (snd _ _) (terminal.from _)
      (terminal.from _) :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) terminalIsTerminal
  exact hE.comp_eq_comp_of_isPullback isDiscreteSSet_terminal h F
    (by rw [whiskerRight_snd, whiskerRight_snd])

/-! ## Dependent products and vertical paths -/

/-- Dependent products along `p : X ⟶ Y`, the values of a right adjoint of pullback along `p`, are
discrete if `Y` and the total space of the family are. The simplicial set `X` need not be
discrete. -/
theorem of_adjunction {p : X ⟶ Y} (hY : IsDiscreteSSet Y) {P : Over X ⥤ Over Y}
    (adj : Over.pullback p ⊣ P) {Q : Over X} (hQ : IsDiscreteSSet Q.left) :
    IsDiscreteSSet (P.obj Q).left := by
  apply of_comp_eq_comp
  intro n m x f g
  -- The two restrictions of `x` lie over the same map to `Y`; their transposes are maps from a
  -- pullback of `p` that agree by `comp_eq_comp_of_isPullback`.
  let b := x ≫ (P.obj Q).hom
  have hb : f ≫ b = g ≫ b := hY.comp_eq_comp b f g
  let x' : Over.mk b ⟶ P.obj Q := Over.homMk x
  let f' : Over.mk (f ≫ b) ⟶ Over.mk b := Over.homMk f
  let g' : Over.mk (f ≫ b) ⟶ Over.mk b := Over.homMk g hb.symm
  have h : f' ≫ x' = g' ≫ x' := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm]
    apply Over.OverMorphism.ext
    refine hQ.comp_eq_comp_of_isPullback hY (IsPullback.of_hasPullback b p) _ ?_
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  exact congrArg (·.left) h

/-- The object of vertical paths of a map from a discrete simplicial set is discrete. -/
theorem paths (hE : IsDiscreteSSet E) (p : E ⟶ Y) : IsDiscreteSSet (Vertical.paths p) := by
  apply of_comp_eq_comp
  intro n m x f g
  apply Labelled.RelativePath.ext
  · rw [Category.assoc, Category.assoc]
    exact hE.comp_eq_comp _ f g
  · rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    exact hE.whiskerRight_comp_eq _ f g

/-! ## Fibrations -/

/-- A map from a Kan complex to a discrete simplicial set is a Kan fibration: a filler of a horn in
the source lies over the given simplex of the target, because the two agree at a vertex. -/
theorem fibration [SSet.KanComplex E] (hY : IsDiscreteSSet Y) (p : E ⟶ Y) : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling t
  let x : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.const (n + 1) i _, by
      obtain ⟨j, hj⟩ := exists_ne i
      refine (SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hj, ?_⟩
      rintro ⟨k, rfl⟩
      exact hj rfl⟩
  exact ⟨⟨⟨l, hl.symm, hY.hom_ext Λ[n + 1, i].ι x (by rw [← sq.w, hl, Category.assoc])⟩⟩⟩

/-! ## Comparison with constant simplicial sets -/

/-- The map from a discrete simplicial set to the constant simplicial set on its vertices that sends
a simplex to its first vertex. It is an isomorphism (`isIso_toVertices`). -/
def toVertices (hX : IsDiscreteSSet X) :
    X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌) where
  app n := X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op
  naturality n m f := by
    ext x
    change X.map _ (X.map f x) = X.map _ x
    rw [← X.map_comp_apply]
    exact hX _ _ x

/-- A discrete simplicial set is isomorphic to the constant simplicial set on its vertices. -/
theorem isIso_toVertices (hX : IsDiscreteSSet X) : IsIso hX.toVertices := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  refine (isIso_iff_bijective _).mpr ⟨hX.map_injective _, fun x ↦
    ⟨X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x, ?_⟩⟩
  change X.map _ (X.map _ x) = x
  rw [← X.map_comp_apply, hX.map_self]

/-- A map of discrete simplicial sets is a pullback of the map of constant simplicial sets given by
its action on vertices. -/
theorem isPullback_toVertices (hX : IsDiscreteSSet X) (hY : IsDiscreteSSet Y) (f : X ⟶ Y) :
    IsPullback hX.toVertices f ((Functor.const SimplexCategoryᵒᵖ).map (f.app _))
      hY.toVertices := by
  have := hX.isIso_toVertices
  have := hY.isIso_toVertices
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  ext n x
  exact NatTrans.naturality_apply f _ x

end IsDiscreteSSet

end SimplicialHoTT
