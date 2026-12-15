import SimplicialHoTT.PiClan.SimplicialPi

/-!
# Π-clans presented in an ambient category with pullbacks

Use the ambient slices to present full subcategories. The product
adjunction tests against *all* arrows into the base, as in Hua–Xu,
Definitions 3.2 and 3.3. No lifting structure is imposed on slice maps.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace ClanPresentation
universe u v

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

def displays (R : MorphismProperty C) (B : C) : ObjectProperty (Over B) :=
  fun X => R X.hom

/-- The partial right adjoint in the ambient slices, including naturality
in the arbitrary test arrow T and in the display Q. -/
structure Products (R : MorphismProperty C) {X Y : C} (p : X ⟶ Y) where
  push : (displays R X).FullSubcategory ⥤ (displays R Y).FullSubcategory
  transpose (T : Over Y) (Q : (displays R X).FullSubcategory) :
    ((Over.pullback p).obj T ⟶ Q.obj) ≃ (T ⟶ (push.obj Q).obj)
  left {S T : Over Y} (f : S ⟶ T) (Q : (displays R X).FullSubcategory)
    (g : (Over.pullback p).obj T ⟶ Q.obj) :
    transpose S Q ((Over.pullback p).map f ≫ g) = f ≫ transpose T Q g
  right (T : Over Y) {Q Q' : (displays R X).FullSubcategory}
    (g : (Over.pullback p).obj T ⟶ Q.obj) (h : Q ⟶ Q') :
    transpose T Q' (g ≫ h.hom) = transpose T Q g ≫ (push.map h).hom

/-- A presentation of a π-preclan in an ambient category with all pullbacks. -/
structure PiPreclan (R : MorphismProperty C) where
  iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → R f
  comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), R f → R g → R (f ≫ g)
  baseChange : ∀ {X Y T P : C} {p : X ⟶ Y} {f : T ⟶ Y} {s : P ⟶ X} {r : P ⟶ T},
    IsPullback s r p f → R p → R r
  products : ∀ {X Y : C} (p : X ⟶ Y), R p → Products R p

/-- Restrict to the full subcategory on O. The closure condition ensures
that the domains of all displays over these contexts are again contexts. -/
structure PiClan (R : MorphismProperty C) (O : ObjectProperty C) [HasTerminal C]
    extends PiPreclan R where
  terminalObj : O (⊤_ C)
  toTerminal : ∀ {X : C}, O X → R (terminal.from X)
  domain : ∀ {X Y : C} {p : X ⟶ Y}, O Y → R p → O X

def ofAdjunction (R : MorphismProperty C) {X Y : C} (p : X ⟶ Y)
    (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P)
    (h : ∀ Q : Over X, R Q.hom → R (P.obj Q).hom) : Products R p where
  push := (displays R Y).lift ((displays R X).ι ⋙ P) (fun Q => h Q.obj Q.property)
  transpose T Q := adj.homEquiv T Q.obj
  left f _Q g := adj.homEquiv_naturality_left f g
  right _T {_ _} g h := adj.homEquiv_naturality_right g h.hom

section Model
variable {D : Type u} [Category.{v} D] [ModelCategory D]

def fibrantContexts : ObjectProperty D := fun X => IsFibrant X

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

def unitContext : O.FullSubcategory := ⟨⊤_ C, M.terminalObj⟩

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

def reindex (p : X ⟶ Y) (hp : R p) :
    (contextsOver O Y).FullSubcategory ⥤ (contextsOver O X).FullSubcategory :=
  (contextsOver O X).lift ((contextsOver O Y).ι ⋙ Over.pullback p)
    (fun T => M.context_pullback p hp T)

/-- The restricted hom equivalence in the full subcategory. -/
def homEquiv (hY : O Y) (p : X ⟶ Y) (hp : R p)
    (T : (contextsOver O Y).FullSubcategory) (Q : (displays R X).FullSubcategory) :
    ((M.reindex p hp).obj T ⟶ (M.inclusion (M.domain hY hp)).obj Q) ≃
      (T ⟶ (M.inclusion hY).obj ((M.products p hp).push.obj Q)) where
  toFun f := ObjectProperty.homMk ((M.products p hp).transpose T.obj Q f.hom)
  invFun f := ObjectProperty.homMk (((M.products p hp).transpose T.obj Q).symm f.hom)
  left_inv f := ObjectProperty.hom_ext _ (((M.products p hp).transpose T.obj Q).symm_apply_apply f.hom)
  right_inv f := ObjectProperty.hom_ext _ (((M.products p hp).transpose T.obj Q).apply_symm_apply f.hom)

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

open scoped SSet.modelCategoryQuillen

/-- All Kan fibrations give a π-preclan on SSet. The full subcategory of
Kan complexes gives the π-clan including the terminal projection axiom. -/
def kan : PiClan (fibrations SSet.{v}) (fun X => SSet.KanComplex X) :=
  ofModel fun p hp => ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q hQ => (fibration_iff _).mp (ssetPi_fibration p Q hp ((fibration_iff _).mpr hQ)))

#print axioms PiClan.isTerminal
#print axioms PiClan.from_terminal
#print axioms PiClan.exists_pullback
#print axioms PiClan.stable
#print axioms PiClan.iso_mem
#print axioms PiClan.comp_mem
#print axioms PiClan.context_pullback
#print axioms PiClan.context_product
#print axioms PiClan.homEquiv
#print axioms PiClan.homEquiv_left
#print axioms PiClan.homEquiv_right
#print axioms kan

#print axioms ofAdjunction
#print axioms ofModel
end ClanPresentation
