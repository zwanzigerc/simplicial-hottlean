import Labelled.Classification
import SimplicialHoTT.PiClan.PiClan
import SimplicialHoTT.PiClan.GeneratorLifts

/-!
# Algebraic universes in the Kan clan

Hua–Xu, Definitions 2.1 and 4.1. The base is the full subcategory of
Kan complexes. All Kan fibrations between these objects are displays.
Only the small ones need to be classified by the chosen universe.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C]

structure AlgebraicUniverse (R : MorphismProperty C) where
  Tm : C
  Ty : C
  tp : Tm ⟶ Ty
  display : R tp
  ext {Γ : C} (A : Γ ⟶ Ty) : C
  var {Γ : C} (A : Γ ⟶ Ty) : ext A ⟶ Tm
  disp {Γ : C} (A : Γ ⟶ Ty) : ext A ⟶ Γ
  cartesian {Γ : C} (A : Γ ⟶ Ty) : IsPullback (var A) (disp A) tp A

def Classified {R : MorphismProperty C} (U : AlgebraicUniverse R)
    {E B : C} (p : E ⟶ B) : Prop :=
  ∃ (χ : B ⟶ U.Ty) (t : E ⟶ U.Tm), IsPullback t p U.tp χ

namespace PiClan
variable [HasPullbacks C] [HasTerminal C] {R : MorphismProperty C} {O : ObjectProperty C}
    (M : PiClan R O) {X Y : C} (p : X ⟶ Y) (hY : O Y) (hp : R p)

/-- Use the ambient chosen pullback, whose total object is a context. -/
def asUniverse (M : PiClan R O) (p : X ⟶ Y) (hY : O Y) (hp : R p) :
    AlgebraicUniverse (arrows R O) where
  Tm := ⟨X, M.domain hY hp⟩
  Ty := ⟨Y, hY⟩
  tp := ObjectProperty.homMk p
  display := hp
  ext {Γ} A := ⟨pullback p A.hom,
    M.domain Γ.property (M.baseChange (IsPullback.of_hasPullback _ _) hp)⟩
  var A := ObjectProperty.homMk (pullback.fst p A.hom)
  disp A := ObjectProperty.homMk (pullback.snd p A.hom)
  cartesian A := IsPullback.of_map_of_faithful O.ι (IsPullback.of_hasPullback p A.hom)

set_option backward.isDefEq.respectTransparency false in
theorem classified_iff {E B : O.FullSubcategory} (q : E ⟶ B) :
    Classified (M.asUniverse p hY hp) q ↔
      ∃ (χ : B.obj ⟶ Y) (t : E.obj ⟶ X), IsPullback t q.hom p χ := by
  constructor
  · rintro ⟨χ,t,h⟩
    let U := M.asUniverse p hY hp
    let e := (U.cartesian χ).isoIsPullback _ _ h
    refine ⟨χ.hom,t.hom,?_⟩
    have H : IsPullback (O.ι.map (U.var χ)) (O.ι.map (U.disp χ)) p χ.hom :=
      IsPullback.of_hasPullback p χ.hom
    refine H.of_iso (O.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (fun a => a.hom) ((U.cartesian χ).isoIsPullback_hom_fst _ _ h).symm
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (fun a => a.hom) ((U.cartesian χ).isoIsPullback_hom_snd _ _ h).symm
    · simp
    · simp
  · rintro ⟨χ,t,h⟩
    exact ⟨ObjectProperty.homMk χ, ObjectProperty.homMk t, IsPullback.of_map_of_faithful O.ι h⟩

end PiClan

abbrev Kan := (fibrantContexts (D := SSet.{v})).FullSubcategory
abbrev KanDisplay := PiClan.arrows (fibrations SSet.{v}) fibrantContexts

/-- Display membership is exactly admission of discrete horn-filler data.
Context morphisms are ordinary simplicial maps. -/
theorem display_iff {E B : Kan.{v}} (p : E ⟶ B) :
    KanDisplay p ↔ Nonempty (SimplicialLifts.Choices SimplicialLifts.horns (Arrow.mk p.hom)) :=
  (fibration_iff p.hom).symm.trans (SimplicialLifts.horns_iff (Arrow.mk p.hom)).symm

#print axioms PiClan.asUniverse
#print axioms PiClan.classified_iff
#print axioms display_iff
end ClanPresentation
