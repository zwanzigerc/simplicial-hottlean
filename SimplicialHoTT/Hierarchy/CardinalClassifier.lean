import SimplicialHoTT.Geometry.UniverseKan
import SimplicialHoTT.Hierarchy.CardinalPi
import SimplicialHoTT.Hierarchy.CodeBound
import SimplicialHoTT.Hurewicz.PathTerms

/-!
# Labelled simplicial classifiers at variable cutoffs
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Model ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v
structure Classifier (κ : Cardinal.{v}) where
  base : SSet.{v}
  total : SSet.{v}
  p : total ⟶ base
  fibrant : SSet.KanComplex base
  classify {X Y : SSet.{v}} (f : X ⟶ Y) :
    KanBelow κ f ↔ ∃ (a : Y ⟶ base) (b : X ⟶ total), IsPullback b f p a
  codesIso : base ≅ Labelled.universeSet κ κ.ord.ToType

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ)

theorem small : KanBelow κ D.p :=
  (D.classify D.p).mpr ⟨_, _, IsPullback.id_horiz _⟩

def family : AlgebraicUniverse KanDisplay.{v} :=
  kan.asUniverse D.p D.fibrant ((fibration_iff _).mp D.small.1)

def ambient := displayOf D.p

theorem closed : D.ambient.Closed fibrantContexts where
  terms := D.family.Tm.property
  types := D.family.Ty.property
  extension h A := kan.domain h
    (kan.baseChange (D.ambient.disp_pullback A) D.family.display)

def universeOf : StructuredUniverse KanDisplay.{v} where
  toUnstructuredUniverse := D.closed.restrict
  morphismProperty := D.family.display

abbrev model := D.universeOf.toUnstructuredUniverse

theorem principal {X Y : Kan.{v}} (f : X ⟶ Y) :
    ClassifiedBy f D.universeOf ↔ KanBelow κ f.hom :=
  (kan.classified_iff D.p D.fibrant ((fibration_iff _).mp D.small.1) f).trans
    (D.classify f.hom).symm

theorem codes_lt (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)
    (n : SimplexCategoryᵒᵖ) : Cardinal.mk (D.base.obj n) < μ := by
  rw [Cardinal.mk_congr (D.codesIso.app n).toEquiv]
  exact Labelled.code_lt hκ hμ lt (Cardinal.mk_ord_toType κ) n

end Classifier

theorem KanBelow.mono {κ μ : Cardinal.{v}} {X Y : SSet.{v}} {p : X ⟶ Y}
    (h : KanBelow κ p) (le : κ ≤ μ) : KanBelow μ p :=
  ⟨h.1, fun n b => (h.2 n b).trans_le le⟩

namespace Direct

def classifier (κ : Cardinal.{v}) (h : κ.IsInaccessible) : Classifier κ where
  base := Labelled.universeSet κ κ.ord.ToType
  total := (Labelled.universal κ).total
  p := (Labelled.universal κ).proj
  fibrant := universe_kan h
  classify f := Labelled.universal_iff κ f
  codesIso := Iso.refl _

end Direct

end SimplicialHoTT
