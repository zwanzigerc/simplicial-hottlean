import SimplicialHoTT.Simplicial.Univalence.Univalence
import SimplicialHoTT.Simplicial.Univalence.PairFibration
import SimplicialHoTT.Univalence.CardinalClassifier
import SimplicialHoTT.Univalence.HigherComparison

/-! # The direct presentation: classifiers, witnesses and univalence at an inaccessible -/

noncomputable section

section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Direct

def witnesses {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    WitnessSemantics (Labelled.universal κ).proj where
  toWitnessObject := WitnessObject.ofDisplay _
  fibration := by
    have := Labelled.kan_projection κ κ.ord.ToType
    exact WitnessObject.pair_fibration _
  weak := (WitnessObject.ofDisplay _).refl_weak hκ

#print axioms witnesses
end Direct
end SimplicialHoTT
end

section
open CategoryTheory Limits HomotopicalAlgebra Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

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
end

section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)

namespace Direct

def bridgeAt : Bridge ((classifier κ hκ).ops hκ) where
  witnesses := witnesses hκ

/-- The actual J comparison is bi-invertible over the pair of codes. -/
def univalence : BiInverse (classifier κ hκ |>.ops hκ).codePaths.p
    ((classifier κ hκ |>.ops hκ).p (classifier κ hκ |>.ops hκ).interpretation.equivCode)
    (classifier κ hκ |>.ops hκ).comparison.hom :=
  (bridgeAt hκ).univalence

end Direct

#print axioms Direct.bridgeAt
#print axioms Direct.univalence
end SimplicialHoTT
end
