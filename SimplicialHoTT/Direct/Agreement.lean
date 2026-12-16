import SimplicialHoTT.Direct.Soundness
import SimplicialHoTT.Interpretation.SimplicialAgreement

/-! # The direct presentation: agreement with HoTTLean's frontend -/

noncomputable section

section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

abbrev frontend := Expanded.interpretation K (classifiers K) (bridgeAt (K.inaccessible 0))
  Expanded.name

theorem toEquiv_agreement :
    Expanded.interpret (frontend K) (K.length_ok (classifiers K)) =
      Univalence.closedComparison K (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.agreement K (classifiers K) _ _

theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  Expanded.frontend_sound K (classifiers K) (bridgeAt (K.inaccessible 0))

theorem univalence_value :
    Expanded.witnessValue K (classifiers K) (bridgeAt (K.inaccessible 0)) =
      K.uaTerm (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.witness_eq K (classifiers K) (bridgeAt (K.inaccessible 0))

end Direct

#print axioms Direct.toEquiv_agreement
#print axioms Direct.frontend_sound
#print axioms Direct.univalence_value
end SimplicialHoTT
end
