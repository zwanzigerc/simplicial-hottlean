import SimplicialHoTT.Soundness.InterpretUnivalence

/-! # Interpreting HoTTLean in simplicial sets -/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})

namespace Direct

abbrev classifiers (i : ℕ) := classifier _ (K.inaccessible i)
abbrev sequence := K.seq (classifiers K)

theorem sequence_eq : sequence K = (tower K).truncate univMax := rfl

theorem core_sound (χ : Type*) :
    Sound (Model.UnstructuredUniverse.Interpretation.empty χ (sequence K)) (noAxioms χ) :=
  K.core_sound (classifiers K) χ

def interpretation : Model.UnstructuredUniverse.Interpretation Univalence.Symbol (sequence K) :=
  Univalence.interpretation K (classifiers K) (bridgeAt (K.inaccessible 0))

theorem interpretation_wf :
    (interpretation K).Wf (K.length_ok (classifiers K)) Univalence.theory :=
  Univalence.wf K (classifiers K) (bridgeAt (K.inaccessible 0))

theorem sound : Sound (interpretation K) Univalence.theory :=
  Univalence.sound K (classifiers K) (bridgeAt (K.inaccessible 0))

theorem witness_eta :
    K.uaTerm (classifiers K) (bridgeAt (K.inaccessible 0)) ∈
      (interpretation K).ofTerm (sequence K).nilCObj 1 Univalence.expansion
        (by change 1 < 3 + 1; decide) :=
  Univalence.eta_mem K (classifiers K) (bridgeAt (K.inaccessible 0))

end Direct

#print axioms Direct.core_sound
#print axioms Direct.interpretation_wf
#print axioms Direct.sound
#print axioms Direct.witness_eta
#print axioms Univalence.theory_wf
#print axioms Univalence.witnessAtPair_mem
#print axioms Univalence.evaluated_apply

end SimplicialHoTT
