import SimplicialHoTT.Agreement.SimplicialAgreement
import SimplicialHoTT.Funext.Formation

/-!
# Interpreting a derivation of function extensionality

The type is the one extracted from HoTTLean's example. Its interpretation
is defined before choosing any inhabitant. The supplied term is checked
in the signature with univalence as its only axiom.
-/

noncomputable section
open CategoryTheory ChosenTerminal ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})
namespace Funext

variable (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => Expanded.interpretation K D b Expanded.name
local notation "len" => K.length_ok D

private theorem model_wf : (J).Wf len Expanded.signature :=
  Expanded.wf K D b Expanded.name Expanded.raw _ (Expanded.raw_mem K D _ b)

/-- Interpret the exact type of the frontend's function extensionality axiom. -/
def interpretedType : (𝟭_ Kan.{v}) ⟶ (D 1).model.Ty :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  (J).interpTy (slen := len) (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

theorem interpretedType_mem :
    interpretedType K D b ∈ (J).ofType (K.seq D).nilCObj 1 funextType
      (by change 1 < 4; decide) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  exact (J).interpTy_mem (slen := len)
    (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : funextType)

/-- A derivation from univalence gives a closed term over the original type. -/
def interpret : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  ⟨(J).interpTm (slen := len) ht, (J).interpTm_tp (slen := len) ht⟩

theorem interpret_mem :
    (interpret K D b ht).val ∈ (J).ofTerm (K.seq D).nilCObj 1 t (ht.lt_slen len) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  exact (J).interpTm_mem (slen := len) ht

theorem interpret_tp :
    (interpret K D b ht).val ≫ (D 1).model.tp = interpretedType K D b :=
  (interpret K D b ht).property

end Funext

namespace Direct

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

def funextOf :=
  Funext.interpret K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

theorem funextOf_mem :
    (funextOf K ht).val ∈ (frontend K).ofTerm (K.seq (classifiers K)).nilCObj 1 t
      (ht.lt_slen (K.length_ok (classifiers K))) :=
  Funext.interpret_mem K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

end Direct

#print axioms Funext.interpretedType
#print axioms Funext.interpretedType_mem
#print axioms Funext.interpret
#print axioms Funext.interpret_mem
#print axioms Funext.interpret_tp
#print axioms Direct.funextOf
#print axioms Direct.funextOf_mem

end SimplicialHoTT
