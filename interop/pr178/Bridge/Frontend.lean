import Bridge.Interpretation
import Bridge.Lift
import SimplicialHoTT.Direct.Agreement
import Bridge.GenericFrontend

/-!
# The univalence signature through the structured interpreter

There is one named axiom, the univalence witness. The comparison in its
type is HoTTLean's elaborated definition. We identify the values of both
expressions using the native total interpreter. Each result is the instance
of `Bridge.GenericFrontend` at the direct classifiers; the definitions here
unfold to the generic ones.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model Model.StructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178
universe v
variable (K : Cutoffs.{v})

local notation "D" => Direct.classifiers K
local notation "b" => Direct.bridgeAt (K.inaccessible 0)
local notation "S" => direct K univMax

theorem length_ok : univMax ≤ (S).length := Generic.length_ok K D

/-- Keep the original assignment to the sole named axiom. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (S) :=
  StructuredUniverse.Interpretation.ofUnstructured (s := S) (Direct.frontend K)

theorem frontend_wf : (frontend K).Wf (length_ok K) Expanded.signature :=
  Generic.frontend_wf K D b

theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  Generic.frontend_sound K D b

/-- The two interpreters return the same partial term at every context. -/
theorem frontend_term (Γ : (S).CObj) (l : ℕ) (t : Expr Lean.Name) (hl : l < univMax + 1) :
    (frontend K).ofTerm Γ l t hl = (Direct.frontend K).ofTerm Γ l t hl :=
  Generic.frontend_term K D b Γ l t hl

private theorem empty_wf : (frontend K).Wf (length_ok K) (noAxioms Lean.Name) :=
  Generic.empty_wf K D b

/-- Evaluation of the comparison requires no axioms of the interpreted theory. -/
def comparisonValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  letI : Fact ((frontend K).Wf (length_ok K) (noAxioms Lean.Name)) := ⟨empty_wf K⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K) (slen := length_ok K) Expanded.raw_wf

theorem toEquiv_agreement :
    comparisonValue K = Univalence.closedComparison K D b :=
  Generic.toEquiv_agreement K D b

def witnessValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  letI : Fact ((frontend K).Wf (length_ok K) Expanded.signature) := ⟨frontend_wf K⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K) (slen := length_ok K)
    Expanded.witness_wf

theorem univalence_value : witnessValue K = K.uaTerm D b :=
  Generic.univalence_value K D b

#print axioms frontend_wf
#print axioms frontend_sound
#print axioms toEquiv_agreement
#print axioms univalence_value
end SimplicialHoTT.PR178
