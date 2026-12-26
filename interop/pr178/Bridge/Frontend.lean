/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Interpretation
import Bridge.Lift
import SimplicialHoTT.Direct.Agreement
import Bridge.GenericFrontend

/-!
# The univalence signature through the structured interpreter

There is one named axiom, the univalence witness. The comparison in its type is HoTTLean's
elaborated definition `Identity.toEquiv₀₀`. We identify the values of both expressions using the
native total interpreter. The structured interpretation `frontend K`, obtained from
`Direct.frontend K`, is sound for `Expanded.signature` and returns the same partial types and terms
as the unstructured interpretation. It sends the elaborated comparison to the comparison defined by
identity elimination, and the univalence constant to the semantic univalence term. Each result is
the instance of `Bridge.GenericFrontend` at the direct classifiers, and the definitions here are
definitionally equal to the generic ones.

## Main definitions

* `PR178.frontend`: the structured interpretation of the univalence signature.
* `PR178.comparisonValue`, `PR178.witnessValue`: the values of the elaborated comparison and of
  the univalence constant under the total structured interpreter.

## Main results

* `PR178.frontend_sound`: soundness for `Expanded.signature`.
* `PR178.frontend_type`, `PR178.frontend_term`: the structured and unstructured interpreters agree
  on types and terms.
* `PR178.toEquiv_agreement`: the elaborated comparison denotes `Univalence.closedComparison`.
* `PR178.univalence_value`: the univalence constant denotes `Cutoffs.uaTerm`.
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

/-- The prefix through `univMax` is long enough for the syntax. -/
theorem length_ok : univMax ≤ (S).length := Generic.length_ok K D

/-- Keep the original assignment to the sole named axiom. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (S) :=
  StructuredUniverse.Interpretation.ofUnstructured (s := S) (Direct.frontend K)

/-- The structured interpretation validates the univalence signature. -/
theorem frontend_wf : (frontend K).Wf (length_ok K) Expanded.signature :=
  Generic.frontend_wf K D b

/-- Soundness of the structured interpretation for the univalence signature. -/
theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  Generic.frontend_sound K D b

/-- The two interpreters return the same partial type at every context. -/
theorem frontend_type (Γ : (S).CObj) (l : ℕ) (A : Expr Lean.Name) (hl : l < univMax + 1) :
    (frontend K).ofType Γ l A hl = (Direct.frontend K).ofType Γ l A hl :=
  Generic.frontend_type K D b Γ l A hl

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

/-- The total structured interpreter sends the expanded `Identity.toEquiv₀₀` to the J-defined
comparison. -/
theorem toEquiv_agreement :
    comparisonValue K = Univalence.closedComparison K D b :=
  Generic.toEquiv_agreement K D b

/-- The value of the univalence witness under the total structured interpreter. -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  letI : Fact ((frontend K).Wf (length_ok K) Expanded.signature) := ⟨frontend_wf K⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K) (slen := length_ok K)
    Expanded.witness_wf

/-- The witness evaluates to the original semantic univalence term. -/
theorem univalence_value : witnessValue K = K.uaTerm D b :=
  Generic.univalence_value K D b

end SimplicialHoTT.PR178
