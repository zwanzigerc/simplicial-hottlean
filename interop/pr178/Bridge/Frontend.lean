import Bridge.Interpretation
import Bridge.Lift
import SimplicialHoTT.Direct.Agreement

/-!
# The univalence signature through the structured interpreter

There is one named axiom, the univalence witness. The comparison in its
type is HoTTLean's elaborated definition. We identify the values of both
expressions using the native total interpreter.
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

theorem length_ok : univMax ≤ (S).length := le_rfl

/-- Keep the original assignment to the sole named axiom. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (S) :=
  StructuredUniverse.Interpretation.ofUnstructured (s := S) (Direct.frontend K)

theorem frontend_wf : (frontend K).Wf (length_ok K) Expanded.signature := by
  exact lift_wf (S) (K.piSeq D) (K.sigSeq D) (K.idSeq D) (Direct.frontend K)
    (length_ok K) Expanded.signature
    (Expanded.wf K D b Expanded.name Expanded.raw
      (Expanded.statement_wf (noAxioms Lean.Name)).isClosed (Expanded.raw_mem K D _ b))

theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  sound_of_wf _ _ (frontend_wf K)

/-- The two interpreters return the same partial term at every context. -/
theorem frontend_term (Γ : (S).CObj) (l : ℕ) (t : Expr Lean.Name) (hl : l < univMax + 1) :
    (frontend K).ofTerm Γ l t hl = (Direct.frontend K).ofTerm Γ l t hl :=
  lift_term (S) (K.piSeq D) (K.sigSeq D) (K.idSeq D) (Direct.frontend K) Γ l t hl

private theorem empty_wf : (frontend K).Wf (length_ok K) (noAxioms Lean.Name) where
  ax e := by cases e

/-- Evaluation of the comparison requires no axioms of the interpreted theory. -/
def comparisonValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  letI : Fact ((frontend K).Wf (length_ok K) (noAxioms Lean.Name)) := ⟨empty_wf K⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K) (slen := length_ok K) Expanded.raw_wf

theorem toEquiv_agreement :
    comparisonValue K = Univalence.closedComparison K D b := by
  have : Fact ((frontend K).Wf (length_ok K) (noAxioms Lean.Name)) := ⟨empty_wf K⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend K) (slen := length_ok K)
      Expanded.raw_wf) ?_
  have h := Expanded.raw_mem K D (Direct.frontend K) b
  erw [← frontend_term K (S).nilCObj 1 Expanded.raw (by decide)] at h
  exact h

def witnessValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  letI : Fact ((frontend K).Wf (length_ok K) Expanded.signature) := ⟨frontend_wf K⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K) (slen := length_ok K)
    Expanded.witness_wf

theorem univalence_value : witnessValue K = K.uaTerm D b := by
  have : Fact ((frontend K).Wf (length_ok K) Expanded.signature) := ⟨frontend_wf K⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend K) (slen := length_ok K)
      Expanded.witness_wf)
    ((frontend K).mem_ofTerm_ax.mpr ⟨K.uaTerm D b, rfl, ?_⟩)
  change K.uaTerm D b = isTerminal.from (S).nilCObj.1 ≫ K.uaTerm D b
  rw [show isTerminal.from (S).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

#print axioms frontend_wf
#print axioms frontend_sound
#print axioms toEquiv_agreement
#print axioms univalence_value
end SimplicialHoTT.PR178
