import HoTTLean.Model.Unstructured.Interpretation

/-!
# HoTTLean soundness for an interpreted signature

This is the conjunction returned by `Interpretation.ofType_ofTerm_sound` of HoTTLean at
31133dd5b25226ea897f8aa5e2e43b61392459eb (`HoTTLean/Model/Unstructured/Interpretation.lean`,
Apache 2.0), stated as a definition. The signature may
contain constants. Their interpretation must be verified in the empty context.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SynthLean

namespace SimplicialHoTT
universe u v w
variable {C : Type u} [Category.{v} C] [ChosenTerminal C]
    {s : UHomSeq C} [s.PiSeq] [s.SigSeq] [s.IdSeq]
    {χ : Type w} (I : Interpretation χ s) (E : Axioms χ)

/-- Contexts, types, type equalities, terms, and term equalities. -/
def Sound : Prop :=
  (∀ {Γ}, WfCtx E Γ → I.WfCtxIH Γ) ∧
  (∀ {Γ l A}, (E ∣ Γ ⊢[l] A) → I.WfTpIH Γ l A) ∧
  (∀ {Γ l A B}, (E ∣ Γ ⊢[l] A ≡ B) → I.EqTpIH Γ l A B) ∧
  (∀ {Γ l A t}, (E ∣ Γ ⊢[l] t : A) → I.WfTmIH Γ l A t) ∧
  (∀ {Γ l A t u}, (E ∣ Γ ⊢[l] t ≡ u : A) → I.EqTmIH Γ l A t u)

theorem sound_of_wf {h : univMax ≤ s.length} (wf : I.Wf h E) : Sound I E := by
  have : Fact (I.Wf h E) := ⟨wf⟩
  exact Interpretation.ofType_ofTerm_sound (I := I) (slen := h) (E := E)

def noAxioms (χ : Type w) : Axioms χ := fun _ => none

theorem empty_wf (χ : Type w) (s : UHomSeq C) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : univMax ≤ s.length) : (Interpretation.empty χ s).Wf h (noAxioms χ) where
  ax eq := by cases eq

theorem empty_sound (χ : Type w) (s : UHomSeq C) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : univMax ≤ s.length) : Sound (Interpretation.empty χ s) (noAxioms χ) :=
  sound_of_wf _ _ (empty_wf χ s h)

end SimplicialHoTT
