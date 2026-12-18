import Bridge.Tower
import HoTTLean.Model.Structured.Interpretation

/-!
# Structured soundness

Use the structured interpreter on Kan contexts at every prefix long enough
for the syntax. The five judgments here are those of HoTTLean PR #178.
Soundness of the empty signature holds for the tower of any family of
classifiers (`Generic.core_sound`); `core_sound` is its direct instance.
-/

noncomputable section
open CategoryTheory Model Model.StructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178
universe u v w

section
variable {C : Type u} [Category.{v} C] [ChosenTerminal C] {R : MorphismProperty C}
    [CategoryTheory.PiClan R] {s : UHomSeq R} [s.PiSeq] [s.SigSeq] [s.IdSeq]
    {χ : Type w} (I : StructuredUniverse.Interpretation χ s) (E : Axioms χ)

/-- Preservation of well-formed contexts, types, type equalities, terms,
and term equalities by the native structured interpretation. -/
def Sound : Prop :=
  (∀ {Γ}, WfCtx E Γ → I.WfCtxIH Γ) ∧
  (∀ {Γ l A}, (E ∣ Γ ⊢[l] A) → I.WfTpIH Γ l A) ∧
  (∀ {Γ l A B}, (E ∣ Γ ⊢[l] A ≡ B) → I.EqTpIH Γ l A B) ∧
  (∀ {Γ l A t}, (E ∣ Γ ⊢[l] t : A) → I.WfTmIH Γ l A t) ∧
  (∀ {Γ l A t u}, (E ∣ Γ ⊢[l] t ≡ u : A) → I.EqTmIH Γ l A t u)

theorem sound_of_wf {h : univMax ≤ s.length} (wf : I.Wf h E) : Sound I E := by
  have : Fact (I.Wf h E) := ⟨wf⟩
  exact Interpretation.ofType_ofTerm_sound (I := I) (slen := h) (E := E)

end

variable (K : Cutoffs.{v})

/-- The empty signature works for each prefix through level n ≥ univMax of the
tower of any family of classifiers. -/
theorem Generic.core_sound (D : ∀ i, Classifier (K.κ i)) (χ : Type w) (n : ℕ)
    (hn : univMax ≤ n) :
    Sound (Interpretation.empty χ (sequence K D n)) (fun _ => none) := by
  apply sound_of_wf _ _ (h := hn)
  constructor
  intro c Al h
  cases h

/-- The empty signature works for each prefix through level n ≥ univMax. -/
theorem core_sound (χ : Type w) (n : ℕ) (hn : univMax ≤ n) :
    Sound (Interpretation.empty χ (direct K n)) (fun _ => none) :=
  Generic.core_sound K _ χ n hn

#print axioms Generic.core_sound
#print axioms core_sound
end SimplicialHoTT.PR178
