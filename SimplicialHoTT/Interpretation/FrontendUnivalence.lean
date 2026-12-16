import SimplicialHoTT.Interpretation.AppliedAgreement
import SimplicialHoTT.Interpretation.InterpretedFrontend
import HoTTLean.Syntax.Axioms

/-!
# Univalence with the actual comparison as a definition

The statement has only one axiom. Its type contains the frontend value of
Identity.toEquiv₀₀ and all of the code that value uses.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.Expanded
universe v

/-- Derive the entire statement without any prior assumption about the comparison. -/
theorem statement_wf (E : Axioms Lean.Name) : E ∣ [] ⊢[1] univalenceType raw := by
  have u : E ∣ [] ⊢[1] .univ 0 := .univ .nil (by decide)
  have v : E ∣ [(.univ 0,1)] ⊢[1] .univ 0 := .univ (.snoc .nil u) (by decide)
  let Γ : Ctx Lean.Name := [(.univ 0,1), (.univ 0,1)]
  have ctx : WfCtx E Γ := .snoc v.wf_ctx v
  have a : E ∣ Γ ⊢[1] .bvar 1 : .univ 0 := .bvar ctx (.succ _ (.zero ..))
  have b : E ∣ Γ ⊢[1] .bvar 0 : .univ 0 := .bvar ctx (.zero ..)
  have h : E ∣ Γ ⊢[1] paths := .Id' (.univ ctx (by decide)) a b
  have t : E ∣ Γ ⊢[0] target := LowerEquiv.wf (.el a) (.el b)
  have wf : E ∣ Γ ⊢[1] functionType := MixedPredicate.arrow_wf h t
  have f : E ∣ [] ⊢[1] raw : normalType :=
    value_eq.wf_left.of_axioms_le (Axioms.empty_le E)
  have g : E ∣ Γ ⊢[1] applied raw : functionType :=
    Binder.body_wf v wf (Binder.body_wf u (.pi' v wf) f)
  exact .pi' u (.pi' v (MixedPredicate.wf h t g))

def name : Lean.Name := `SimplicialHoTT.univalence

def signature : Axioms Lean.Name :=
  theory name raw (statement_wf (noAxioms Lean.Name)).isClosed

theorem signature_wf : signature.Wf := by
  intro c d h
  unfold signature theory at h
  split at h
  · cases h
    exact statement_wf signature
  · cases h

def witness : Expr Lean.Name := .ax name (univalenceType raw)

theorem witness_wf : signature ∣ [] ⊢[1] witness : univalenceType raw :=
  WfTm.ax (c := name) (Al := ⟨(univalenceType raw,1),
    (statement_wf signature).isClosed, by decide⟩) .nil rfl (statement_wf signature)

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

theorem frontend_sound : Sound (interpretation K D b name) signature :=
  sound K D b name raw _ (raw_mem K D _ b)

end SimplicialHoTT.Expanded
