/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.AppliedAgreement
import SimplicialHoTT.Interpretation.InterpretedFrontend
import HoTTLean.Syntax.Axioms

/-!
# Univalence with the actual comparison as a definition

The signature `signature` has only one axiom, the univalence constant `name`. Its type
`univalenceType raw` contains the frontend value `raw` of `Identity.toEquiv₀₀` (extracted in
`RawFrontend`) and all of the code that value uses, in place of a comparison constant. The statement
is a well-formed closed type in every signature (`statement_wf`), and interpreting the constant by
the closed univalence term of the simplicial model is sound for this signature
(`frontend_sound`).

## Main definitions

* `signature`: the signature with univalence for `Identity.toEquiv₀₀` as its only axiom.
* `witness`: the univalence constant as a term.

## Main results

* `statement_wf`: the univalence statement is a well-formed closed type in every signature.
* `signature_wf`, `witness_wf`: the signature is well formed, and the constant has the univalence
  type.
* `frontend_sound`: soundness of the simplicial interpretation for this signature.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.Expanded
universe v

/-- Derive the entire statement without any prior assumption about the comparison. -/
theorem statement_wf (E : Axioms Lean.Name) : E ∣ [] ⊢[1] univalenceType raw := by
  have u : E ∣ [] ⊢[1] .univ 0 := .univ .nil (by decide)
  have v : E ∣ [(.univ 0, 1)] ⊢[1] .univ 0 := .univ (.snoc .nil u) (by decide)
  let Γ : Ctx Lean.Name := [(.univ 0, 1), (.univ 0, 1)]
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

/-- The name `SimplicialHoTT.univalence` of the univalence constant. -/
def name : Lean.Name := `SimplicialHoTT.univalence

/-- The signature whose only axiom is the constant `name` of type `univalenceType raw`: univalence
for the elaborated value `raw` of `Identity.toEquiv₀₀`. -/
def signature : Axioms Lean.Name :=
  theory name raw (statement_wf (noAxioms Lean.Name)).isClosed

theorem signature_wf : signature.Wf := by
  intro c d h
  unfold signature theory at h
  split at h
  · cases h
    exact statement_wf signature
  · cases h

/-- The univalence constant `name` as a term, annotated with its type `univalenceType raw`. -/
def witness : Expr Lean.Name := .ax name (univalenceType raw)

theorem witness_wf : signature ∣ [] ⊢[1] witness : univalenceType raw :=
  WfTm.ax (c := name) (Al := ⟨(univalenceType raw, 1),
    (statement_wf signature).isClosed, by decide⟩) .nil rfl (statement_wf signature)

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- Soundness of the simplicial interpretation of HoTTLean's syntax with univalence for
`Identity.toEquiv₀₀` as its only axiom, for any strictly increasing sequence `K` of inaccessible
cardinals, any classifiers `D` of small Kan fibrations at them and any bridge `b` for the lowest
classifier `D 0`. With the constant `name` interpreted by the closed univalence term
`Cutoffs.uaTerm`, every context, type and term derivable over `signature` is interpreted in the
simplicial tower `K.seq D`, each term with its interpreted type, and judgmentally equal types and
terms are interpreted equally (`Sound`). -/
theorem frontend_sound : Sound (interpretation K D b name) signature :=
  sound K D b name raw _ (raw_mem K D _ b)

end SimplicialHoTT.Expanded
