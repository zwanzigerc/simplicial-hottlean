/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.PiSigma
import Bridge.Identity

/-!
# Agreement of native structured and unstructured interpreters

Let `I` be an unstructured interpretation on the underlying sequence of a structured universe
sequence `s`, with arbitrary Π, Σ and identity operations `P`, `S` and `J`. With the structured
operations built from `P`, `S` and `J`, the structured interpretation
`Interpretation.ofUnstructured I` returns the same partial contexts, types and terms as `I`, and
it is well formed for a signature whenever `I` is. The hypotheses involve arbitrary type formers,
including their choices of eliminators. The three equalities of operations (`piSeq_roundtrip`,
`sigSeq_roundtrip` and `idSeq_roundtrip`) suffice for every expression.

## Main results

* `PR178.lift_wf`: well-formedness transfers to the structured interpretation.
* `PR178.lift_ctx`, `PR178.lift_type`, `PR178.lift_term`: the two interpreters agree on contexts,
  types and terms.
-/
noncomputable section
open CategoryTheory Model Model.StructuredUniverse SynthLean

namespace SimplicialHoTT.PR178
universe u v w
variable {C : Type u} [Category.{v} C] [ChosenTerminal C] {R : MorphismProperty C}
    [CategoryTheory.PiClan R] (s : UHomSeq R) {χ : Type w}
    (P : s.toUnstructured.PiSeq) (S : s.toUnstructured.SigSeq) (J : s.toUnstructured.IdSeq)
    (I : UnstructuredUniverse.Interpretation χ s.toUnstructured)

/-- If `I` is well formed for the signature `E`, so is the structured interpretation obtained from
it, with the structured operations built from `P`, `S` and `J`. -/
theorem lift_wf (h : univMax ≤ s.length) (E : Axioms χ)
    (wf : @UnstructuredUniverse.Interpretation.Wf _ _ _ _ _ P S J h I E) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).Wf h E := by
  let _ := UHomSeq.PiSeq.ofUnstructured s P
  let _ := UHomSeq.SigSeq.ofUnstructured s S
  let _ := UHomSeq.IdSeq.ofUnstructured s J
  apply Interpretation.Wf.ofUnstructured
  change @UnstructuredUniverse.Interpretation.Wf _ _ _ _ _
    (UHomSeq.PiSeq.toUnstructured s) (UHomSeq.SigSeq.toUnstructured s)
    (UHomSeq.IdSeq.toUnstructured s) h I E
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  exact wf

/-- The structured and unstructured interpreters give every context the same partial
interpretation. -/
theorem lift_ctx (Γ : Ctx χ) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofCtx Γ =
      @UnstructuredUniverse.Interpretation.ofCtx _ _ _ _ _ I P S J Γ := by
  unfold Interpretation.ofCtx
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

/-- The structured and unstructured interpreters give every type, at every level and in every
interpreted context, the same partial interpretation. -/
theorem lift_type (Γ : s.CObj) (l : ℕ) (A : Expr χ) (hl : l < s.length + 1) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofType Γ l A hl =
      @UnstructuredUniverse.Interpretation.ofType _ _ _ _ _ I P S J Γ l A hl := by
  unfold Interpretation.ofType
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

/-- The structured and unstructured interpreters give every term, at every level and in every
interpreted context, the same partial interpretation. -/
theorem lift_term (Γ : s.CObj) (l : ℕ) (t : Expr χ) (hl : l < s.length + 1) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofTerm Γ l t hl =
      @UnstructuredUniverse.Interpretation.ofTerm _ _ _ _ _ I P S J Γ l t hl := by
  unfold Interpretation.ofTerm
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

end SimplicialHoTT.PR178
