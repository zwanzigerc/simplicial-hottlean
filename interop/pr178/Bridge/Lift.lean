import Bridge.PiSigma
import Bridge.Identity

/-!
# Agreement of native structured and unstructured interpreters

The hypotheses involve arbitrary type formers, including their choices of
eliminators. The three equalities of operations suffice for every expression.
-/
noncomputable section
open CategoryTheory Model Model.StructuredUniverse SynthLean

namespace SimplicialHoTT.PR178
universe u v w
variable {C : Type u} [Category.{v} C] [ChosenTerminal C] {R : MorphismProperty C}
    [CategoryTheory.PiClan R] (s : UHomSeq R) {χ : Type w}
    (P : s.toUnstructured.PiSeq) (S : s.toUnstructured.SigSeq) (J : s.toUnstructured.IdSeq)
    (I : UnstructuredUniverse.Interpretation χ s.toUnstructured)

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

theorem lift_ctx (Γ : Ctx χ) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofCtx Γ =
      @UnstructuredUniverse.Interpretation.ofCtx _ _ _ _ _ I P S J Γ := by
  unfold Interpretation.ofCtx
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

theorem lift_type (Γ : s.CObj) (l : ℕ) (A : Expr χ) (hl : l < s.length + 1) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofType Γ l A hl =
      @UnstructuredUniverse.Interpretation.ofType _ _ _ _ _ I P S J Γ l A hl := by
  unfold Interpretation.ofType
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

theorem lift_term (Γ : s.CObj) (l : ℕ) (t : Expr χ) (hl : l < s.length + 1) :
    letI := UHomSeq.PiSeq.ofUnstructured s P
    letI := UHomSeq.SigSeq.ofUnstructured s S
    letI := UHomSeq.IdSeq.ofUnstructured s J
    (Interpretation.ofUnstructured (s := s) I).ofTerm Γ l t hl =
      @UnstructuredUniverse.Interpretation.ofTerm _ _ _ _ _ I P S J Γ l t hl := by
  unfold Interpretation.ofTerm
  rw [piSeq_roundtrip s P, sigSeq_roundtrip s S, idSeq_roundtrip s J]
  rfl

#print axioms lift_wf
#print axioms lift_ctx
#print axioms lift_type
#print axioms lift_term

end SimplicialHoTT.PR178
