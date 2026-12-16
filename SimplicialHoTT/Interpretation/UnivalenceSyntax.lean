import SimplicialHoTT.Interpretation.OpenBinder
import SimplicialHoTT.Interpretation.PredicateTyping

/-!
# Univalence with both equivalence predicates expanded

The signature names the comparison function and the witness. Its type
expressions use only the ordinary type formers and variables. In particular
there is no constant standing for the type of equivalences or for isEquiv.
-/

open SynthLean
namespace SimplicialHoTT
namespace Binder
variable {χ : Type*} {E : Axioms χ} {Γ : Ctx χ} {A B f : Expr χ}

theorem body_wf (ha : E ∣ Γ ⊢[1] A) (hb : E ∣ (A,1) :: Γ ⊢[1] B)
    (hf : E ∣ Γ ⊢[1] f : .pi 1 1 A B) : E ∣ (A,1) :: Γ ⊢[1] body B f : B := by
  have h := WfTm.app' (ha.subst (.wk ha)) (hb.subst (.up (.wk ha) ha))
    (hf.subst (.wk ha)) (.bvar (ha.wf_ctx.snoc ha) (.zero ..))
  convert h using 1
  autosubst
  rfl

end Binder

namespace Univalence
open MixedPredicate

inductive Symbol
  | comparison
  | univalence
  deriving DecidableEq

def source : Expr Symbol := .Id 1 (.univ 0) (.bvar 1) (.bvar 0)
def target : Expr Symbol := LowerEquiv.equiv (.el (.bvar 1)) (.el (.bvar 0))
def functionType := arrow 1 0 source target
def comparisonType := Binder.close functionType
def comparison : Expr Symbol := .ax .comparison comparisonType
def applied := Binder.openPair functionType comparison
def claim := predicate source target applied
def univalenceType := Binder.close claim
def witness : Expr Symbol := .ax .univalence univalenceType

def theory : Axioms Symbol
  | .comparison => some ⟨(comparisonType, 1), by decide +kernel, by decide⟩
  | .univalence => some ⟨(univalenceType, 1), by decide +kernel, by decide⟩

abbrev one : Ctx Symbol := [(.univ 0,1)]
abbrev two : Ctx Symbol := (.univ 0,1) :: one

theorem u₀ : theory ∣ [] ⊢[1] .univ 0 := .univ .nil (by decide)
theorem u₁ : theory ∣ one ⊢[1] .univ 0 := .univ (.snoc .nil u₀) (by decide)
theorem context : WfCtx theory two := .snoc u₁.wf_ctx u₁
theorem first : theory ∣ two ⊢[1] .bvar 1 : .univ 0 :=
  .bvar context (.succ _ (.zero ..))
theorem second : theory ∣ two ⊢[1] .bvar 0 : .univ 0 :=
  .bvar context (.zero ..)

theorem source_wf : theory ∣ two ⊢[1] source :=
  .Id' (.univ context (by decide)) first second

theorem target_wf : theory ∣ two ⊢[0] target :=
  LowerEquiv.wf (.el first) (.el second)

theorem function_wf : theory ∣ two ⊢[1] functionType :=
  arrow_wf source_wf target_wf

theorem comparison_wf : theory ∣ [] ⊢[1] comparison : comparisonType :=
  WfTm.ax (c := Symbol.comparison) (Al := ⟨(comparisonType,1), by decide +kernel, by decide⟩)
    .nil rfl (.pi' u₀ (.pi' u₁ function_wf))

theorem applied_wf : theory ∣ two ⊢[1] applied : functionType :=
  Binder.body_wf u₁ function_wf (Binder.body_wf u₀ (.pi' u₁ function_wf) comparison_wf)

theorem claim_wf : theory ∣ two ⊢[1] claim :=
  MixedPredicate.wf source_wf target_wf applied_wf

theorem witness_wf : theory ∣ [] ⊢[1] witness : univalenceType :=
  WfTm.ax (c := Symbol.univalence) (Al := ⟨(univalenceType,1), by decide +kernel, by decide⟩)
    .nil rfl (.pi' u₀ (.pi' u₁ claim_wf))

def witnessAtPair := Binder.openPair claim witness

theorem witnessAtPair_wf : theory ∣ two ⊢[1] witnessAtPair : claim :=
  Binder.body_wf u₁ claim_wf (Binder.body_wf u₀ (.pi' u₁ claim_wf) witness_wf)

def expansion : Expr Symbol := .lam 1 1 (.univ 0) (Binder.body (.pi 1 1 (.univ 0) claim) witness)

theorem eta : theory ∣ [] ⊢[1] witness ≡ expansion : univalenceType :=
  EqTm.lam_app' u₀ (.pi' u₁ claim_wf) witness_wf

theorem theory_wf : theory.Wf := by
  intro c p h
  cases c <;> cases h
  · exact comparison_wf.wf_tp
  · exact witness_wf.wf_tp

end Univalence
end SimplicialHoTT
