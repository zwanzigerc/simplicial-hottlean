/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.OpenBinder
import SimplicialHoTT.Interpretation.PredicateTyping

/-!
# Univalence with both equivalence predicates expanded

With `U₀` the universe of level-0 types and `El` the decoding of its codes, the signature
`Univalence.theory` has two constants of level 1: the comparison function
`comparison : Π (A B : U₀), Id(A, B) → (El A ≃ El B)` and the witness `witness`, whose type
`Π (A B : U₀), isEquiv (comparison A B)` states that the comparison is an equivalence at every
pair of codes. Apart from the comparison constant, which occurs in the type of the witness, the
type expressions use only the ordinary type formers and variables: the type of equivalences
(`LowerEquiv.equiv`) and the predicate `isEquiv` (`MixedPredicate.predicate`) are written out
with Π-, Σ- and identity types, so there is no constant standing for the type of equivalences or
for `isEquiv`. The comparison and the witness are applied to the two codes by `Binder.openPair`.

The module derives the typing of each of these expressions, proves that the signature is well
formed (`theory_wf`), and shows that the witness is judgmentally equal to its η-expansion
(`eta`). `InterpretUnivalence` interprets the signature in the simplicial model.

## Main definitions

* `Univalence.Symbol`, `Univalence.theory`: the two constants and the signature.
* `Univalence.source`, `Univalence.target`, `Univalence.functionType`: the identity type of two
  codes, the type of equivalences between their decodings, and the function type between them.
* `Univalence.comparisonType`, `Univalence.comparison`, `Univalence.applied`: the type of the
  comparison, the comparison, and its application to two code variables.
* `Univalence.claim`, `Univalence.univalenceType`: the predicate `isEquiv` of the applied
  comparison, and the univalence statement.
* `Univalence.witness`, `Univalence.witnessAtPair`, `Univalence.expansion`: the witness, its
  application to two code variables, and its η-expansion.

## Main results

* `Binder.body_wf`: typing of `Binder.body`.
* `Univalence.comparison_wf`, `Univalence.applied_wf`, `Univalence.claim_wf`,
  `Univalence.witness_wf`, `Univalence.witnessAtPair_wf`: typing of the comparison, of the
  statement and of the witness.
* `Univalence.theory_wf`: the signature is well formed.
* `Univalence.eta`: the witness is judgmentally equal to its η-expansion.
-/

open SynthLean
namespace SimplicialHoTT
namespace Binder
variable {χ : Type*} {E : Axioms χ} {Γ : Ctx χ} {A B f : Expr χ}

/-- Typing of `Binder.body`: for `f : Π (x : A), B` at levels 1 and 1, `body B f` has type `B` in
the context extended by `x : A`. -/
theorem body_wf (ha : E ∣ Γ ⊢[1] A) (hb : E ∣ (A, 1) :: Γ ⊢[1] B)
    (hf : E ∣ Γ ⊢[1] f : .pi 1 1 A B) : E ∣ (A, 1) :: Γ ⊢[1] body B f : B := by
  have h := WfTm.app' (ha.subst (.wk ha)) (hb.subst (.up (.wk ha) ha))
    (hf.subst (.wk ha)) (.bvar (ha.wf_ctx.snoc ha) (.zero ..))
  convert h using 1
  · autosubst
  · rfl

end Binder

namespace Univalence
open MixedPredicate

/-- The names of the two constants of the signature `theory`. -/
inductive Symbol
  /-- The name of the comparison constant. -/
  | comparison
  /-- The name of the univalence constant. -/
  | univalence
  deriving DecidableEq

/-- The identity type `Id(A, B)` of the two code variables `A B : U₀` (`.bvar 1` and `.bvar 0`),
a type of level 1. -/
def source : Expr Symbol := .Id 1 (.univ 0) (.bvar 1) (.bvar 0)
/-- The type `El A ≃ El B` of equivalences between the decodings of the two code variables, a
type of level 0 written out with Π-, Σ- and identity types (`LowerEquiv.equiv`). -/
def target : Expr Symbol := LowerEquiv.equiv (.el (.bvar 1)) (.el (.bvar 0))
/-- The function type `Id(A, B) → (El A ≃ El B)` of level 1, in the context of two codes. -/
def functionType := arrow 1 0 source target
/-- The closed type `Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the comparison. -/
def comparisonType := Binder.close functionType
/-- The comparison constant, of type `comparisonType`. -/
def comparison : Expr Symbol := .ax .comparison comparisonType
/-- The comparison applied to the two code variables, a term of `functionType` (`applied_wf`). -/
def applied := Binder.openPair functionType comparison
/-- The predicate `isEquiv` of the applied comparison, with source `Id(A, B)` of level 1 and
target `El A ≃ El B` of level 0 (`MixedPredicate.predicate`): a left and a right inverse together
with their section laws. -/
def claim := predicate source target applied
/-- The univalence statement `Π (A B : U₀), claim`: the comparison is an equivalence at every pair
of codes. -/
def univalenceType := Binder.close claim
/-- The univalence constant, of type `univalenceType`. -/
def witness : Expr Symbol := .ax .univalence univalenceType

/-- The signature with the two constants, both at level 1: the comparison, of type
`comparisonType`, and the witness, of type `univalenceType`. -/
def theory : Axioms Symbol
  | .comparison => some ⟨(comparisonType, 1), by decide +kernel, by decide⟩
  | .univalence => some ⟨(univalenceType, 1), by decide +kernel, by decide⟩

/-- The context `(A : U₀)` of one code. -/
abbrev one : Ctx Symbol := [(.univ 0, 1)]
/-- The context `(A : U₀) (B : U₀)` of two codes. -/
abbrev two : Ctx Symbol := (.univ 0, 1) :: one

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
  WfTm.ax (c := Symbol.comparison) (Al := ⟨(comparisonType, 1), by decide +kernel, by decide⟩)
    .nil rfl (.pi' u₀ (.pi' u₁ function_wf))

theorem applied_wf : theory ∣ two ⊢[1] applied : functionType :=
  Binder.body_wf u₁ function_wf (Binder.body_wf u₀ (.pi' u₁ function_wf) comparison_wf)

theorem claim_wf : theory ∣ two ⊢[1] claim :=
  MixedPredicate.wf source_wf target_wf applied_wf

theorem witness_wf : theory ∣ [] ⊢[1] witness : univalenceType :=
  WfTm.ax (c := Symbol.univalence) (Al := ⟨(univalenceType, 1), by decide +kernel, by decide⟩)
    .nil rfl (.pi' u₀ (.pi' u₁ claim_wf))

/-- The witness applied to the two code variables, a term of `claim` in the context `two`
(`witnessAtPair_wf`). -/
def witnessAtPair := Binder.openPair claim witness

theorem witnessAtPair_wf : theory ∣ two ⊢[1] witnessAtPair : claim :=
  Binder.body_wf u₁ claim_wf (Binder.body_wf u₀ (.pi' u₁ claim_wf) witness_wf)

/-- The η-expansion `λ (A : U₀), witness A` of the witness at its outer binder, judgmentally equal
to `witness` (`eta`). -/
def expansion : Expr Symbol := .lam 1 1 (.univ 0) (Binder.body (.pi 1 1 (.univ 0) claim) witness)

/-- The witness is judgmentally equal to its η-expansion, by HoTTLean's rule `lam_app'`. -/
theorem eta : theory ∣ [] ⊢[1] witness ≡ expansion : univalenceType :=
  EqTm.lam_app' u₀ (.pi' u₁ claim_wf) witness_wf

/-- The signature is well formed: the types of both constants are well-formed closed types of
level 1 in the signature itself. -/
theorem theory_wf : theory.Wf := by
  intro c p h
  cases c <;> cases h
  · exact comparison_wf.wf_tp
  · exact witness_wf.wf_tp

end Univalence
end SimplicialHoTT
