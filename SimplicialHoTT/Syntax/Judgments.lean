/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.Interpretation

/-!
# HoTTLean soundness for an interpreted signature

The predicate `Sound I E` is the conjunction returned by `Interpretation.ofType_ofTerm_sound` of
HoTTLean at 31133dd5b25226ea897f8aa5e2e43b61392459eb
(`HoTTLean/Model/Unstructured/Interpretation.lean`, Apache 2.0), stated as a definition. It says
that every context, type and term derivable in the signature `E` has an interpretation under `I`,
that the interpretation of a term lies over that of its type, and that judgmentally equal types
or terms have equal interpretations. The signature may contain constants. Their interpretation
must be verified in the empty context. Throughout, `s` is a sequence of universe embeddings with
Π, Σ and identity types in a category with a chosen terminal object.

## Main definitions

* `Sound`: soundness of an interpretation for a signature.
* `noAxioms`: the signature with no constants.

## Main results

* `sound_of_wf`: a well-formed interpretation of a signature is sound for it.
* `empty_sound`: the interpretation without constants is sound for the signature without
  constants.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SynthLean

namespace SimplicialHoTT
universe u v w
variable {C : Type u} [Category.{v} C] [ChosenTerminal C]
    {s : UHomSeq C} [s.PiSeq] [s.SigSeq] [s.IdSeq]
    {χ : Type w} (I : Interpretation χ s) (E : Axioms χ)

/-- Soundness of the interpretation `I` for the signature `E`: every judgment derivable in `E`, of
each of the five forms (contexts, types, type equalities, terms, and term equalities), satisfies
the corresponding induction hypothesis `WfCtxIH`, `WfTpIH`, `EqTpIH`, `WfTmIH` or `EqTmIH` of
HoTTLean's soundness proof. -/
def Sound : Prop :=
  (∀ {Γ}, WfCtx E Γ → I.WfCtxIH Γ) ∧
  (∀ {Γ l A}, (E ∣ Γ ⊢[l] A) → I.WfTpIH Γ l A) ∧
  (∀ {Γ l A B}, (E ∣ Γ ⊢[l] A ≡ B) → I.EqTpIH Γ l A B) ∧
  (∀ {Γ l A t}, (E ∣ Γ ⊢[l] t : A) → I.WfTmIH Γ l A t) ∧
  (∀ {Γ l A t u}, (E ∣ Γ ⊢[l] t ≡ u : A) → I.EqTmIH Γ l A t u)

/-- HoTTLean's soundness theorem: on a universe sequence with Π, Σ and identity types and at
least `univMax` embeddings, an interpretation that is well formed for the signature `E` is sound
for it. -/
theorem sound_of_wf {h : univMax ≤ s.length} (wf : I.Wf h E) : Sound I E := by
  have : Fact (I.Wf h E) := ⟨wf⟩
  exact Interpretation.ofType_ofTerm_sound (I := I) (slen := h) (E := E)

/-- The signature with no constants. -/
def noAxioms (χ : Type w) : Axioms χ := fun _ => none

/-- The interpretation without constants is well formed for the signature without constants. -/
theorem empty_wf (χ : Type w) (s : UHomSeq C) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : univMax ≤ s.length) : (Interpretation.empty χ s).Wf h (noAxioms χ) where
  ax eq := by cases eq

/-- The interpretation without constants is sound for the signature without constants, on any
universe sequence with Π, Σ and identity types and at least `univMax` embeddings. -/
theorem empty_sound (χ : Type w) (s : UHomSeq C) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : univMax ≤ s.length) : Sound (Interpretation.empty χ s) (noAxioms χ) :=
  sound_of_wf _ _ (empty_wf χ s h)

end SimplicialHoTT
