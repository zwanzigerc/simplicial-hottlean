/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Tower
import HoTTLean.Model.Structured.Interpretation

/-!
# Structured soundness

Use the structured interpreter on Kan contexts at every prefix long enough for the syntax. The
five judgments here are those of HoTTLean PR #178. The predicate `Sound I E` is the conjunction
returned by the pull request's `Interpretation.ofType_ofTerm_sound`
(`HoTTLean/Model/Structured/Interpretation.lean` at 6d952d67be45b20aba6e4dfecdcbc6e520dc7178,
Apache 2.0), stated as a definition. It says that every context, type and term derivable in the
signature `E` has an interpretation under the structured interpretation `I`, that the
interpretation of a term lies over that of its type, and that judgmentally equal types or terms
have equal interpretations. Soundness of the empty signature holds for every tower of Kan levels
of length `n ≥ univMax` (`towerSequence.core_sound`). `Generic.core_sound` is its instance at the
tower of any family of classifiers, and `core_sound` the direct one.

## Main definitions

* `PR178.Sound`: soundness of a structured interpretation for a signature.

## Main results

* `PR178.sound_of_wf`: a well-formed structured interpretation is sound.
* `PR178.towerSequence.core_sound`: soundness of the empty signature for every tower of Kan levels
  of length `n ≥ univMax`.
* `PR178.Generic.core_sound`, `PR178.core_sound`: soundness of the empty signature for every
  prefix through a level `n ≥ univMax` of the tower of a family of classifiers.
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

/-- The pull request's soundness theorem: on a structured universe sequence with Π, Σ and identity
types and at least `univMax` embeddings, an interpretation that is well formed for the signature
`E` is sound for it. -/
theorem sound_of_wf {h : univMax ≤ s.length} (wf : I.Wf h E) : Sound I E := by
  have : Fact (I.Wf h E) := ⟨wf⟩
  exact Interpretation.ofType_ofTerm_sound (I := I) (slen := h) (E := E)

end

/-- The empty signature works for the levels `0, …, n` of any tower of Kan levels with
n ≥ univMax. -/
theorem towerSequence.core_sound {n : ℕ} (T : KanUniverseTower.{v} n) (χ : Type w)
    (hn : univMax ≤ n) :
    Sound (Interpretation.empty χ (towerSequence T)) (fun _ => none) := by
  apply sound_of_wf _ _ (h := hn)
  constructor
  intro c Al h
  cases h

variable (K : Cutoffs.{v})

/-- The empty signature works for each prefix through level n ≥ univMax of the
tower of any family of classifiers. -/
theorem Generic.core_sound (D : ∀ i, Classifier (K.κ i)) (χ : Type w) (n : ℕ)
    (hn : univMax ≤ n) :
    Sound (Interpretation.empty χ (sequence K D n)) (fun _ => none) :=
  towerSequence.core_sound ((K.kanUniverseTower D).truncate n) χ hn

/-- The empty signature works for each prefix through level n ≥ univMax. -/
theorem core_sound (χ : Type w) (n : ℕ) (hn : univMax ≤ n) :
    Sound (Interpretation.empty χ (direct K n)) (fun _ => none) :=
  Generic.core_sound K _ χ n hn

end SimplicialHoTT.PR178
