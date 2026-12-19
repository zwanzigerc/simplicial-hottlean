/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Interpretation
import Bridge.Lift
import SimplicialHoTT.Interpretation.FrontendUnivalence

/-!
# The univalence signature for any family of classifiers

The results of `Bridge.Frontend` hold for every family `D` of classifiers at the cutoffs `K` with
a bridge `b` at level 0. The structured interpreter on `sequence K D univMax` keeps the original
assignment to the sole named axiom, is sound, sends the expanded `Identity.toEquiv₀₀` to the
J-defined comparison and sends the witness to the original semantic term. `Bridge.Frontend`
instantiates these results for the direct presentation.

## Main definitions

* `PR178.Generic.frontend`: the structured interpretation of `Expanded.signature`.
* `PR178.Generic.comparisonValue`, `PR178.Generic.witnessValue`: the values of the elaborated
  comparison and of the univalence constant under the total structured interpreter.

## Main results

* `PR178.Generic.frontend_wf`, `PR178.Generic.frontend_sound`: well-formedness and soundness for
  `Expanded.signature`.
* `PR178.Generic.frontend_term`: the structured and unstructured interpreters agree on terms.
* `PR178.Generic.toEquiv_agreement`: the elaborated comparison denotes
  `Univalence.closedComparison`.
* `PR178.Generic.univalence_value`: the univalence constant denotes `Cutoffs.uaTerm`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model Model.StructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178.Generic
universe v
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The prefix through `univMax` is long enough for the syntax. -/
theorem length_ok : univMax ≤ (sequence K D univMax).length := le_rfl

/-- The structured interpretation that keeps the original assignment to the
sole named axiom. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (sequence K D univMax) :=
  StructuredUniverse.Interpretation.ofUnstructured (s := sequence K D univMax)
    (Expanded.interpretation K D b Expanded.name)

/-- The structured interpretation validates the univalence signature. -/
theorem frontend_wf : (frontend K D b).Wf (length_ok K D) Expanded.signature :=
  lift_wf (sequence K D univMax) (K.piSeq D) (K.sigSeq D) (K.idSeq D)
    (Expanded.interpretation K D b Expanded.name) (length_ok K D) Expanded.signature
    (Expanded.wf K D b Expanded.name Expanded.raw
      (Expanded.statement_wf (noAxioms Lean.Name)).isClosed (Expanded.raw_mem K D _ b))

/-- Soundness of the structured interpretation for the univalence signature. -/
theorem frontend_sound : Sound (frontend K D b) Expanded.signature :=
  sound_of_wf _ _ (frontend_wf K D b)

/-- The two interpreters return the same partial term at every context. -/
theorem frontend_term (Γ : (sequence K D univMax).CObj) (l : ℕ) (t : Expr Lean.Name)
    (hl : l < univMax + 1) :
    (frontend K D b).ofTerm Γ l t hl =
      (Expanded.interpretation K D b Expanded.name).ofTerm Γ l t hl :=
  lift_term (sequence K D univMax) (K.piSeq D) (K.sigSeq D) (K.idSeq D)
    (Expanded.interpretation K D b Expanded.name) Γ l t hl

/-- The structured interpretation also validates the empty signature. -/
theorem empty_wf : (frontend K D b).Wf (length_ok K D) (noAxioms Lean.Name) where
  ax e := by cases e

/-- Evaluation of the comparison requires no axioms of the interpreted theory. -/
def comparisonValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  letI : Fact ((frontend K D b).Wf (length_ok K D) (noAxioms Lean.Name)) := ⟨empty_wf K D b⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K D b) (slen := length_ok K D)
    Expanded.raw_wf

/-- The total structured interpreter sends the expanded `Identity.toEquiv₀₀`
to the J-defined comparison. -/
theorem toEquiv_agreement : comparisonValue K D b = Univalence.closedComparison K D b := by
  have : Fact ((frontend K D b).Wf (length_ok K D) (noAxioms Lean.Name)) := ⟨empty_wf K D b⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend K D b) (slen := length_ok K D)
      Expanded.raw_wf) ?_
  have h := Expanded.raw_mem K D (Expanded.interpretation K D b Expanded.name) b
  erw [← frontend_term K D b (sequence K D univMax).nilCObj 1 Expanded.raw (by decide)] at h
  exact h

/-- The value of the univalence witness under the total structured interpreter. -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  letI : Fact ((frontend K D b).Wf (length_ok K D) Expanded.signature) := ⟨frontend_wf K D b⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend K D b) (slen := length_ok K D)
    Expanded.witness_wf

/-- The witness evaluates to the original semantic univalence term. -/
theorem univalence_value : witnessValue K D b = K.uaTerm D b := by
  have : Fact ((frontend K D b).Wf (length_ok K D) Expanded.signature) := ⟨frontend_wf K D b⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend K D b) (slen := length_ok K D)
      Expanded.witness_wf)
    ((frontend K D b).mem_ofTerm_ax.mpr ⟨K.uaTerm D b, rfl, ?_⟩)
  change K.uaTerm D b = isTerminal.from (sequence K D univMax).nilCObj.1 ≫ K.uaTerm D b
  rw [show isTerminal.from (sequence K D univMax).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from
    isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

end SimplicialHoTT.PR178.Generic
