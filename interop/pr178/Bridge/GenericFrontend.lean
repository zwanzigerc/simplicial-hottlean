/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Interpretation
import Bridge.Lift
import SimplicialHoTT.Interpretation.FrontendUnivalence

/-!
# The univalence signature for any tower of Kan levels

Let `T` be a tower of Kan levels of length `univMax`, with a bridge `b` for the operations of its
level 0, the univalence criterion for its display. The structured interpretation
`towerSequence.frontend T b` on `towerSequence T` keeps the assignment of
`KanUniverseTower.interpretation` to the sole named axiom, the univalence constant. It is sound for
`Expanded.signature`, and it returns the same partial types and terms as the unstructured
interpretation. The total structured interpreter sends the expanded `Identity.toEquiv₀₀` to the
J-defined comparison of the tower, and the univalence constant to the closed univalence term
`T.uaTerm b`.

For a family `D` of classifiers at the cutoffs `K` with a bridge at level 0, the declarations in the
namespace `PR178.Generic` are those for the tower `(K.kanUniverseTower D).truncate univMax`, on
`sequence K D univMax`. `Bridge.Frontend` instantiates these for the direct presentation.

## Main definitions

* `PR178.towerSequence.frontend`: the structured interpretation of `Expanded.signature`.
* `PR178.towerSequence.comparisonValue`, `PR178.towerSequence.witnessValue`: the values of the
  elaborated comparison and of the univalence constant under the total structured interpreter.
* `PR178.Generic.frontend`, `PR178.Generic.comparisonValue`, `PR178.Generic.witnessValue`: the same
  for a family of classifiers.

## Main results

* `PR178.towerSequence.frontend_wf`, `PR178.towerSequence.frontend_sound`: well-formedness and
  soundness for `Expanded.signature`.
* `PR178.towerSequence.frontend_type`, `PR178.towerSequence.frontend_term`: the structured and
  unstructured interpreters agree on types and terms.
* `PR178.towerSequence.toEquiv_agreement`: the elaborated comparison denotes
  `KanUniverseTower.Univalence.closedComparison`.
* `PR178.towerSequence.univalence_value`: the univalence constant denotes `KanUniverseTower.uaTerm`.
* `PR178.Generic.frontend_wf`, `PR178.Generic.frontend_sound`, `PR178.Generic.frontend_type`,
  `PR178.Generic.frontend_term`, `PR178.Generic.toEquiv_agreement`,
  `PR178.Generic.univalence_value`: the same for a family of classifiers, with
  `Univalence.closedComparison` and `Cutoffs.uaTerm`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model Model.StructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178.towerSequence
universe v
variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

/-- The sequence of the tower is long enough for the syntax. -/
theorem length_ok : univMax ≤ (towerSequence T).length := le_rfl

/-- The structured interpretation on `towerSequence T` that keeps the assignment of
`KanUniverseTower.interpretation`: the univalence constant is interpreted by the closed univalence
term `T.uaTerm b`, and no other constant is interpreted. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (towerSequence T) :=
  StructuredUniverse.Interpretation.ofUnstructured (s := towerSequence T)
    (T.interpretation b Expanded.name)

/-- The structured interpretation validates the univalence signature. -/
theorem frontend_wf : (frontend T b).Wf (length_ok T) Expanded.signature :=
  lift_wf (towerSequence T) (KanUniverseTower.piSeq T) (KanUniverseTower.sigSeq T)
    (KanUniverseTower.idSeq T) (T.interpretation b Expanded.name) (length_ok T) Expanded.signature
    (KanUniverseTower.Expanded.wf T b Expanded.name Expanded.raw
      (Expanded.statement_wf (noAxioms Lean.Name)).isClosed
      (KanUniverseTower.Expanded.raw_mem T _ b))

/-- Soundness of the structured interpretation for the signature whose only axiom is univalence for
the elaborated `Identity.toEquiv₀₀`, on every tower `T` of Kan levels of length `univMax` whose
level 0 satisfies the univalence criterion. The criterion `b` is the only hypothesis besides the
tower. -/
theorem frontend_sound : Sound (frontend T b) Expanded.signature :=
  sound_of_wf _ _ (frontend_wf T b)

/-- The two interpreters return the same partial type at every context. -/
theorem frontend_type (Γ : (towerSequence T).CObj) (l : ℕ) (A : Expr Lean.Name)
    (hl : l < univMax + 1) :
    (frontend T b).ofType Γ l A hl = (T.interpretation b Expanded.name).ofType Γ l A hl :=
  lift_type (towerSequence T) (KanUniverseTower.piSeq T) (KanUniverseTower.sigSeq T)
    (KanUniverseTower.idSeq T) (T.interpretation b Expanded.name) Γ l A hl

/-- The two interpreters return the same partial term at every context. -/
theorem frontend_term (Γ : (towerSequence T).CObj) (l : ℕ) (t : Expr Lean.Name)
    (hl : l < univMax + 1) :
    (frontend T b).ofTerm Γ l t hl = (T.interpretation b Expanded.name).ofTerm Γ l t hl :=
  lift_term (towerSequence T) (KanUniverseTower.piSeq T) (KanUniverseTower.sigSeq T)
    (KanUniverseTower.idSeq T) (T.interpretation b Expanded.name) Γ l t hl

/-- The structured interpretation also validates the empty signature. -/
theorem empty_wf : (frontend T b).Wf (length_ok T) (noAxioms Lean.Name) where
  ax e := by cases e

/-- The value of the expanded `Identity.toEquiv₀₀` under the total structured interpreter. Its
evaluation requires no axioms of the interpreted theory. -/
def comparisonValue : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  letI : Fact ((frontend T b).Wf (length_ok T) (noAxioms Lean.Name)) := ⟨empty_wf T b⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend T b) (slen := length_ok T)
    Expanded.raw_wf

/-- The total structured interpreter sends the expanded `Identity.toEquiv₀₀` to the J-defined
comparison of the tower, the value that the unstructured interpreter gives
(`KanUniverseTower.agreement`). -/
theorem toEquiv_agreement :
    comparisonValue T b = KanUniverseTower.Univalence.closedComparison T b := by
  have : Fact ((frontend T b).Wf (length_ok T) (noAxioms Lean.Name)) := ⟨empty_wf T b⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend T b) (slen := length_ok T)
      Expanded.raw_wf) ?_
  have h := KanUniverseTower.Expanded.raw_mem T (T.interpretation b Expanded.name) b
  erw [← frontend_term T b (towerSequence T).nilCObj 1 Expanded.raw (by decide)] at h
  exact h

/-- The value of the univalence witness under the total structured interpreter. -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  letI : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend T b) (slen := length_ok T)
    Expanded.witness_wf

/-- The witness evaluates to the closed univalence term of the tower (`KanUniverseTower.uaTerm`),
the value that the unstructured interpreter gives (`KanUniverseTower.witness_eq`). -/
theorem univalence_value : witnessValue T b = T.uaTerm b := by
  have : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  refine Part.mem_unique
    (StructuredUniverse.Interpretation.interpTm_mem (I := frontend T b) (slen := length_ok T)
      Expanded.witness_wf)
    ((frontend T b).mem_ofTerm_ax.mpr ⟨T.uaTerm b, rfl, ?_⟩)
  change T.uaTerm b = isTerminal.from (towerSequence T).nilCObj.1 ≫ T.uaTerm b
  rw [show isTerminal.from (towerSequence T).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from
    isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

end SimplicialHoTT.PR178.towerSequence

namespace SimplicialHoTT.PR178.Generic
universe v
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The prefix through `univMax` is long enough for the syntax. -/
theorem length_ok : univMax ≤ (sequence K D univMax).length :=
  towerSequence.length_ok ((K.kanUniverseTower D).truncate univMax)

/-- The structured interpretation that keeps the original assignment to the
sole named axiom. -/
def frontend : StructuredUniverse.Interpretation Lean.Name (sequence K D univMax) :=
  towerSequence.frontend ((K.kanUniverseTower D).truncate univMax) b

/-- The structured interpretation validates the univalence signature. -/
theorem frontend_wf : (frontend K D b).Wf (length_ok K D) Expanded.signature :=
  towerSequence.frontend_wf ((K.kanUniverseTower D).truncate univMax) b

/-- Soundness of the structured interpretation for the univalence signature. -/
theorem frontend_sound : Sound (frontend K D b) Expanded.signature :=
  towerSequence.frontend_sound ((K.kanUniverseTower D).truncate univMax) b

/-- The two interpreters return the same partial type at every context. -/
theorem frontend_type (Γ : (sequence K D univMax).CObj) (l : ℕ) (A : Expr Lean.Name)
    (hl : l < univMax + 1) :
    (frontend K D b).ofType Γ l A hl =
      (Expanded.interpretation K D b Expanded.name).ofType Γ l A hl :=
  towerSequence.frontend_type ((K.kanUniverseTower D).truncate univMax) b Γ l A hl

/-- The two interpreters return the same partial term at every context. -/
theorem frontend_term (Γ : (sequence K D univMax).CObj) (l : ℕ) (t : Expr Lean.Name)
    (hl : l < univMax + 1) :
    (frontend K D b).ofTerm Γ l t hl =
      (Expanded.interpretation K D b Expanded.name).ofTerm Γ l t hl :=
  towerSequence.frontend_term ((K.kanUniverseTower D).truncate univMax) b Γ l t hl

/-- The structured interpretation also validates the empty signature. -/
theorem empty_wf : (frontend K D b).Wf (length_ok K D) (noAxioms Lean.Name) :=
  towerSequence.empty_wf ((K.kanUniverseTower D).truncate univMax) b

/-- The value of the expanded `Identity.toEquiv₀₀` under the total structured interpreter. Its
evaluation requires no axioms of the interpreted theory. -/
def comparisonValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  towerSequence.comparisonValue ((K.kanUniverseTower D).truncate univMax) b

/-- The total structured interpreter sends the expanded `Identity.toEquiv₀₀`
to the J-defined comparison. -/
theorem toEquiv_agreement : comparisonValue K D b = Univalence.closedComparison K D b :=
  towerSequence.toEquiv_agreement ((K.kanUniverseTower D).truncate univMax) b

/-- The value of the univalence witness under the total structured interpreter. -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  towerSequence.witnessValue ((K.kanUniverseTower D).truncate univMax) b

/-- The witness evaluates to the original semantic univalence term. -/
theorem univalence_value : witnessValue K D b = K.uaTerm D b :=
  towerSequence.univalence_value ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.PR178.Generic
