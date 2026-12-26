/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Funext
import SimplicialHoTT.Direct.Closed

/-!
# The structured semantics without hypotheses

The results of `Bridge.Frontend` and `Bridge.Funext` for the direct presentation have the cutoffs
`K : Cutoffs` as an input: an infinite strictly increasing sequence of inaccessible cardinals in one
universe, which Lean does not provide. The syntax has only the levels 0 through `univMax = 3`, and
the interpreter uses no others, so four inaccessible cardinals in one universe are enough. Lean
provides these: `Cardinal.univ.{i, 4}`, for i < 4, are four inaccessible cardinals in the one
universe `Cardinal.{4}`, strictly increasing in i. `Direct.univTower` is the tower of the direct
classifiers at these cutoffs, and `Direct.univBridge` is its bridge at level 0, the univalence
criterion. The results here are those for any tower of Kan levels with a bridge
(`Bridge.Interpretation`, `Bridge.GenericFrontend` and `Bridge.Funext`) at this tower and this
bridge, so no hypothesis is left. The model lives in the simplicial sets `SSet.{4}`.

## Main definitions

* `PR178.univFrontend`: the structured interpretation of `Expanded.signature`.
* `PR178.univFunext₀₀`: function extensionality, the value of `Funext.Derivation.value` under the
  total structured interpreter.

## Main results

* `PR178.univ_core_sound`: soundness for the signature without axioms.
* `PR178.univ_frontend_sound`: soundness for `Expanded.signature`, whose only axiom is univalence
  for the elaborated `Identity.toEquiv₀₀`.
* `PR178.univ_toEquiv_agreement`: the elaborated `Identity.toEquiv₀₀` denotes the comparison defined
  by identity elimination.
* `PR178.univ_univalence_value`: the univalence constant denotes the closed univalence term.
* `PR178.univFunext₀₀_mem`, `PR178.univFunext₀₀_tp`: `univFunext₀₀` is the structured interpretation
  of `Funext.Derivation.value` in the empty context, and it lies over the interpreted function
  extensionality type.
* `PR178.univFunext₀₀_agreement`: `univFunext₀₀` is the value that the unstructured interpreter
  gives to `Funext.Derivation.value`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model SimplicialHoTT.ClanPresentation

namespace SimplicialHoTT.PR178

/-- HoTTLean's syntax without axioms is sound for the structured sequence of the tower
`Direct.univTower`. -/
theorem univ_core_sound (χ : Type*) :
    Sound (StructuredUniverse.Interpretation.empty χ (towerSequence Direct.univTower))
      (noAxioms χ) :=
  towerSequence.core_sound Direct.univTower χ le_rfl

/-- The structured interpretation of `Expanded.signature` on the tower `Direct.univTower`: the
univalence constant is interpreted by the closed univalence term
`Direct.univTower.uaTerm Direct.univBridge`, and no other constant is interpreted. -/
def univFrontend : StructuredUniverse.Interpretation Lean.Name (towerSequence Direct.univTower) :=
  towerSequence.frontend Direct.univTower Direct.univBridge

/-- Soundness of `univFrontend` for the signature whose only axiom is univalence for the elaborated
`Identity.toEquiv₀₀`. There is no hypothesis: Lean provides the four inaccessible cutoffs of
`Direct.univTower`, and `Direct.univBridge` is the univalence criterion for its level 0. -/
theorem univ_frontend_sound : Sound univFrontend Expanded.signature :=
  towerSequence.frontend_sound Direct.univTower Direct.univBridge

/-- The total structured interpreter sends the expanded `Identity.toEquiv₀₀` to the J-defined
comparison of `Direct.univTower`. -/
theorem univ_toEquiv_agreement :
    towerSequence.comparisonValue Direct.univTower Direct.univBridge =
      KanUniverseTower.Univalence.closedComparison Direct.univTower Direct.univBridge :=
  towerSequence.toEquiv_agreement Direct.univTower Direct.univBridge

/-- The total structured interpreter sends the univalence constant to the closed univalence term of
`Direct.univTower`. -/
theorem univ_univalence_value :
    towerSequence.witnessValue Direct.univTower Direct.univBridge =
      Direct.univTower.uaTerm Direct.univBridge :=
  towerSequence.univalence_value Direct.univTower Direct.univBridge

/-- Function extensionality in the structured semantics of the tower `Direct.univTower`: the value
of `Funext.Derivation.value`, which the syntax derives from the univalence constant alone, under the
total structured interpreter. -/
def univFunext₀₀ : (𝟭_ Kan.{4}) ⟶ (Direct.univTower.level 1).model.Tm :=
  towerSequence.funext₀₀ Direct.univTower Direct.univBridge

/-- The term `univFunext₀₀` is the structured interpretation of `Funext.Derivation.value` in the
empty context. -/
theorem univFunext₀₀_mem :
    univFunext₀₀ ∈ univFrontend.ofTerm (towerSequence Direct.univTower).nilCObj 1
      Funext.Derivation.value (by change 1 < 4; decide) :=
  towerSequence.funext₀₀_mem Direct.univTower Direct.univBridge

/-- The term `univFunext₀₀` lies over the interpreted function extensionality type. -/
theorem univFunext₀₀_tp :
    univFunext₀₀ ≫ (Direct.univTower.level 1).model.tp =
      towerSequence.funextTypeValue Direct.univTower Direct.univBridge :=
  towerSequence.funext₀₀_tp Direct.univTower Direct.univBridge

/-- The term `univFunext₀₀` is the value of the unstructured interpreter on
`Funext.Derivation.value` (`KanUniverseTower.funext`). -/
theorem univFunext₀₀_agreement :
    univFunext₀₀ = (Direct.univTower.funext Direct.univBridge).val :=
  towerSequence.funext₀₀_agreement Direct.univTower Direct.univBridge

end SimplicialHoTT.PR178
