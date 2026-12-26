/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Direct.Univalence
import SimplicialHoTT.Interpretation.ModelFunext
import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.UniverseCutoffs

/-!
# The direct presentation: the interpretation without hypotheses

The modules `Direct.Soundness`, `Direct.Agreement` and `Direct.Funext` interpret HoTTLean's syntax
in the direct presentation for a variable `K : Cutoffs`, an infinite strictly increasing sequence of
inaccessible cardinals in one universe. Lean does not provide such a sequence. The inaccessible
cardinals that it provides in `Cardinal.{v}` are `Cardinal.univ.{i, v}` for `i < v`
(`Cardinal.IsInaccessible.univ`), finitely many in each universe.

The interpretation needs only four of them. HoTTLean's syntax has the universe levels 0 through
`univMax = 3`, and its interpreter uses only the levels 0 through 3 of a tower. The cardinals
`Cardinal.univ.{i, 4}` for `i < 4` are four inaccessible cardinals in the one universe
`Cardinal.{4}`, strictly increasing in `i` (`univCutoff`). The direct classifiers at these cutoffs
form a tower of Kan levels of length `univMax`, `Direct.univTower`. Its level 0 satisfies the
univalence criterion by the direct bridge at the lowest cutoff, `Direct.univBridge`: the object of
bi-inverse data is a Kan fibration over the pairs of codes, and its reflexivity section is a weak
equivalence (`Direct.witnesses`).

The results of this module are the theorems about towers of Kan levels with a bridge for the
operations of their level 0 (`KanUniverseTower.frontend_sound` and the others), for this tower and
this bridge. They have no hypotheses: neither univalence, nor function extensionality of the model,
nor any inaccessible cardinal is assumed.

The model lives in `SSet.{4}`, the simplicial sets in `Type 4`. Its contexts are the Kan complexes
in `SSet.{4}`. Its level `i ≤ 3` classifies the Kan fibrations in `SSet.{4}` whose fibres in every
simplicial degree have cardinality less than `Cardinal.univ.{i, 4}`, that is, are in bijection with
types in `Type i` (`Cardinal.small_iff_lift_mk_lt_univ`).

## Main definitions

* `Direct.univTower`: the direct classifiers at the cutoffs `univCutoff`, as a tower of Kan levels
  of length `univMax`.
* `Direct.univBridge`: the direct bridge at level 0 of this tower.
* `Direct.univUaTerm`: the closed univalence term of this tower.
* `Direct.univFrontend`: the interpretation of `Expanded.signature` on this tower.
* `Direct.univFunext₀₀`: the interpretation of `Funext.Derivation.value`, the function
  extensionality term derived from univalence.

## Main results

* `Direct.univ_core_sound`: soundness of HoTTLean's syntax without constants.
* `Direct.univUaTerm_tp`: the type of the closed univalence term.
* `Direct.univ_toEquiv_agreement`: the interpreted `Identity.toEquiv₀₀` is the closed comparison
  defined by identity elimination.
* `Direct.univ_frontend_sound`: soundness of `Direct.univFrontend` for `Expanded.signature`.
* `Direct.univ_univalence_value`: the univalence constant evaluates to `Direct.univUaTerm`.
* `Direct.univFunext₀₀_mem`, `Direct.univFunext₀₀_tp`: `Direct.univFunext₀₀` is HoTTLean's
  interpretation of `Funext.Derivation.value`, and it lies over the interpreted function
  extensionality type.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation SynthLean

namespace SimplicialHoTT.Direct

/-! ### The tower and its bridge -/

/-- The direct classifiers at the four inaccessible cardinals `Cardinal.univ.{i, 4}`, `i < 4`
(`univCutoff`), as the levels `0, …, 3` of a tower of Kan levels in `SSet.{4}`. These are all the
levels that HoTTLean's interpreter uses, since `univMax = 3`. The tower has no hypotheses: the
cutoffs are inaccessible (`univCutoff_inaccessible`) and strictly increasing on `0, …, 3`
(`univCutoff_strictMonoOn`). -/
def univTower : KanUniverseTower.{4} univMax :=
  .ofClassifiers univCutoff univCutoff_inaccessible univCutoff_strictMonoOn
    fun i => classifier (univCutoff i) (univCutoff_inaccessible i)

/-- Level 0 of `univTower` satisfies the univalence criterion: the direct bridge
`Direct.bridgeAt` at the lowest cutoff `Cardinal.univ.{0, 4}`. The operations of this level are
definitionally those of the direct classifier at this cutoff. -/
def univBridge : Bridge (univTower.ops 0) :=
  bridgeAt (univCutoff_inaccessible 0)

/-- HoTTLean's syntax without constants is sound for the levels 0 through 3 of `univTower`. -/
theorem univ_core_sound (χ : Type*) :
    Sound (Model.UnstructuredUniverse.Interpretation.empty χ univTower.toUHomSeq) (noAxioms χ) :=
  univTower.core_sound χ

/-! ### The closed univalence term -/

/-- The closed univalence term of `univTower` (`KanUniverseTower.uaTerm`): the semantic bi-inverse
data for the comparison `Id(A, B) → (El A ≃ El B)` defined by identity elimination, abstracted over
the two codes `A B : U₀` of level 0. It is a closed term of level 1. -/
def univUaTerm : (𝟭_ Kan.{4}) ⟶ (univTower.level 1).model.Tm :=
  univTower.uaTerm univBridge

/-- The closed univalence term `univUaTerm` has the closed type `Π (A B : U₀), uaBody`, where
`KanUniverseTower.uaBody` is the type of bi-inverse data for the comparison at `A` and `B`. -/
theorem univUaTerm_tp :
    univUaTerm ≫ (univTower.level 1).model.tp =
      FamilySyntax.witnessCode univTower.toUHomSeq univTower.length_ok
        (univTower.uaBody univBridge) :=
  univTower.uaTerm_tp univBridge

/-! ### Agreement and soundness for HoTTLean's frontend -/

/-- The interpretation of `Expanded.signature` on `univTower`: the constant
`SimplicialHoTT.univalence` denotes the closed univalence term `univUaTerm`, and no other name is
interpreted. -/
abbrev univFrontend : Model.UnstructuredUniverse.Interpretation Lean.Name univTower.toUHomSeq :=
  univTower.interpretation univBridge Expanded.name

/-- HoTTLean's total interpreter under `univFrontend`, applied to the elaborated value of
`Identity.toEquiv₀₀` at its elaborated type, returns the comparison of `univTower` defined by
identity elimination, abstracted over both codes
(`KanUniverseTower.Univalence.closedComparison`). -/
theorem univ_toEquiv_agreement :
    Expanded.interpret univFrontend univTower.length_ok =
      KanUniverseTower.Univalence.closedComparison univTower univBridge :=
  univTower.agreement univFrontend univBridge

/-- Soundness of `univFrontend` for the signature whose only constant asserts univalence for the
elaborated `Identity.toEquiv₀₀`, with no hypotheses. Every context, type and term derivable over
`Expanded.signature` is interpreted on the levels 0 through 3 of `univTower`, in Kan complexes in
`SSet.{4}`, each term with its interpreted type, and judgmentally equal types and terms are
interpreted equally (`Sound`). -/
theorem univ_frontend_sound : Sound univFrontend Expanded.signature :=
  univTower.frontend_sound univBridge

/-- HoTTLean's total interpreter evaluates the univalence constant under `univFrontend` to the
closed univalence term `univUaTerm`. -/
theorem univ_univalence_value :
    KanUniverseTower.Expanded.witnessValue univTower univBridge = univUaTerm :=
  univTower.witness_eq univBridge

/-! ### Function extensionality -/

/-- Function extensionality in the model, with no hypotheses: the interpretation under
`univFrontend` of `Funext.Derivation.value`, a term derived from the univalence constant alone whose
type is exactly the elaborated type of HoTTLean's axiom `HoTT0.funext₀₀`. It is a closed term of
level 1 of the interpreted function extensionality type. -/
def univFunext₀₀ :
    (univTower.level 1).Tm (KanUniverseTower.Funext.interpretedType univTower univBridge) :=
  univTower.funext univBridge

/-- The value of `univFunext₀₀` is HoTTLean's interpretation of `Funext.Derivation.value` in the
empty context under `univFrontend`. -/
theorem univFunext₀₀_mem :
    univFunext₀₀.val ∈ univFrontend.ofTerm univTower.toUHomSeq.nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen univTower.length_ok) :=
  univTower.funext_mem univBridge

/-- The value of `univFunext₀₀` lies over the interpreted function extensionality type, which is
HoTTLean's interpretation of `Funext.funextType` in the empty context under `univFrontend`
(`KanUniverseTower.Funext.interpretedType_mem`). -/
theorem univFunext₀₀_tp :
    univFunext₀₀.val ≫ (univTower.level 1).model.tp =
      KanUniverseTower.Funext.interpretedType univTower univBridge :=
  univTower.funext_tp univBridge

end SimplicialHoTT.Direct
