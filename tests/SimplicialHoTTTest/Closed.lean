/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# The interpretation without hypotheses

Tests for `SimplicialHoTT.Univalence.UniverseCutoffs` and `SimplicialHoTT.Direct.Closed`: the tower
`Direct.univTower` of the direct classifiers at the four inaccessible cardinals
`Cardinal.univ.{i, 4}`, `i < 4`, the bridge `Direct.univBridge` at its level 0, and the results
about HoTTLean's syntax for this tower and this bridge.

The tests of `SimplicialHoTTTest.Interpretation` leave a sequence of cutoffs `K : Cutoffs` as a
variable, which cannot be discharged in Lean. Here no hypothesis is left: each result is stated in
full, for the closed tower and its bridge, and `assert_no_hypotheses` (`SimplicialHoTTTest.DefEq`)
checks that the constants of the library have no argument and no universe parameter. The only
exception is `Direct.univ_core_sound`, whose argument is the type of constants. The sections:

1. The cutoffs: four inaccessible cardinals of `Cardinal.{4}`. They do not form a `Cutoffs`.
2. The tower: its length, its levels 0 through 3, which are the direct classifiers at the cutoffs
   and the only levels that the syntax uses, and the maps that each level classifies.
3. The bridge at level 0, and univalence of this level.
4. The results in full, with no hypotheses.
5. Uses of the results.
6. Instance selection on the direct sequence of a `Cutoffs`, with the closed tower in scope.
-/

open CategoryTheory HomotopicalAlgebra SimplicialHoTT SimplicialHoTT.ClanPresentation
open ChosenTerminal
open SynthLean (univMax Axioms Ctx Expr)
open scoped SSet.modelCategoryQuillen SynthLean

noncomputable section

namespace SimplicialHoTTTest.Closed

/-! ## 1. The cutoffs -/

/-- The cutoffs of the levels 0 through 3 are the cardinals `Cardinal.univ.{i, 4}`. -/
example :
    (univCutoff 0, univCutoff 1, univCutoff 2, univCutoff 3) =
      (Cardinal.univ.{0, 4}, Cardinal.univ.{1, 4}, Cardinal.univ.{2, 4}, Cardinal.univ.{3, 4}) :=
  rfl

/-- These four cardinals increase strictly. -/
example :
    Cardinal.univ.{0, 4} < Cardinal.univ.{1, 4} ∧ Cardinal.univ.{1, 4} < Cardinal.univ.{2, 4} ∧
      Cardinal.univ.{2, 4} < Cardinal.univ.{3, 4} :=
  have lt (i : ℕ) (hi : i < 3) : univCutoff i < univCutoff (i + 1) :=
    univCutoff_strictMonoOn (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
  ⟨lt 0 (by decide), lt 1 (by decide), lt 2 (by decide)⟩

/-- Every cutoff is inaccessible: uncountable, regular and a strong limit. -/
example (i : ℕ) :
    Cardinal.aleph0 < univCutoff i ∧ (univCutoff i).IsRegular ∧ (univCutoff i).IsStrongLimit :=
  Cardinal.isInaccessible_def.mp (univCutoff_inaccessible i)

/-- The cutoffs are constant from 3 on, so they do not form a `Cutoffs`, which asks for a sequence
that is strictly increasing on all of `ℕ`. -/
example : ¬ StrictMono univCutoff :=
  fun h ↦ (h (Nat.lt_succ_self 3)).ne rfl

universe u v in
/-- The sets of cardinality less than `Cardinal.univ.{u, v}` are those in bijection with a type in
`Type u`. -/
theorem mk_lt_univ_iff {S : Type (max (u + 1) v)} :
    Cardinal.mk S < Cardinal.univ.{u, v} ↔ Small.{u} S := by
  rw [Cardinal.small_iff_lift_mk_lt_univ, Cardinal.lift_id'.{u + 1, v}, Cardinal.univ_umax.{u, v}]

/-- For `i < 4`, the sets in `Type 4` of cardinality less than `univCutoff i` are those in bijection
with a type in `Type i`. -/
example (S : Type 4) :
    (Cardinal.mk S < univCutoff 0 ↔ Small.{0} S) ∧ (Cardinal.mk S < univCutoff 1 ↔ Small.{1} S) ∧
      (Cardinal.mk S < univCutoff 2 ↔ Small.{2} S) ∧
        (Cardinal.mk S < univCutoff 3 ↔ Small.{3} S) :=
  ⟨mk_lt_univ_iff.{0, 4}, mk_lt_univ_iff.{1, 4}, mk_lt_univ_iff.{2, 4}, mk_lt_univ_iff.{3, 4}⟩

/-! ## 2. The tower -/

/-- The tower has length 3 (`univMax` is the definition `3`). -/
example : KanUniverseTower.{4} 3 := Direct.univTower

/-- The sequence of universe embeddings on which HoTTLean's interpreter runs has length 3. -/
example : Direct.univTower.toUHomSeq.length = 3 := rfl

/-- The syntax uses no level above 3: every type derivable over any signature has a level at
most 3. -/
example {χ : Type*} {E : Axioms χ} {Γ : Ctx χ} {l : ℕ} {A : Expr χ} (h : E ∣ Γ ⊢[l] A) : l ≤ 3 :=
  h.le_univMax

check_defeq level_zero :
  Direct.univTower.toUHomSeq[0] ≟
    (Direct.classifier Cardinal.univ.{0, 4} Cardinal.IsInaccessible.univ).model
check_defeq level_one :
  Direct.univTower.toUHomSeq[1]'(by decide) ≟
    (Direct.classifier Cardinal.univ.{1, 4} Cardinal.IsInaccessible.univ).model
check_defeq level_two :
  Direct.univTower.toUHomSeq[2]'(by decide) ≟
    (Direct.classifier Cardinal.univ.{2, 4} Cardinal.IsInaccessible.univ).model
check_defeq level_three :
  Direct.univTower.toUHomSeq[3]'(by decide) ≟
    (Direct.classifier Cardinal.univ.{3, 4} Cardinal.IsInaccessible.univ).model
check_defeq ops_zero :
  Direct.univTower.ops 0 ≟
    (Direct.classifier _ (univCutoff_inaccessible 0)).ops (univCutoff_inaccessible 0)

/-- The level `i` classifies exactly the Kan fibrations in `SSet.{4}` whose fibres in every
simplicial degree have cardinality less than `univCutoff i`. -/
example (i : ℕ) {X Y : SSet.{4}} (f : X ⟶ Y) :
    (∃ (a : Y ⟶ (Direct.univTower.level i).base) (b : X ⟶ (Direct.univTower.level i).total),
        IsPullback b f (Direct.univTower.level i).p a) ↔
      Fibration f ∧ ∀ n (y : Y.obj n), Cardinal.mk {x // f.app n x = y} < univCutoff i :=
  ((Direct.classifier _ (univCutoff_inaccessible i)).classify f).symm

/-! ## 3. The bridge at level 0 -/

/-- The direct bridge at the lowest cutoff is a bridge for level 0 of the tower. -/
example : Bridge (Direct.univTower.ops 0) := Direct.bridgeAt (univCutoff_inaccessible 0)

check_defeq univBridge_witnesses :
  Direct.univBridge.witnesses ≟ Direct.witnesses Cardinal.IsInaccessible.univ.{0, 4}

/-- Univalence of level 0: the comparison defined by identity elimination, from the paths of
codes to the interpreted type of equivalences, has bi-inverse data over the pairs of codes. -/
example :
    Labelled.BiInverse (Direct.univTower.ops 0).codePaths.p
      ((Direct.univTower.ops 0).p (Direct.univTower.ops 0).interpretation.equivCode)
      (Direct.univTower.ops 0).comparison.hom :=
  Direct.univBridge.univalence

/-! ## 4. The results in full

The definitions first, by their values, then each result of `SimplicialHoTT.Direct.Closed` with its
type written out for `Direct.univTower` and `Direct.univBridge`. -/

check_defeq univTower_value :
  Direct.univTower ≟
    KanUniverseTower.ofClassifiers (n := univMax) univCutoff univCutoff_inaccessible
      univCutoff_strictMonoOn fun i ↦ Direct.classifier (univCutoff i) (univCutoff_inaccessible i)
check_defeq univBridge_value : Direct.univBridge ≟ Direct.bridgeAt (univCutoff_inaccessible 0)
check_defeq univFrontend_value :
  Direct.univFrontend ≟ Direct.univTower.interpretation Direct.univBridge Expanded.name
check_defeq univUaTerm_value : Direct.univUaTerm ≟ Direct.univTower.uaTerm Direct.univBridge
check_defeq univUaTerm_levels :
  Direct.univUaTerm ≟
    (Direct.levels (univCutoff_inaccessible 0) (univCutoff_inaccessible 1)
        (univCutoff_strictMonoOn (by simp) (by simp) Nat.zero_lt_one)).closedUnivalence
      (Direct.successor (univCutoff_inaccessible 0) (univCutoff_inaccessible 1)
        (univCutoff_strictMonoOn (by simp) (by simp) Nat.zero_lt_one))
      (Direct.bridgeAt (univCutoff_inaccessible 0))
check_defeq univFunext₀₀_value :
  Direct.univFunext₀₀ ≟ Direct.univTower.funext Direct.univBridge

/-- The tower of the direct classifiers at the four universe cardinals: a tower of length `univMax`
in `SSet.{4}`. -/
example : KanUniverseTower.{4} univMax := Direct.univTower

/-- The univalence criterion at its level 0. -/
example : Bridge (Direct.univTower.ops 0) := Direct.univBridge

/-- Soundness for the syntax without constants, for any type of constants. -/
example (χ : Type*) :
    Sound (Model.UnstructuredUniverse.Interpretation.empty χ Direct.univTower.toUHomSeq)
      (noAxioms χ) :=
  Direct.univ_core_sound χ

/-- The closed univalence term, a closed term of level 1. -/
example : 𝟭_ Kan.{4} ⟶ (Direct.univTower.level 1).model.Tm := Direct.univUaTerm

/-- The type of the closed univalence term. -/
example :
    Direct.univUaTerm ≫ (Direct.univTower.level 1).model.tp =
      FamilySyntax.witnessCode Direct.univTower.toUHomSeq Direct.univTower.length_ok
        (Direct.univTower.uaBody Direct.univBridge) :=
  Direct.univUaTerm_tp

/-- The interpretation of the univalence constant. -/
example : Model.UnstructuredUniverse.Interpretation Lean.Name Direct.univTower.toUHomSeq :=
  Direct.univFrontend

/-- The elaborated `Identity.toEquiv₀₀` denotes the comparison defined by identity elimination. -/
example :
    Expanded.interpret (Direct.univTower.interpretation Direct.univBridge Expanded.name)
        Direct.univTower.length_ok =
      KanUniverseTower.Univalence.closedComparison Direct.univTower Direct.univBridge :=
  Direct.univ_toEquiv_agreement

/-- Soundness for the signature whose only constant asserts univalence for the elaborated
`Identity.toEquiv₀₀`. -/
example :
    Sound (Direct.univTower.interpretation Direct.univBridge Expanded.name) Expanded.signature :=
  Direct.univ_frontend_sound

/-- The univalence constant denotes the closed univalence term. -/
example :
    KanUniverseTower.Expanded.witnessValue Direct.univTower Direct.univBridge =
      Direct.univUaTerm :=
  Direct.univ_univalence_value

/-- Function extensionality: a closed term of level 1 of the interpreted type. -/
example :
    (Direct.univTower.level 1).Tm
      (KanUniverseTower.Funext.interpretedType Direct.univTower Direct.univBridge) :=
  Direct.univFunext₀₀

/-- Its value is HoTTLean's interpretation, in the empty context, of the term that the syntax
derives from the univalence constant. -/
example :
    Direct.univFunext₀₀.val ∈
      (Direct.univTower.interpretation Direct.univBridge Expanded.name).ofTerm
        Direct.univTower.toUHomSeq.nilCObj 1 Funext.Derivation.value
        (Funext.derived_wf.lt_slen Direct.univTower.length_ok) :=
  Direct.univFunext₀₀_mem

/-- Its value lies over the interpreted function extensionality type. -/
example :
    Direct.univFunext₀₀.val ≫ (Direct.univTower.level 1).model.tp =
      KanUniverseTower.Funext.interpretedType Direct.univTower Direct.univBridge :=
  Direct.univFunext₀₀_tp

assert_no_hypotheses
  Direct.univTower Direct.univBridge Direct.univUaTerm Direct.univUaTerm_tp Direct.univFrontend
  Direct.univ_toEquiv_agreement Direct.univ_frontend_sound Direct.univ_univalence_value
  Direct.univFunext₀₀ Direct.univFunext₀₀_mem Direct.univFunext₀₀_tp

/-! Controls: soundness for a variable `K : Cutoffs.{v}` has a universe parameter, and the
sequence of cutoffs has an argument. -/

/-- error: SimplicialHoTT.Direct.frontend_sound has the universe parameters [v] -/
#guard_msgs in
assert_no_hypotheses Direct.frontend_sound

/-- error: SimplicialHoTT.univCutoff has an argument: its type is ℕ → Cardinal.{4} -/
#guard_msgs in
assert_no_hypotheses univCutoff

/-! ## 5. Uses of the results -/

/-- The univalence constant is interpreted at level 1 by the closed univalence term. -/
example : Direct.univFrontend.ax Expanded.name 1 (by decide) = some Direct.univUaTerm := rfl

/-- Soundness interprets the function extensionality term derived from univalence. -/
example : Direct.univFrontend.WfTmIH [] 1 Funext.funextType Funext.Derivation.value :=
  Direct.univ_frontend_sound.2.2.2.1 Funext.derived_wf

/-- Rewriting with the agreement gives the type of the interpreted comparison,
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)`. -/
example :
    Expanded.interpret Direct.univFrontend Direct.univTower.length_ok ≫
        (Direct.univTower.level 1).model.tp =
      Direct.univTower.lowerPair.closeType Direct.univTower.embedding
        (KanUniverseTower.Univalence.arrowCode Direct.univTower) := by
  rw [Direct.univ_toEquiv_agreement]
  exact KanUniverseTower.Univalence.closedComparison_tp _ _

/-- Rewriting with the value of the univalence constant gives its type. -/
example :
    KanUniverseTower.Expanded.witnessValue Direct.univTower Direct.univBridge ≫
        (Direct.univTower.level 1).model.tp =
      FamilySyntax.witnessCode Direct.univTower.toUHomSeq Direct.univTower.length_ok
        (Direct.univTower.uaBody Direct.univBridge) := by
  rw [Direct.univ_univalence_value, Direct.univUaTerm_tp]

/-- HoTTLean's interpreter is a partial function, so the value of `Direct.univFunext₀₀` is its only
value on the term derived from univalence. -/
example (t : 𝟭_ Kan.{4} ⟶ (Direct.univTower.level 1).model.Tm)
    (ht : t ∈ Direct.univFrontend.ofTerm Direct.univTower.toUHomSeq.nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen Direct.univTower.length_ok)) :
    t = Direct.univFunext₀₀.val :=
  Part.mem_unique ht Direct.univFunext₀₀_mem

/-- The type of `Direct.univFunext₀₀` is HoTTLean's interpretation of the function extensionality
type. -/
example :
    Direct.univFunext₀₀.val ≫ (Direct.univTower.level 1).model.tp ∈
      Direct.univFrontend.ofType Direct.univTower.toUHomSeq.nilCObj 1 Funext.funextType
        (Funext.derived_wf.wf_tp.lt_slen Direct.univTower.length_ok) := by
  rw [Direct.univFunext₀₀_tp]
  exact KanUniverseTower.Funext.interpretedType_mem _ _

/-! ## 6. Instance selection

`Direct.sequence K` is definitionally the sequence of a tower, and the instances of the towers are
in scope. The instances found for it are its own, `Cutoffs.piSeq`, `Cutoffs.sigSeq` and
`Cutoffs.idSeq` (as for any classifiers, `SimplicialHoTTTest.KanLevels`); those found for the closed
tower are the instances of towers. The messages are printed without field notation, so that they
name the instances in full. -/

section
open Direct
universe v
variable (K : Cutoffs.{v})

/-- info: Cutoffs.piSeq K (classifiers K) -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth (Direct.sequence K).PiSeq

/-- info: Cutoffs.sigSeq K (classifiers K) -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth (Direct.sequence K).SigSeq

/-- info: Cutoffs.idSeq K (classifiers K) -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth (Direct.sequence K).IdSeq

/-- info: KanUniverseTower.piSeq univTower -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth univTower.toUHomSeq.PiSeq

/-- info: KanUniverseTower.sigSeq univTower -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth univTower.toUHomSeq.SigSeq

/-- info: KanUniverseTower.idSeq univTower -/
#guard_msgs in
set_option pp.fieldNotation false in
#synth univTower.toUHomSeq.IdSeq

end

end SimplicialHoTTTest.Closed

end
