/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.SimplicialAgreement
import SimplicialHoTT.Syntax.Funext.Formation

/-!
# Interpreting a derivation of function extensionality

The type `funextType` is the one extracted from HoTTLean's example: the elaborated type of its
function extensionality axiom `HoTT0.funext₀₀` (`RawFunext`). Let `T` be a tower of Kan levels of
length `univMax`, with a bridge `b` for the operations of its level 0. The interpretation of
`funextType` on the levels 0 through 3 of `T`, under the interpretation
`KanUniverseTower.interpretation` of the univalence constant, is defined before choosing any
inhabitant (`interpretedType`). The supplied term `t` is checked in the signature
`Expanded.signature`, with univalence as its only axiom: every derivation of `t : funextType` there
gives a closed term of the interpreted type (`interpret`), which is the interpretation of `t`
(`interpret_mem`).

The declarations in the namespace `KanUniverseTower.Funext` are stated for any tower `T`. Those in
the namespace `Funext` are stated for the simplicial tower of a sequence of cutoffs `K` with
classifiers `D`, under the interpretation `Expanded.interpretation`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `KanUniverseTower.Funext.interpretedType`: the interpretation of `funextType`.
* `KanUniverseTower.Funext.interpret`: the closed term of the interpreted type given by a
  derivation from univalence.
* `Funext.interpretedType`, `Funext.interpret`: the same for `Cutoffs`.

## Main results

* `KanUniverseTower.Funext.interpretedType_mem`, `KanUniverseTower.Funext.interpret_mem`: the
  interpreted type and term are the values of HoTTLean's interpreter on `funextType` and on `t`.
* `KanUniverseTower.Funext.interpret_tp`: the interpreted term lies over the interpreted type.
* `Funext.interpretedType_mem`, `Funext.interpret_mem`, `Funext.interpret_tp`: the same for
  `Cutoffs`.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation SynthLean

namespace SimplicialHoTT.KanUniverseTower.Funext
open SimplicialHoTT.Funext (funextType funext_type_wf)
universe v

variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))
local notation "J" => Expanded.interpretation T b Expanded.name
local notation "len" => T.length_ok

private theorem model_wf : (J).Wf len Expanded.signature :=
  Expanded.wf T b Expanded.name Expanded.raw _ (Expanded.raw_mem T _ b)

/-- Interpret the exact type of the frontend's function extensionality axiom on the tower `T`. -/
def interpretedType : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Ty :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf T b⟩
  (J).interpTy (slen := len) (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

/-- The type `interpretedType` is the value of HoTTLean's interpreter on `funextType` in the empty
context. -/
theorem interpretedType_mem :
    interpretedType T b ∈ (J).ofType T.toUHomSeq.nilCObj 1 funextType
      (by change 1 < 4; decide) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf T b⟩
  exact (J).interpTy_mem (slen := len)
    (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : funextType)

/-- A derivation from univalence gives a closed term over the original type: HoTTLean's total term
interpreter applied to the derivation `ht` of `t : funextType`. -/
def interpret : (T.level 1).Tm (interpretedType T b) :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf T b⟩
  ⟨(J).interpTm (slen := len) ht, (J).interpTm_tp (slen := len) ht⟩

/-- The value of `interpret` is the value of HoTTLean's interpreter on `t` in the empty context. -/
theorem interpret_mem :
    (interpret T b ht).val ∈ (J).ofTerm T.toUHomSeq.nilCObj 1 t (ht.lt_slen len) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf T b⟩
  exact (J).interpTm_mem (slen := len) ht

/-- The value of `interpret` lies over the interpreted function extensionality type. -/
theorem interpret_tp :
    (interpret T b ht).val ≫ (T.level 1).model.tp = interpretedType T b :=
  (interpret T b ht).property

end SimplicialHoTT.KanUniverseTower.Funext

namespace SimplicialHoTT.Funext
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => Expanded.interpretation K D b Expanded.name
local notation "len" => K.length_ok D

private theorem model_wf : (J).Wf len Expanded.signature :=
  KanUniverseTower.Funext.model_wf ((K.kanUniverseTower D).truncate univMax) b

/-- Interpret the exact type of the frontend's function extensionality axiom. -/
def interpretedType : (𝟭_ Kan.{v}) ⟶ (D 1).model.Ty :=
  KanUniverseTower.Funext.interpretedType ((K.kanUniverseTower D).truncate univMax) b

theorem interpretedType_mem :
    interpretedType K D b ∈ (J).ofType (K.seq D).nilCObj 1 funextType
      (by change 1 < 4; decide) :=
  KanUniverseTower.Funext.interpretedType_mem ((K.kanUniverseTower D).truncate univMax) b

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : funextType)

/-- A derivation from univalence gives a closed term over the original type. -/
def interpret : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  KanUniverseTower.Funext.interpret ((K.kanUniverseTower D).truncate univMax) b ht

theorem interpret_mem :
    (interpret K D b ht).val ∈ (J).ofTerm (K.seq D).nilCObj 1 t (ht.lt_slen len) :=
  KanUniverseTower.Funext.interpret_mem ((K.kanUniverseTower D).truncate univMax) b ht

theorem interpret_tp :
    (interpret K D b ht).val ≫ (D 1).model.tp = interpretedType K D b :=
  KanUniverseTower.Funext.interpret_tp ((K.kanUniverseTower D).truncate univMax) b ht

end SimplicialHoTT.Funext
