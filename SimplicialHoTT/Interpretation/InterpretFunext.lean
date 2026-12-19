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
function extensionality axiom `HoTT0.funext₀₀` (`RawFunext`). Its interpretation in the simplicial
tower, under the interpretation `Expanded.interpretation` of the univalence constant, is defined
before choosing any inhabitant (`interpretedType`). The supplied term `t` is checked in the
signature `Expanded.signature`, with univalence as its only axiom: every derivation of
`t : funextType` there gives a closed term of the interpreted type (`interpret`), which is the
interpretation of `t` (`interpret_mem`).

## Main definitions

* `interpretedType`: the interpretation of `funextType`.
* `interpret`: the closed term of the interpreted type given by a derivation from univalence.

## Main results

* `interpretedType_mem`, `interpret_mem`: the interpreted type and term are the values of
  HoTTLean's interpreter on `funextType` and on `t`.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})
namespace Funext

variable (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => Expanded.interpretation K D b Expanded.name
local notation "len" => K.length_ok D

private theorem model_wf : (J).Wf len Expanded.signature :=
  Expanded.wf K D b Expanded.name Expanded.raw _ (Expanded.raw_mem K D _ b)

/-- Interpret the exact type of the frontend's function extensionality axiom. -/
def interpretedType : (𝟭_ Kan.{v}) ⟶ (D 1).model.Ty :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  (J).interpTy (slen := len) (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

theorem interpretedType_mem :
    interpretedType K D b ∈ (J).ofType (K.seq D).nilCObj 1 funextType
      (by change 1 < 4; decide) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  exact (J).interpTy_mem (slen := len)
    (funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : funextType)

/-- A derivation from univalence gives a closed term over the original type. -/
def interpret : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  letI : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  ⟨(J).interpTm (slen := len) ht, (J).interpTm_tp (slen := len) ht⟩

theorem interpret_mem :
    (interpret K D b ht).val ∈ (J).ofTerm (K.seq D).nilCObj 1 t (ht.lt_slen len) := by
  have : Fact ((J).Wf len Expanded.signature) := ⟨model_wf K D b⟩
  exact (J).interpTm_mem (slen := len) ht

theorem interpret_tp :
    (interpret K D b ht).val ≫ (D 1).model.tp = interpretedType K D b :=
  (interpret K D b ht).property

end Funext

end SimplicialHoTT
