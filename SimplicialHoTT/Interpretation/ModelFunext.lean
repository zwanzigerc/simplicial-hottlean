/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.Funext.DerivedFunext
import SimplicialHoTT.Interpretation.InterpretFunext

/-!
# Dependent function extensionality from the interpreted univalence witness

The term `Funext.Derivation.value` of `DerivedFunext` has the elaborated type `funextType` of
HoTTLean's axiom `HoTT0.funext₀₀`, which states that `happly` is an equivalence for dependent
functions between types of level 0. The syntax proof uses only the single univalence
declaration: it lives in the signature `Funext.Input.signature` whose only axiom is univalence.
This module identifies that declaration, its statement and its signature with the ones already
interpreted by the model in `FrontendUnivalence` (`input_witness`, `input_type`,
`input_signature`), so that `value` is derived in `Expanded.signature` (`derived_wf`).

Function extensionality is therefore not a hypothesis of the model. Let `T` be a tower of Kan
levels of length `univMax`, with a bridge `b` for the operations of its level 0, the univalence
criterion for its display. The bridge interprets the univalence constant by the closed univalence
term `KanUniverseTower.uaTerm`, and `KanUniverseTower.funext` is the resulting interpretation of
`value`, given by `KanUniverseTower.Funext.interpret` of `InterpretFunext`. It is a closed term of
the interpreted function extensionality type (`KanUniverseTower.funext_tp`), and its value is the
one of HoTTLean's interpreter on `value` (`KanUniverseTower.funext_mem`).

For a sequence of cutoffs `K` with classifiers `D` and a bridge `b` at level 0, `Funext.derived` is
this term for the tower `(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `KanUniverseTower.funext`, `KanUniverseTower.Funext.derived`: the interpretation of
  `Funext.Derivation.value` on a tower of Kan levels with a bridge for the operations of its
  level 0.
* `Funext.derived`: the same for `Cutoffs`.

## Main results

* `Funext.input_type`, `Funext.input_witness`, `Funext.input_signature`: the univalence
  statement, constant and signature of the derivation are those of `FrontendUnivalence`.
* `Funext.derived_wf`: `Funext.Derivation.value` has type `funextType` in `Expanded.signature`.
* `KanUniverseTower.funext_mem`: the value of `KanUniverseTower.funext` is HoTTLean's
  interpretation of `Funext.Derivation.value`.
* `KanUniverseTower.funext_tp`, `KanUniverseTower.Funext.derived_tp`: `KanUniverseTower.funext` is
  a term of the interpreted function extensionality type.
* `Funext.derived_tp`: the same for `Cutoffs`.
-/
noncomputable section
open CategoryTheory SynthLean

namespace SimplicialHoTT.Funext
-- `Expr.up` is irreducible in HoTTLean; the three `rfl` proofs below need to unfold it.
attribute [local semireducible] Expr.up

/-- The univalence statement of the derivation is univalence for the elaborated value of
`Identity.toEquiv₀₀`, by definition. -/
theorem input_type : Input.statement = Expanded.univalenceType Expanded.raw := by rfl
/-- The univalence constant of the derivation is `Expanded.witness`, by definition. -/
theorem input_witness : Input.witness = Expanded.witness := by rfl
/-- The signature of the derivation is `Expanded.signature`, by definition. -/
theorem input_signature : Input.signature = Expanded.signature := by rfl

/-- The witness has the exact type extracted from the example: `Derivation.value` has the
elaborated type `funextType` of HoTTLean's `HoTT0.funext₀₀` in `Expanded.signature`, whose only
axiom is univalence for `Identity.toEquiv₀₀`. -/
theorem derived_wf : Expanded.signature ∣ [] ⊢[1] Derivation.value : funextType :=
  input_signature ▸ Derivation.value_wf

end SimplicialHoTT.Funext

namespace SimplicialHoTT.KanUniverseTower.Funext
open SimplicialHoTT.Funext (derived_wf)
universe v

variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

/-- The interpretation of `Funext.Derivation.value` on the tower `T`: the closed term of level 1 of
the interpreted function extensionality type `interpretedType` given by `Funext.derived_wf`
(`KanUniverseTower.Funext.interpret`). It is `KanUniverseTower.funext`. -/
def derived : (T.level 1).Tm (interpretedType T b) :=
  interpret T b derived_wf

/-- The value of `derived` lies over the interpreted function extensionality type. -/
theorem derived_tp : (derived T b).val ≫ (T.level 1).model.tp = interpretedType T b :=
  interpret_tp T b derived_wf

end SimplicialHoTT.KanUniverseTower.Funext

namespace SimplicialHoTT.KanUniverseTower
universe v

/-- Function extensionality on every tower `T` of Kan levels of length `univMax` whose level 0
satisfies the univalence criterion `b`: the interpretation of `Funext.Derivation.value`, a term of
the elaborated type `Funext.funextType` of HoTTLean's `HoTT0.funext₀₀`. This type states that
`happly : f = g → Π a, f a = g a` is an equivalence for dependent functions `f g : Π (a : A), B a`
between types of level 0.

Function extensionality is not assumed. The syntax derives `Funext.Derivation.value` from the
univalence constant alone (`Funext.derived_wf`), and function extensionality holds in the model
because `b` interprets univalence: the constant is interpreted by the closed univalence term
`T.uaTerm b` (`KanUniverseTower.interpretation`).

The interpretation is a closed term of level 1 of the interpreted type `Funext.interpretedType T b`
(`funext_tp`), and its value is the one that HoTTLean's interpreter gives to
`Funext.Derivation.value` (`funext_mem`). -/
protected def funext (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.level 1).Tm (Funext.interpretedType T b) :=
  Funext.derived T b

/-- The value of `T.funext b` is HoTTLean's interpretation of `Funext.Derivation.value`, the term
that the syntax derives from the univalence constant alone, in the empty context. The constant is
interpreted by the closed univalence term `T.uaTerm b`, and no other constant is interpreted
(`KanUniverseTower.interpretation`). -/
theorem funext_mem (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.funext b).val ∈ (T.interpretation b Expanded.name).ofTerm T.toUHomSeq.nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen T.length_ok) :=
  Funext.interpret_mem T b Funext.derived_wf

/-- The value of `T.funext b` lies over the interpreted function extensionality type: HoTTLean's
interpretation of `Funext.funextType` in the empty context (`Funext.interpretedType_mem`). -/
theorem funext_tp (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.funext b).val ≫ (T.level 1).model.tp = Funext.interpretedType T b :=
  Funext.derived_tp T b

end SimplicialHoTT.KanUniverseTower

namespace SimplicialHoTT.Funext
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The interpretation of `Derivation.value`, uniform in the chosen presentation of the universes:
for any cutoffs `K`, classifiers `D` and bridge `b`, the closed term of level 1 of the interpreted
function extensionality type `interpretedType` given by `derived_wf` (`Funext.interpret`). -/
def derived : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  KanUniverseTower.Funext.derived ((K.kanUniverseTower D).truncate univMax) b

/-- The value of `derived` lies over the interpreted function extensionality type. -/
theorem derived_tp : (derived K D b).val ≫ (D 1).model.tp = interpretedType K D b :=
  KanUniverseTower.Funext.derived_tp ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.Funext
