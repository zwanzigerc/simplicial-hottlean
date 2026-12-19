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
`input_signature`), so that `value` is derived in `Expanded.signature` (`derived_wf`). Its
interpretation `Funext.derived`, given by `Funext.interpret` of `InterpretFunext`, is defined
uniformly for all cutoffs `K`, classifiers `D` and bridges `b` at level 0, and is a closed term of
the interpreted function extensionality type (`derived_tp`).

## Main definitions

* `Funext.derived`: the interpretation of `Funext.Derivation.value`.

## Main results

* `Funext.input_type`, `Funext.input_witness`, `Funext.input_signature`: the univalence
  statement, constant and signature of the derivation are those of `FrontendUnivalence`.
* `Funext.derived_wf`: `Funext.Derivation.value` has type `funextType` in `Expanded.signature`.
* `Funext.derived_tp`: `Funext.derived` is a term of the interpreted function extensionality
  type.
-/
noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
-- `Expr.up` is irreducible in HoTTLean; the three `rfl` proofs below need to unfold it.
attribute [local semireducible] Expr.up
namespace SimplicialHoTT
universe v

namespace Funext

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

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The interpretation of `Derivation.value`, uniform in the chosen presentation of the universes:
for any cutoffs `K`, classifiers `D` and bridge `b`, the closed term of level 1 of the interpreted
function extensionality type `interpretedType` given by `derived_wf` (`Funext.interpret`). -/
def derived : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  interpret K D b derived_wf

/-- The value of `derived` lies over the interpreted function extensionality type. -/
theorem derived_tp : (derived K D b).val ≫ (D 1).model.tp = interpretedType K D b :=
  interpret_tp K D b derived_wf

end Funext

end SimplicialHoTT
