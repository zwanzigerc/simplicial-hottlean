/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Direct.Soundness
import SimplicialHoTT.Interpretation.SimplicialAgreement

/-!
# The direct presentation: agreement with HoTTLean's frontend

The signature `Expanded.signature` has a single constant, named `SimplicialHoTT.univalence`. Its
type states univalence of the bottom universe for HoTTLean's own comparison
`Identity.toEquiv₀₀`: the type contains the elaborated value of that definition (`Expanded.raw`),
not a constant. The interpretation `Direct.frontend K` sends the constant to the semantic
univalence term. HoTTLean's total interpreter sends the elaborated comparison to the comparison of
the model defined by identity elimination, the interpretation is sound for the signature, and the
constant evaluates to the semantic univalence term.

## Main definitions

* `Direct.frontend`: the interpretation of `Expanded.signature` on the direct sequence.

## Main results

* `Direct.toEquiv_agreement`: the interpreted `Identity.toEquiv₀₀` is the closed comparison
  `Univalence.closedComparison`.
* `Direct.frontend_sound`: soundness of `Direct.frontend K` for `Expanded.signature`.
* `Direct.univalence_value`: the univalence constant evaluates to `Cutoffs.uaTerm`.
-/

noncomputable section

section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

/-- The interpretation of `Expanded.signature` on the direct sequence: the constant
`SimplicialHoTT.univalence` denotes the semantic univalence term `Cutoffs.uaTerm`, and no other
name is interpreted. -/
abbrev frontend := Expanded.interpretation K (classifiers K) (bridgeAt (K.inaccessible 0))
  Expanded.name

/-- HoTTLean's total interpreter under `Direct.frontend K`, applied to the elaborated value of
`Identity.toEquiv₀₀` at its elaborated type, returns the comparison of the model defined by
identity elimination, abstracted over both codes (`Univalence.closedComparison`). -/
theorem toEquiv_agreement :
    Expanded.interpret (frontend K) (K.length_ok (classifiers K)) =
      Univalence.closedComparison K (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.agreement K (classifiers K) _ _

/-- Soundness of `Direct.frontend K` for the signature whose only constant asserts univalence for
the elaborated `Identity.toEquiv₀₀`. -/
theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  Expanded.frontend_sound K (classifiers K) (bridgeAt (K.inaccessible 0))

/-- HoTTLean's total interpreter evaluates the univalence constant under `Direct.frontend K` to
the semantic univalence term `Cutoffs.uaTerm`. -/
theorem univalence_value :
    Expanded.witnessValue K (classifiers K) (bridgeAt (K.inaccessible 0)) =
      K.uaTerm (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.witness_eq K (classifiers K) (bridgeAt (K.inaccessible 0))

end Direct

end SimplicialHoTT
end
