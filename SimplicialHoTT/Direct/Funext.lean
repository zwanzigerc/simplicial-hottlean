/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Direct.Agreement
import SimplicialHoTT.Interpretation.InterpretFunext
import SimplicialHoTT.Interpretation.ModelFunext

/-!
# The direct presentation: function extensionality

The only constant of the signature `Expanded.signature` is univalence. A term derived in it with
the elaborated type of HoTTLean's axiom `HoTT0.funext₀₀`, which states that
`happly : f = g → Π a, f a = g a` is an equivalence for all dependent functions
`f g : Π (a : A), B a` with `A` and `B` of level 0, is interpreted in the direct model as a global
element of the interpreted type. The term `Funext.Derivation.value` is such a term, built from
the univalence constant alone, and `Direct.funext₀₀` is its interpretation.

## Main definitions

* `Direct.funextOf`: the interpretation of a derived term of the function extensionality type.
* `Direct.funext₀₀`: the interpretation of `Funext.Derivation.value`.

## Main results

* `Direct.funextOf_mem`, `Direct.funext₀₀_mem`: these values are HoTTLean's interpretations of
  the given terms under `Direct.frontend K`.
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

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

/-- The interpretation in the direct model of a term `t` derived in `Expanded.signature` with the
elaborated type of HoTTLean's `HoTT0.funext₀₀`: a global element, at level 1, of the interpreted
function extensionality type. -/
def funextOf :=
  Funext.interpret K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

/-- The value of `Direct.funextOf K ht` is HoTTLean's interpretation of `t` in the empty context
under `Direct.frontend K`. -/
theorem funextOf_mem :
    (funextOf K ht).val ∈ (frontend K).ofTerm (K.seq (classifiers K)).nilCObj 1 t
      (ht.lt_slen (K.length_ok (classifiers K))) :=
  Funext.interpret_mem K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

end Direct

end SimplicialHoTT
end

section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Direct
variable (K : Cutoffs.{v})

/-- A global element of the interpreted exact function extensionality type: the interpretation of
`Funext.Derivation.value`, a term derived from the univalence constant alone whose type is exactly
the elaborated type of HoTTLean's axiom `HoTT0.funext₀₀`. -/
def funext₀₀ :=
  funextOf K Funext.derived_wf

/-- The value of `Direct.funext₀₀ K` is HoTTLean's interpretation of `Funext.Derivation.value` in
the empty context under `Direct.frontend K`. -/
theorem funext₀₀_mem :
    (funext₀₀ K).val ∈ (frontend K).ofTerm (K.seq (classifiers K)).nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen (K.length_ok (classifiers K))) :=
  funextOf_mem K Funext.derived_wf

end Direct

end SimplicialHoTT
end
