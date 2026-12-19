/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Direct.Hierarchy
import SimplicialHoTT.Interpretation.InterpretUnivalence

/-!
# The direct presentation: soundness of the interpretation of HoTTLean

The sequence `Direct.sequence K` consists of the levels 0 through `univMax` = 3 of the direct
tower, with the Π, Σ and identity types of `Direct.formers`; HoTTLean's syntax without constants
is sound for it. With `U₀` the universe of types of level 0 and `El` the decoding of its codes,
the signature `Univalence.theory` has two constants:
`comparison : Π (A B : U₀), A = B → El A ≃ El B`, and `univalence`, whose type states that each
`comparison A B` satisfies `isEquiv`. The type of equivalences and `isEquiv` are written out with
Π, Σ and identity types. The interpretation `Direct.interpretation K` sends `comparison` to the
comparison of the model defined by identity elimination and `univalence` to the semantic
univalence term, and it is sound for this signature.

## Main definitions

* `Direct.classifiers`: the direct classifier at each cutoff.
* `Direct.sequence`: the levels 0 through `univMax` of the direct tower.
* `Direct.interpretation`: the interpretation of the two constants of `Univalence.theory`.

## Main results

* `Direct.core_sound`: soundness of HoTTLean's syntax without constants.
* `Direct.sound`: soundness of `Direct.interpretation K` for `Univalence.theory`.
* `Direct.witness_eta`: the semantic univalence term also interprets the η-expansion of the
  constant `univalence`.
-/

noncomputable section

section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

/-- The direct classifier at the `i`-th cutoff of `K`. -/
abbrev classifiers (i : ℕ) := classifier _ (K.inaccessible i)
/-- HoTTLean's sequence of universe embeddings for the direct presentation: the levels 0 through
`univMax` of the direct tower (`Direct.sequence_eq`). -/
abbrev sequence := K.seq (classifiers K)

/-- The direct sequence is the truncation of the direct tower at `univMax`. -/
theorem sequence_eq : sequence K = (tower K).truncate univMax := rfl

/-- HoTTLean's syntax without constants is sound for the direct sequence. -/
theorem core_sound (χ : Type*) :
    Sound (Model.UnstructuredUniverse.Interpretation.empty χ (sequence K)) (noAxioms χ) :=
  K.core_sound (classifiers K) χ

/-- The interpretation of `Univalence.theory` on the direct sequence: `comparison` denotes the
closed comparison defined by identity elimination (`Univalence.closedComparison`), and
`univalence` the semantic univalence term (`Cutoffs.uaTerm`). -/
def interpretation : Model.UnstructuredUniverse.Interpretation Univalence.Symbol (sequence K) :=
  Univalence.interpretation K (classifiers K) (bridgeAt (K.inaccessible 0))

/-- The interpretation `Direct.interpretation K` is well formed for `Univalence.theory`. -/
theorem interpretation_wf :
    (interpretation K).Wf (K.length_ok (classifiers K)) Univalence.theory :=
  Univalence.wf K (classifiers K) (bridgeAt (K.inaccessible 0))

/-- Soundness of `Direct.interpretation K` for the signature `Univalence.theory`. -/
theorem sound : Sound (interpretation K) Univalence.theory :=
  Univalence.sound K (classifiers K) (bridgeAt (K.inaccessible 0))

/-- The semantic univalence term is also the interpretation of `Univalence.expansion`, the
η-expansion of the constant `univalence`. -/
theorem witness_eta :
    K.uaTerm (classifiers K) (bridgeAt (K.inaccessible 0)) ∈
      (interpretation K).ofTerm (sequence K).nilCObj 1 Univalence.expansion
        (by change 1 < 3 + 1; decide) :=
  Univalence.eta_mem K (classifiers K) (bridgeAt (K.inaccessible 0))

end Direct

end SimplicialHoTT
end
