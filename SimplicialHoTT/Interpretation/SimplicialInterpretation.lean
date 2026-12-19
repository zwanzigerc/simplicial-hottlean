/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.CodeBinders
import SimplicialHoTT.Interpretation.ClosedUnivalence

/-!
# HoTTLean interpretation on Kan contexts

HoTTLean's syntax has the universe levels 0 through `univMax = 3`. Its interpreter therefore runs
on the levels 0 through 3 of a tower `T : KanUniverseTower univMax` of universe levels in Kan
complexes: the sequence `T.toUHomSeq` of Russell universe embeddings in HoTTLean's sense
(`UHomSeq`), with the successor embeddings of the tower and its Π-, Σ- and identity types. On this
sequence the interpretation without constants is sound for the signature without constants
(`KanUniverseTower.core_sound`).

The univalence statement lives on the two lowest levels: `T.lowerPair` is the pair of levels
`0 ≤ 1` and `T.embedding` the embedding of level 0 into level 1, so that the universe `U₀` of
level-0 types is a type of level 1. For a bridge `b` for the operations of level 0,
`KanUniverseTower.uaTerm` is the closed univalence term: the univalence section
`KanLevelPair.univalenceTerm`, a term of the mixed-level type of bi-inverse data for the
J-defined comparison, abstracted over two codes `A B : U₀` (`KanLevelPair.closedUnivalence`). It
is a closed term of level 1 of type `Π (A B : U₀), uaBody` (`KanUniverseTower.uaTerm_tp`).

Let `K` be a strictly increasing sequence of inaccessible cardinals and `D i` a classifier of
`K.κ i`-small Kan fibrations for each `i`. For the simplicial tower `K.tower D`, the sequence is
`Cutoffs.seq`, the restriction of the tower to the levels 0 through 3, with the successor
embeddings chosen in the tower and with the Π-, Σ- and identity types of the tower
(`Cutoffs.formers`). It is the sequence of the tower of Kan levels
`(K.kanUniverseTower D).truncate univMax`, and `Cutoffs.core_sound`, `Cutoffs.uaBody`,
`Cutoffs.uaTerm` and `Cutoffs.uaTerm_tp` are the results above for this tower.

## Main definitions

* `KanUniverseTower.uaBody`: the type of bi-inverse data for the comparison over two codes of
  level 0.
* `KanUniverseTower.uaTerm`: the closed univalence term.
* `Cutoffs.seq`: the levels 0 through 3 of the simplicial tower, as HoTTLean's sequence of
  universe embeddings, with instances for its Π-, Σ- and identity types.
* `Cutoffs.lowerPair`, `Cutoffs.embedding`: the levels `0 < 1` and the embedding of level 0 into
  level 1.
* `Cutoffs.uaBody`, `Cutoffs.uaTerm`: the same as `KanUniverseTower.uaBody` and
  `KanUniverseTower.uaTerm`, for `Cutoffs`.

## Main results

* `KanUniverseTower.length_ok`: the sequence has at least `univMax` embeddings, as HoTTLean's
  soundness theorem requires.
* `KanUniverseTower.core_sound`: soundness of the interpretation without constants.
* `KanUniverseTower.uaTerm_tp`: the type of the closed univalence term.
* `Cutoffs.length_ok`, `Cutoffs.core_sound`, `Cutoffs.uaTerm_tp`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace KanUniverseTower
variable (T : KanUniverseTower.{v} univMax)

/-- The sequence of the tower has at least `univMax` embeddings, as HoTTLean's soundness theorem
requires. -/
theorem length_ok : univMax ≤ T.toUHomSeq.length := le_rfl

/-- HoTTLean's interpretation without constants on the sequence `T.toUHomSeq` is sound for the
signature without constants. -/
theorem core_sound (χ : Type*) : Sound (Interpretation.empty χ T.toUHomSeq) (noAxioms χ) :=
  empty_sound χ _ T.length_ok

variable (b : Bridge (T.ops 0))

/-- The level-1 type, over the context `(A B : U₀)` of two codes of level 0, of mixed-level
bi-inverse data for the J-defined comparison `Id(A, B) → (El A ≃ El B)` at `A` and `B`:
`KanLevelPair.univalenceBody` reindexed along `KanLevelPair.readPair`. -/
def uaBody : T.toUHomSeq.twoCodes T.length_ok ⟶ (T.level 1).model.Ty :=
  T.lowerPair.readPair T.embedding ≫ T.lowerPair.univalenceBody T.embedding b

/-- The closed univalence term `λ A B, univalenceTerm (A, B)` (`KanLevelPair.closedUnivalence`):
the univalence section `KanLevelPair.univalenceTerm` of the J-defined comparison abstracted over
both codes, a closed term of level 1 of type `Π (A B : U₀), uaBody` (`uaTerm_tp`). -/
def uaTerm : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  T.lowerPair.closedUnivalence T.embedding b

/-- The closed univalence term has the closed type `Π (A B : U₀), uaBody`. -/
theorem uaTerm_tp :
    T.uaTerm b ≫ (T.level 1).model.tp =
      FamilySyntax.witnessCode T.toUHomSeq T.length_ok (T.uaBody b) :=
  T.lowerPair.closedUnivalence_tp T.embedding b

end KanUniverseTower

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- HoTTLean's sequence of universe embeddings on Kan complexes: the levels 0 through
`univMax = 3` of the tower `K.tower D`, with its successor embeddings. -/
abbrev seq : UHomSeq Kan.{v} := (K.tower D).truncate univMax

instance piSeq : (K.seq D).PiSeq := (K.formers D).piSeq univMax
instance sigSeq : (K.seq D).SigSeq := (K.formers D).sigSeq univMax
instance idSeq : (K.seq D).IdSeq := (K.formers D).idSeq univMax

theorem length_ok : univMax ≤ (K.seq D).length :=
  ((K.kanUniverseTower D).truncate univMax).length_ok

/-- HoTTLean's interpretation without constants on `Cutoffs.seq` is sound for the signature
without constants. -/
theorem core_sound (χ : Type*) :
    Sound (Interpretation.empty χ (K.seq D)) (noAxioms χ) :=
  ((K.kanUniverseTower D).truncate univMax).core_sound χ

/-- The two lowest levels `0 < 1` of the tower: the classifiers `D 0` and `D 1` at the cutoffs
`K.κ 0 ≤ K.κ 1`. -/
abbrev lowerPair := K.levels D (show 0 < 1 from Nat.zero_lt_one)
/-- The Russell universe embedding of level 0 into level 1 of the tower. -/
abbrev embedding := (K.tower D).step 0

variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The level-1 type, over the context `(A B : U₀)` of two codes of level 0, of mixed-level
bi-inverse data for the J-defined comparison `Id(A, B) → (El A ≃ El B)` at `A` and `B`:
`Levels.univalenceBody` reindexed along `Levels.readPair`. -/
def uaBody : (K.seq D).twoCodes (K.length_ok D) ⟶ (D 1).model.Ty :=
  ((K.kanUniverseTower D).truncate univMax).uaBody b

/-- The closed univalence term `λ A B, univalenceTerm (A, B)` (`Levels.closedUnivalence`): the
univalence section `Levels.univalenceTerm` of the J-defined comparison abstracted over both codes,
a closed term of level 1 of type `Π (A B : U₀), uaBody` (`uaTerm_tp`). -/
-- Definitionally `((K.kanUniverseTower D).truncate univMax).uaTerm b` (test `uaTerm` in
-- `SimplicialHoTTTest.Frontend`); stated directly, so that elaborating a use with the classifiers
-- left to unification does not unfold `closedUnivalence`.
def uaTerm : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  (K.lowerPair D).closedUnivalence (K.embedding D) b

theorem uaTerm_tp :
    K.uaTerm D b ≫ (D 1).model.tp =
      FamilySyntax.witnessCode (K.seq D) (K.length_ok D) (K.uaBody D b) :=
  ((K.kanUniverseTower D).truncate univMax).uaTerm_tp b

end Cutoffs
end SimplicialHoTT
