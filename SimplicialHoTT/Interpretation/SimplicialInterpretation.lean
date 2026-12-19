/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.CodeBinders
import SimplicialHoTT.Interpretation.ClosedUnivalence

/-!
# HoTTLean interpretation on Kan contexts

Let `K` be a strictly increasing sequence of inaccessible cardinals and `D i` a classifier of
`K.κ i`-small Kan fibrations for each `i`. HoTTLean's syntax has the universe levels 0 through
`univMax = 3`. Its interpreter therefore runs on `Cutoffs.seq`, the restriction of the simplicial
tower `K.tower D` to these levels: a sequence of Russell universe embeddings in HoTTLean's sense
(`UHomSeq`), with the successor embeddings chosen in the tower and with the Π-, Σ- and identity
types of the tower (`Cutoffs.formers`). On this sequence the interpretation without constants is
sound for the signature without constants (`Cutoffs.core_sound`).

The univalence statement lives on the two lowest levels: `Cutoffs.lowerPair` is the pair of
levels `0 < 1` and `Cutoffs.embedding` the embedding of level 0 into level 1, so that the
universe `U₀` of level-0 types is a type of level 1. For a bridge `b` for the operations of
level 0, `Cutoffs.uaTerm` is the closed univalence term: the univalence section
`Levels.univalenceTerm`, a term of the mixed-level type of bi-inverse data for the J-defined
comparison, abstracted over two codes `A B : U₀` (`Levels.closedUnivalence`). It is a closed term
of level 1 of type `Π (A B : U₀), uaBody` (`Cutoffs.uaTerm_tp`).

## Main definitions

* `Cutoffs.seq`: the levels 0 through 3 of the tower, as HoTTLean's sequence of universe
  embeddings, with instances for its Π-, Σ- and identity types.
* `Cutoffs.lowerPair`, `Cutoffs.embedding`: the levels `0 < 1` and the embedding of level 0 into
  level 1.
* `Cutoffs.uaBody`: the type of bi-inverse data for the comparison over two codes of level 0.
* `Cutoffs.uaTerm`: the closed univalence term.

## Main results

* `Cutoffs.length_ok`: the sequence has at least `univMax` embeddings, as HoTTLean's soundness
  theorem requires.
* `Cutoffs.core_sound`: soundness of the interpretation without constants.
* `Cutoffs.uaTerm_tp`: the type of the closed univalence term.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- HoTTLean's sequence of universe embeddings on Kan complexes: the levels 0 through
`univMax = 3` of the tower `K.tower D`, with its successor embeddings. -/
abbrev seq : UHomSeq Kan.{v} := (K.tower D).truncate univMax

instance piSeq : (K.seq D).PiSeq := (K.formers D).piSeq univMax
instance sigSeq : (K.seq D).SigSeq := (K.formers D).sigSeq univMax
instance idSeq : (K.seq D).IdSeq := (K.formers D).idSeq univMax

theorem length_ok : univMax ≤ (K.seq D).length := le_rfl

/-- HoTTLean's interpretation without constants on `Cutoffs.seq` is sound for the signature
without constants. -/
theorem core_sound (χ : Type*) :
    Sound (Interpretation.empty χ (K.seq D)) (noAxioms χ) :=
  empty_sound χ _ (K.length_ok D)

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
  (K.lowerPair D).readPair (K.embedding D) ≫
    (K.lowerPair D).univalenceBody (K.embedding D) b

/-- The closed univalence term `λ A B, univalenceTerm (A, B)` (`Levels.closedUnivalence`): the
univalence section `Levels.univalenceTerm` of the J-defined comparison abstracted over both codes,
a closed term of level 1 of type `Π (A B : U₀), uaBody` (`uaTerm_tp`). -/
def uaTerm : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  (K.lowerPair D).closedUnivalence (K.embedding D) b

theorem uaTerm_tp :
    K.uaTerm D b ≫ (D 1).model.tp =
      FamilySyntax.witnessCode (K.seq D) (K.length_ok D) (K.uaBody D b) :=
  (K.lowerPair D).closedUnivalence_tp (K.embedding D) b

end Cutoffs
end SimplicialHoTT
