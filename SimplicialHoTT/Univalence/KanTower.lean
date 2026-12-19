/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.KanLevel
import SimplicialHoTT.NaturalModel.TowerFormers
import HoTTLean.Syntax.Typing

/-!
# Towers of Kan levels

A tower of universes in Kan complexes is a sequence of `KanLevel`s with Π- and Σ-types between
its levels and a successor embedding of each level into the next.

## Main definitions

* `KanUniverseTower n`: the levels `0, …, n`, the Π and Σ squares from levels `i` and `j` into
  every level `k ≤ n` above both, and a successor below `n`. It builds HoTTLean's finite `UHomSeq`
  (`toUHomSeq`) with its Π, Σ and identity instances (Π and Σ into `max i j`) directly; a finite
  tower cannot give a `Tower Kan`, which is indexed by all of ℕ.
* `KanUniverseTower.ops`, `KanUniverseTower.pair`: the operations of a level, and two levels
  `i ≤ j` as a `KanLevelPair`; `lowerPair` and `embedding` for the levels 0 and 1 of a tower of
  length `univMax`.
* `KanUniverseTower.Infinite`: the same data at every level. It gives a `Tower Kan` with
  `Tower.Formers` (`toTower`, `towerFormers`), and its truncations are finite towers
  (`truncate`).

## Implementation notes

The levels are indexed by all of ℕ, as in `Tower` and `Tower.truncate`: a finite tower ignores its
levels above `n`, and no bound proof occurs in the type of a level. The operations of a level take
a `Fin (n + 1)`, so that `T.ops 0` and `T.ops 1` need no proof; a tactic default argument for the
bound would fail under unification.

The squares are indexed by every target level above both inputs, not by `max i j`: `max j i`
reduces to `j` only at numerals. Π and Σ into `max i j` are the instances `piSeq` and `sigSeq`.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- The levels `0, …, n` of a tower of universes in Kan complexes: Π and Σ from the levels `i` and
`j` into every level `k ≤ n` above both, and the successor squares of each level below `n`. The
levels above `n` are not used. -/
structure KanUniverseTower (n : ℕ) where
  /-- The level `i`; only `i ≤ n` is used. -/
  level : ℕ → KanLevel.{v}
  /-- Π and Σ from the levels `i` and `j` into any level `k ≤ n` above both. -/
  formers (i j k : ℕ) : k < n + 1 → i ≤ k → j ≤ k →
    KanFormers (level i) (level j) (level k)
  /-- The level `i + 1` is a successor of the level `i`, for `i < n`. -/
  successor (i : ℕ) : i < n → KanSuccessor (level i) (level (i + 1))

namespace KanUniverseTower
variable {n : ℕ} (T : KanUniverseTower.{v} n)

/-- HoTTLean's sequence of Russell universe embeddings of the levels `0, …, n`. -/
abbrev toUHomSeq : UHomSeq Kan.{v} where
  length := n
  objs i _ := (T.level i).model
  homSucc' i h := (T.successor i h).toUHom

/-- The sequence has length `n`. -/
@[simp] theorem toUHomSeq_length : T.toUHomSeq.length = n := rfl

/-- Π-types at `max i j`, from the formers into that level. -/
instance piSeq : T.toUHomSeq.PiSeq where
  polyPi i j hi hj :=
    (T.formers i j (max i j) (max_lt hi hj) (le_max_left i j) (le_max_right i j)).pi

/-- Σ-types at `max i j`, from the formers into that level. -/
instance sigSeq : T.toUHomSeq.SigSeq where
  polySig i j hi hj :=
    (T.formers i j (max i j) (max_lt hi hj) (le_max_left i j) (le_max_right i j)).sigma

/-- Identity types at each level, with J into every level. -/
instance idSeq : T.toUHomSeq.IdSeq where
  idIntro i _ := (T.level i).idIntro
  idElim i j _ _ := (T.level i).idElim (T.level j)

/-- Π and Σ of the level `i ≤ n` into itself. -/
theorem formers_self (i : ℕ) (hi : i < n + 1) :
    KanFormers (T.level i) (T.level i) (T.level i) :=
  T.formers i i i hi le_rfl le_rfl

/-- The operations of the level `i ≤ n`, with its Π and Σ into itself. -/
abbrev ops (i : Fin (n + 1)) : Operations.{v} :=
  (T.level i).ops (T.formers_self i i.isLt)

/-- The levels `i ≤ j ≤ n` as a pair. -/
def pair {i j : ℕ} (ij : i ≤ j) (hj : j < n + 1) : KanLevelPair.{v} where
  low := T.level i
  high := T.level j
  low_formers := T.formers_self i (ij.trans_lt hj)
  high_formers := T.formers_self j hj
  down_formers := T.formers j i j hj le_rfl ij
  up_formers := T.formers i j j hj ij le_rfl

end KanUniverseTower

namespace KanUniverseTower
variable (T : KanUniverseTower.{v} univMax)

/-- The levels `0 ≤ 1` of a tower of length `univMax`, as a pair. -/
abbrev lowerPair : KanLevelPair.{v} :=
  T.pair zero_le_one (by decide)

/-- The Russell embedding of the level 0 into the level 1 of a tower of length `univMax`. -/
abbrev embedding : UHom (T.level 0).model (T.level 1).model :=
  (T.successor 0 (by decide)).toUHom

end KanUniverseTower

/-- A tower of universes in Kan complexes at every natural number: Π and Σ from the levels `i`
and `j` into every level above both, and the successor squares of every level. -/
structure KanUniverseTower.Infinite where
  /-- The level `i`. -/
  level : ℕ → KanLevel.{v}
  /-- Π and Σ from the levels `i` and `j` into any level `k` above both. -/
  formers (i j k : ℕ) : i ≤ k → j ≤ k → KanFormers (level i) (level j) (level k)
  /-- The level `i + 1` is a successor of the level `i`. -/
  successor (i : ℕ) : KanSuccessor (level i) (level (i + 1))

namespace KanUniverseTower.Infinite
variable (T : KanUniverseTower.Infinite.{v})

/-- The universes of the levels, each embedded into the next as a Russell universe. -/
def toTower : Tower Kan.{v} where
  obj i := (T.level i).model
  step i := (T.successor i).toUHom

/-- The type formers of `toTower`: Π and Σ at `max i j`, identity types at each level and J into
every level. -/
def towerFormers : T.toTower.Formers where
  pi i j := (T.formers i j (max i j) (le_max_left i j) (le_max_right i j)).pi
  sigma i j := (T.formers i j (max i j) (le_max_left i j) (le_max_right i j)).sigma
  idIntro i := (T.level i).idIntro
  idElim i j := (T.level i).idElim (T.level j)

/-- The levels `0, …, n`. -/
def truncate (n : ℕ) : KanUniverseTower.{v} n where
  level := T.level
  formers i j k _ hik hjk := T.formers i j k hik hjk
  successor i _ := T.successor i

/-- Π and Σ of the level `i` into itself. -/
theorem formers_self (i : ℕ) : KanFormers (T.level i) (T.level i) (T.level i) :=
  T.formers i i i le_rfl le_rfl

/-- The operations of the level `i`, with its Π and Σ into itself. -/
abbrev ops (i : ℕ) : Operations.{v} :=
  (T.level i).ops (T.formers_self i)

/-- The levels `i ≤ j` as a pair. -/
def pair {i j : ℕ} (ij : i ≤ j) : KanLevelPair.{v} where
  low := T.level i
  high := T.level j
  low_formers := T.formers_self i
  high_formers := T.formers_self j
  down_formers := T.formers j i j le_rfl ij
  up_formers := T.formers i j j ij le_rfl

end KanUniverseTower.Infinite

end SimplicialHoTT
