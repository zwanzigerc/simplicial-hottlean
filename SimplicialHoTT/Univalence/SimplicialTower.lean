/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.CardinalFormers
import SimplicialHoTT.Univalence.CardinalIdentity
import SimplicialHoTT.Univalence.KanTower

/-!
# Simplicial universes indexed by the natural numbers

Given a strictly increasing sequence of inaccessible cardinals `κ i` in one Lean universe and, for
each `i`, a classifier of `κ i`-small Kan fibrations, the universes of the classifiers form a
tower on Kan contexts: each universe embeds into the next as a Russell universe
(`Classifier.successor`). The tower has Π- and Σ-types between any two levels and identity types
at each level, with elimination into motives at any level.

The existence of the sequence of cutoffs is a hypothesis of this construction.
The two-cutoff embedding and the operations are independent of this hypothesis.

The classifiers at the cutoffs form a tower of Kan levels (`Cutoffs.kanUniverseTower`), and the
tower and its formers are those of that tower of levels. Classifiers at inaccessible cutoffs
`κ i`, strictly increasing on `0, …, n`, form the levels `0, …, n` of a tower
(`KanUniverseTower.ofClassifiers`).

## Main definitions

* `KanUniverseTower.ofClassifiers`: classifiers at inaccessible cutoffs, strictly increasing on
  `0, …, n`, as a finite tower of Kan levels.
* `Cutoffs`: a strictly increasing sequence of inaccessible cardinals.
* `Cutoffs.kanUniverseTower`: the classifiers at the cutoffs as an infinite tower of Kan levels.
* `Cutoffs.tower`: the universes at the cutoffs with their successor embeddings.
* `Cutoffs.formers`: the Π-, Σ- and identity types of the tower.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

/-- Classifiers at inaccessible cutoffs `κ i`, strictly increasing on `0, …, n`, as the levels
`0, …, n` of a tower. The levels above `n` are not used; they need only be classifiers at
inaccessible cutoffs. -/
def KanUniverseTower.ofClassifiers {n : ℕ} (κ : ℕ → Cardinal.{v})
    (hκ : ∀ i, (κ i).IsInaccessible) (mono : StrictMonoOn κ (Set.Iic n))
    (D : ∀ i, Classifier (κ i)) : KanUniverseTower.{v} n where
  level i := (D i).toKanLevel (hκ i)
  formers i j k hk hik hjk := (D i).kanFormers (D j) (D k) (hκ k)
    (mono.monotoneOn (hik.trans (Nat.le_of_lt_succ hk)) (Nat.le_of_lt_succ hk) hik)
    (mono.monotoneOn (hjk.trans (Nat.le_of_lt_succ hk)) (Nat.le_of_lt_succ hk) hjk)
  successor i hi := (D i).kanSuccessor (D (i + 1)) (hκ i) (hκ (i + 1))
    (mono (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i))

/-- A strictly increasing sequence of inaccessible cardinals in one Lean universe: the cutoffs of
the levels of a tower of universes. -/
structure Cutoffs where
  /-- The cutoff of each level. -/
  κ : ℕ → Cardinal.{v}
  /-- Every cutoff is inaccessible. -/
  inaccessible : ∀ i, (κ i).IsInaccessible
  /-- The cutoffs are strictly increasing. -/
  increasing : StrictMono κ

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- The classifiers `D i` at the cutoffs as an infinite tower of Kan levels: Π and Σ from the
levels `i` and `j` into every level above both (`Classifier.kanFormers`), and the successor squares
of each level (`Classifier.kanSuccessor`). -/
def kanUniverseTower : KanUniverseTower.Infinite.{v} where
  level i := (D i).toKanLevel (K.inaccessible i)
  formers i j k hik hjk := (D i).kanFormers (D j) (D k) (K.inaccessible k)
    (K.increasing.monotone hik) (K.increasing.monotone hjk)
  successor i := (D i).kanSuccessor (D (i + 1)) (K.inaccessible i) (K.inaccessible (i + 1))
    (K.increasing (Nat.lt_succ_self i))

/-- The tower of the universes of the classifiers `D i`, each embedded into the next as a Russell
universe by `Classifier.successor`. -/
def tower : Tower Kan.{v} :=
  (K.kanUniverseTower D).toTower

/-- The type formers of the tower: Π- and Σ-types with their first argument at level `i` and their
second at level `j`, landing at level `max i j`; identity types at each level `i`; and identity
elimination from level `i` into motives at any level `j`. -/
def formers : (K.tower D).Formers :=
  (K.kanUniverseTower D).towerFormers

end Cutoffs

end SimplicialHoTT
