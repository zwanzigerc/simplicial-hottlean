/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.TowerFormers
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.CardinalFormers
import SimplicialHoTT.Univalence.CardinalIdentity

/-!
# Simplicial universes indexed by the natural numbers

Given a strictly increasing sequence of inaccessible cardinals `κ i` in one Lean universe and, for
each `i`, a classifier of `κ i`-small Kan fibrations, the universes of the classifiers form a
tower on Kan contexts: each universe embeds into the next as a Russell universe
(`Classifier.successor`). The tower has Π- and Σ-types between any two levels and identity types
at each level, with elimination into motives at any level.

The existence of the sequence of cutoffs is a hypothesis of this construction.
The two-cutoff embedding and the operations are independent of this hypothesis.

## Main definitions

* `Cutoffs`: a strictly increasing sequence of inaccessible cardinals.
* `Cutoffs.tower`: the universes at the cutoffs with their successor embeddings.
* `Cutoffs.formers`: the Π-, Σ- and identity types of the tower.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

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

/-- The tower of the universes of the classifiers `D i`, each embedded into the next as a Russell
universe by `Classifier.successor`. -/
def tower : Tower Kan.{v} where
  obj i := (D i).model
  step i := (D i).successor (D (i + 1)) (K.inaccessible i) (K.inaccessible (i + 1))
    (K.increasing (Nat.lt_succ_self i))

/-- The type formers of the tower: Π- and Σ-types with their first argument at level `i` and their
second at level `j`, landing at level `max i j`; identity types at each level `i`; and identity
elimination from level `i` into motives at any level `j`. -/
def formers : (K.tower D).Formers where
  pi i j := (D i).pi (D j) (D (max i j)) (K.inaccessible _)
    (K.increasing.monotone (le_max_left i j)) (K.increasing.monotone (le_max_right i j))
  sigma i j := (D i).sigma (D j) (D (max i j)) (K.inaccessible _)
    (K.increasing.monotone (le_max_left i j)) (K.increasing.monotone (le_max_right i j))
  idIntro i := (D i).idIntro (K.inaccessible i)
  idElim i j := (D i).idElim (D j) (K.inaccessible i)

end Cutoffs

end SimplicialHoTT
