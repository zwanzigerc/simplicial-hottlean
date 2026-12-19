/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# Π, Σ and identity types at a cardinal cutoff

Tests for HoTTLean's polynomial Π and Σ and for the Hurewicz identity types on the classifiers at
cardinal cutoffs (`SimplicialHoTT.Univalence.CardinalFormers`,
`SimplicialHoTT.Univalence.CardinalIdentity`).

Common instances. The cutoff is `κ = Cardinal.univ.{0, 1}`, inaccessible by
`Cardinal.IsInaccessible.univ`, and every classifier is the direct classifier at `κ`, the
labelled universe of `κ`-small Kan fibrations.

Hypotheses left as variables: none.
* `Classifier.pi_square`, `Classifier.sigma_square`: `D`, `F` and `G` are the direct classifier;
  `ν = κ` is inaccessible, and `κ ≤ ν` and `μ ≤ ν` hold by reflexivity.
* `Classifier.small_endpoints`: `D` is the direct classifier, at the inaccessible `κ`.
-/

open SimplicialHoTT

noncomputable section

namespace SimplicialHoTTTest

/-- The direct classifier at the inaccessible cutoff `Cardinal.univ.{0, 1}`. -/
abbrev directAtUniv : Classifier Cardinal.univ.{0, 1} :=
  Direct.classifier Cardinal.univ.{0, 1} Cardinal.IsInaccessible.univ

/-- The generic map for Π over the direct classifier is classified by its universe. -/
example : ClassifiedBy (directAtUniv.universeOf.Ptp.map directAtUniv.universeOf.tp)
    directAtUniv.universeOf :=
  Classifier.pi_square directAtUniv directAtUniv directAtUniv Cardinal.IsInaccessible.univ le_rfl
    le_rfl

/-- The generic map for Σ over the direct classifier is classified by its universe. -/
example : ClassifiedBy (directAtUniv.universeOf.compP directAtUniv.universeOf)
    directAtUniv.universeOf :=
  Classifier.sigma_square directAtUniv directAtUniv directAtUniv Cardinal.IsInaccessible.univ
    le_rfl le_rfl

/-- The endpoint map of the vertical paths of the universal family of the direct classifier is a
`κ`-small Kan fibration. -/
example : KanBelow Cardinal.univ.{0, 1} (Vertical.endpoints directAtUniv.p) :=
  Classifier.small_endpoints directAtUniv Cardinal.IsInaccessible.univ

end SimplicialHoTTTest

end
