/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.IntervalCases

/-!
# Four inaccessible cutoffs in one universe

HoTTLean's syntax has the universe levels 0 through `univMax = 3`, so its interpretation needs
four inaccessible cardinals `κ₀ < κ₁ < κ₂ < κ₃` in one Lean universe. Lean provides them:
`Cardinal.univ.{i, 4} : Cardinal.{4}`, for `i < 4`, is the cardinality of `Ordinal.{i}`, and it is
inaccessible (`Cardinal.IsInaccessible.univ`). The sequence `univCutoff` consists of these four
cardinals, with the last one repeated above 3.

An infinite strictly increasing sequence of inaccessible cardinals in one universe (`Cutoffs`)
remains a hypothesis wherever it is used. A tower with the levels `0, …, 3` needs only cutoffs that
are strictly increasing on `0, …, 3`, and `univCutoff` gives such a tower without hypotheses.

## Main definitions

* `univCutoff`: the cutoffs `Cardinal.univ.{i, 4}` for `i < 4`, constant from 3 on.

## Main results

* `univCutoff_inaccessible`: every cutoff is inaccessible.
* `univCutoff_strictMonoOn`: the cutoffs are strictly increasing on `0, …, 3`.
-/

noncomputable section

namespace SimplicialHoTT

/-- The cutoffs `Cardinal.univ.{i, 4}` for `i < 4`, in the one universe `Cardinal.{4}`; the value
at every `i ≥ 3` is `Cardinal.univ.{3, 4}`. -/
def univCutoff : ℕ → Cardinal.{4}
  | 0 => Cardinal.univ.{0, 4}
  | 1 => Cardinal.univ.{1, 4}
  | 2 => Cardinal.univ.{2, 4}
  | _ => Cardinal.univ.{3, 4}

/-- Every cutoff `univCutoff i` is inaccessible. -/
theorem univCutoff_inaccessible : ∀ i, (univCutoff i).IsInaccessible
  | 0 => Cardinal.IsInaccessible.univ
  | 1 => Cardinal.IsInaccessible.univ
  | 2 => Cardinal.IsInaccessible.univ
  | _ + 3 => Cardinal.IsInaccessible.univ

/-- The cutoffs are strictly increasing on `0, …, 3`: `Cardinal.univ.{i, 4}` is smaller than
`Cardinal.univ.{i + 1, 4}` for `i < 3`. -/
theorem univCutoff_strictMonoOn : StrictMonoOn univCutoff (Set.Iic 3) :=
  strictMonoOn_Iic_of_lt_succ fun m hm => by
    rw [Order.succ_eq_add_one]
    interval_cases m
    · simpa [univCutoff, Cardinal.lift_univ] using
        Cardinal.lift_lt_univ'.{1, 4} Cardinal.univ.{0, 1}
    · simpa [univCutoff, Cardinal.lift_univ] using
        Cardinal.lift_lt_univ'.{2, 4} Cardinal.univ.{1, 2}
    · simpa [univCutoff, Cardinal.lift_univ] using
        Cardinal.lift_lt_univ'.{3, 4} Cardinal.univ.{2, 3}

end SimplicialHoTT
