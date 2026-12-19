/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Universe.Universe
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Size of the labelled simplicial classifier

For an infinite cardinal `κ` and a label type of cardinality `κ`, there are at most `2 ^ κ` codes
on each standard simplex. A code on a standard simplex is determined by the graphs of its
restriction maps on their supports. Identity restrictions recover the supports, including the
empty ones. Off the support the map on labels is the identity. Since `Δ[n]` has countably many
simplices, each with countably many restrictions, the graphs of a code form a subset of a fixed
set of cardinality at most `κ`. Consequently, if `κ < μ` are inaccessible, every degree of the
universe at `κ` has cardinality below `μ`.

Kapulkin and Lumsdaine use the corresponding fact, that the universe at an inaccessible `β` is
`α`-small for every inaccessible `α > β`, in the proof of their Theorem 2.3.4.

## Main results

* `code_le`: for infinite `κ` and labels of cardinality `κ`, there are at most `2 ^ κ` codes on
  each standard simplex.
* `code_lt`: if `κ < μ` are inaccessible and the labels have cardinality `κ`, there are fewer
  than `μ` codes on each standard simplex.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory Opposite Cardinal

universe v
namespace SimplicialHoTT.Labelled

variable {κ μ : Cardinal.{v}} {L : Type v} {n : SimplexCategoryᵒᵖ}

/-- A simplex of `Δ[n]` and a restriction out of its degree. -/
private abbrev RestrictionIndex (n : SimplexCategoryᵒᵖ) :=
  Σ i j : SimplexCategory, (j ⟶ i) × (i ⟶ n.unop)

private theorem countable_indices (n : SimplexCategoryᵒᵖ) :
    Countable (RestrictionIndex n) := by
  let : Countable SimplexCategory :=
    ⟨SimplexCategory.len, fun _ _ h => SimplexCategory.ext h⟩
  unfold RestrictionIndex
  infer_instance

private def graphs (c : Code κ L n) : Set (RestrictionIndex n × L × L) :=
  {z | let ⟨⟨i, _, f, t⟩, x, y⟩ := z
       let a := SSet.stdSimplex.objEquiv.symm t
       x ∈ c.1.supp (op i) a ∧ c.1.act f.op a x = y}

private theorem graphs_injective :
    Function.Injective (graphs (κ := κ) (L := L) (n := n)) := by
  intro c d h
  have eq {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j)
      (a : (SSet.stdSimplex.{v}.obj n.unop).obj i) (x y : L) :
      (x ∈ c.1.supp i a ∧ c.1.act f a x = y) ↔
      (x ∈ d.1.supp i a ∧ d.1.act f a x = y) := by
    simpa [graphs] using Set.ext_iff.mp h
      (⟨i.unop, j.unop, f.unop, SSet.stdSimplex.objEquiv a⟩, x, y)
  have supp : c.1.supp = d.1.supp := by
    funext i a
    apply Set.ext
    intro x
    constructor
    · exact fun hx => ((eq (𝟙 i) a x x).mp ⟨hx, c.1.id a x hx⟩).1
    · exact fun hx => ((eq (𝟙 i) a x x).mpr ⟨hx, d.1.id a x hx⟩).1
  apply Subtype.ext
  refine Family.ext supp ?_
  funext i j f a x
  by_cases hx : x ∈ c.1.supp i a
  · exact ((eq f a x _).mp ⟨hx, rfl⟩).2.symm
  · exact (c.1.off f a x hx).trans (d.1.off f a x (by rwa [← supp])).symm

/-- For infinite `κ` and labels of cardinality `κ`, there are at most `2 ^ κ` codes on each
standard simplex. The restriction graphs encode every code as a subset of a set of size at most
`κ`. -/
theorem code_le (hκ : ℵ₀ ≤ κ) (hL : Cardinal.mk L = κ) (n : SimplexCategoryᵒᵖ) :
    Cardinal.mk (Code κ L n) ≤ 2 ^ κ := by
  have : Countable (RestrictionIndex n) := countable_indices n
  refine (Cardinal.mk_le_of_injective graphs_injective).trans ?_
  rw [Cardinal.mk_set]
  apply Cardinal.power_le_power_left (by norm_num)
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, hL, Cardinal.mul_eq_self hκ]
  apply Cardinal.mul_le_of_le hκ _ le_rfl
  exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans (by simpa using hκ)

/-- In each degree the universe of `κ`-small labelled Kan fibrations is `μ`-small, if `κ < μ`
are inaccessible and the labels have cardinality `κ`. -/
theorem code_lt (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (hlt : κ < μ)
    (hL : Cardinal.mk L = κ) (n : SimplexCategoryᵒᵖ) :
    Cardinal.mk (Code κ L n) < μ :=
  (code_le hκ.aleph0_lt.le hL n).trans_lt (hμ.isStrongLimit.isStrongPrelimit hlt)

end SimplicialHoTT.Labelled
