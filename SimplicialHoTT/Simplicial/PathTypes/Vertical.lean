/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SmallPi
import SimplicialHoTT.Simplicial.PathTypes.VerticalFibration

/-!
# Smallness of the vertical path family

For a map `p : E ⟶ B` in `SSet.{v + 1}` with `v`-small fibres, the endpoint map
`Vertical.endpoints p` of its vertical paths again has `v`-small fibres (`bounded_endpoints`); if
`p` is moreover a Kan fibration, the endpoint map is a small Kan fibration (`small_endpoints`),
which is what a universe of small Kan fibrations needs in order to classify it
(`Presentation.path_square`). A simplex of the endpoint fibre gives a map from a simplex times the
interval to `E` over the base. The source endpoint is fixed, so that map already determines the
original simplex.

## Main results

* `Vertical.bounded_endpoints`: the endpoint map of a map with `v`-small fibres has `v`-small
  fibres.
* `Vertical.small_endpoints`: the endpoint map of a small Kan fibration is a small Kan fibration.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet SimplicialHoTT.Labelled.RelativePath SimplicialHoTT.ClanPresentation
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Vertical

universe v
variable {E B : SSet.{v + 1}} (p : E ⟶ B)

/-- If `p` has `v`-small fibres, so does the endpoint map of its vertical paths. The size bound for
the two-endpoint map does not require fibrancy. -/
theorem bounded_endpoints (hp : Bounded p) : Bounded (endpoints p) := by
  intro n y
  let b := (SSet.yonedaEquiv (X := pullback p p) (n := n.unop)).symm y
  let a := b ≫ pullback.fst p p
  let T := Over.mk (fst (SSet.stdSimplex.obj n.unop) Δ[1] ≫ a ≫ p)
  have ht : ∀ m, Small.{v} (T.left.obj m) := by
    intro m
    change Small.{v} ((SSet.stdSimplex.{v + 1}.obj n.unop).obj m × (Δ[1] : SSet.{v + 1}).obj m)
    have : Small.{v} ((SSet.stdSimplex.{v + 1}.obj n.unop).obj m) :=
      small_map SSet.stdSimplex.objEquiv
    have : Small.{v} ((Δ[1] : SSet.{v + 1}).obj m) := small_map SSet.stdSimplex.objEquiv
    infer_instance
  have h := bounded_over (Q := Over.mk p) ht hp
  let ev := (SSet.yonedaEquiv (X := paths p) (n := n.unop)).symm
  have hs (x : {x // (endpoints p).app n x = y}) :
      ev x.val ≫ source p (𝟙 E) = a := by
    rw [← endpoints_fst, ← Category.assoc,
      show ev x.val ≫ endpoints p = _ from SSet.yonedaEquiv_symm_comp _ _, x.property]
  let c : {x // (endpoints p).app n x = y} → (T ⟶ Over.mk p) :=
    fun x => Over.homMk (ev x.val ▷ Δ[1] ≫ trace p (𝟙 E)) (by
      dsimp only [T, Over.mk_hom]
      rw [Category.assoc _ (trace p (𝟙 E)) p, trace_over, whiskerRight_fst_assoc, Category.id_comp,
        ← Category.assoc (ev x.val), hs x])
  refine small_of_injective (f := c) ?_
  intro x z e
  apply Subtype.ext
  apply ev.injective
  apply Labelled.RelativePath.ext ((hs x).trans (hs z).symm)
  exact congrArg (fun g => g.left) e

/-- If `p` is a small Kan fibration, so is the endpoint map of its vertical paths: the ordinary
family of vertical paths is again classified at the same level. -/
theorem small_endpoints (hp : ClanPresentation.SmallKan p) : ClanPresentation.SmallKan
    (endpoints p) := by
  have := hp.1
  exact ⟨endpoints_fibration p, bounded_endpoints p hp.2⟩

end SimplicialHoTT.Vertical
