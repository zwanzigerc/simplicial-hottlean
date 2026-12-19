/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SmallPi

/-!
# Closure of small Kan maps under slice dependent products

The dependent product along a small Kan fibration `p` takes small Kan fibrations between arbitrary
objects of the slice over the domain of `p` to small Kan fibrations (`smallKan_pi_map`), the
version for maps of the slice of `smallKan_pi` (`SimplicialHoTT.Simplicial.Clan.SmallPi`). The
size bound holds for every right adjoint to pullback along `p` (`bounded_pi_map`): bound each fibre
of the induced map by transposing a simplex over a fixed target via the adjunction. Only the
pullback of a simplex and the fibres of the input map must be small. Fibrancy comes from
`ssetPi_map_fibration`.

## Main results

* `ClanPresentation.bounded_pi_map`: a right adjoint to pullback along a small Kan fibration takes
  maps of the slice with `v`-small fibres to maps with `v`-small fibres.
* `ClanPresentation.smallKan_pi_map`: the dependent product along a small Kan fibration takes small
  Kan fibrations between objects of the slice to small Kan fibrations.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.ClanPresentation
universe v
variable {X Y : SSet.{v + 1}} {U V : Over X}

/-- When `T` is degreewise `v`-small and `g.left` is bounded, the maps `f : T ⟶ U` over `X` with
`f ≫ g = k` form a `v`-small type: maps out of a degreewise small test object lifting one
prescribed map form a small type, even when the target of the latter map is large. -/
theorem bounded_over_lifts {T : Over X} (g : U ⟶ V) (k : T ⟶ V)
    (hT : ∀ n, Small.{v} (T.left.obj n)) (hg : Bounded g.left) :
    Small.{v} {f : T ⟶ U // f ≫ g = k} := by
  let F (n : SimplexCategoryᵒᵖ) (x : T.left.obj n) :=
    {z : U.left.obj n // g.left.app n z = k.left.app n x}
  have : ∀ n x, Small.{v} (F n x) := fun n x => hg n _
  let c : {f : T ⟶ U // f ≫ g = k} → (∀ n, ∀ x, F n x) := fun f n x =>
    ⟨f.val.left.app n x, ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun a => a.left) f.property) n) x⟩
  refine small_of_injective (f := c) ?_
  intro f h e
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply SSet.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ fun x => congrArg Subtype.val (congrFun (congrFun e n) x)

/-- Every right adjoint to pullback along a small Kan fibration preserves
bounded maps in the slice, independently of the model structure on maps. -/
theorem bounded_pi_map (p : X ⟶ Y) (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P)
    (g : U ⟶ V) (hp : SmallKan p) (hg : Bounded g.left) :
    Bounded (P.map g).left := by
  intro n y
  let b := (SSet.yonedaEquiv (X := (P.obj V).left) (n := n.unop)).symm y
  let a := b ≫ (P.obj V).hom
  let j : Over.mk a ⟶ P.obj V := Over.homMk b rfl
  let T := (Over.pullback p).obj (Over.mk a)
  have ht : ∀ m, Small.{v} (T.left.obj m) := by
    intro m
    have : Small.{v} ((SSet.stdSimplex.{v + 1}.obj n.unop).obj m) :=
      small_map SSet.stdSimplex.objEquiv
    have hs := (smallKan_baseChange (IsPullback.of_hasPullback a p).flip hp).2 m
    exact small_map (Equiv.sigmaFiberEquiv (fun x => (pullback.fst a p).app m x)).symm
  let k : T ⟶ V := (adj.homEquiv (Over.mk a) V).symm j
  have hs := bounded_over_lifts g k ht hg
  let ev := (SSet.yonedaEquiv (X := (P.obj U).left) (n := n.unop)).symm
  have ev_over (x : {x // (P.map g).left.app n x = y}) :
      ev x.val ≫ (P.map g).left = b := by
    rw [show ev x.val ≫ (P.map g).left = _ from SSet.yonedaEquiv_symm_comp _ _, x.property]
  let φ : {x // (P.map g).left.app n x = y} → (Over.mk a ⟶ P.obj U) :=
    fun x => Over.homMk (ev x.val) (by
      dsimp only [Over.mk_hom, a]
      rw [← Over.w (P.map g), ← Category.assoc, ev_over x])
  have w : ∀ x, φ x ≫ P.map g = j := by
    intro x
    apply Over.OverMorphism.ext
    exact ev_over x
  let c : {x // (P.map g).left.app n x = y} → {f : T ⟶ U // f ≫ g = k} :=
    fun x => ⟨(adj.homEquiv (Over.mk a) U).symm (φ x), by
      rw [← adj.homEquiv_naturality_right_symm, w]⟩
  refine small_of_injective (f := c) ?_
  intro x z e
  have h : φ x = φ z :=
    (adj.homEquiv (Over.mk a) U).symm.injective (congrArg Subtype.val e)
  exact Subtype.ext (ev.injective (congrArg (fun t => t.left) h))

/-- The dependent product along a small Kan fibration `p` takes a map `g` of the slice whose
underlying map is a small Kan fibration to a map whose underlying map is a small Kan fibration:
closure under dependent product on maps, without any smallness or fibrancy hypotheses on the two
structure maps to `X`. -/
theorem smallKan_pi_map (p : X ⟶ Y) {U V : Over X} (g : U ⟶ V) (hp : SmallKan p)
    (hg : SmallKan g.left) :
    SmallKan ((ssetPi p).map g).left :=
  ⟨ssetPi_map_fibration p g hp.1 hg.1, bounded_pi_map p _ (ssetPiAdjunction p) g hp hg.2⟩

end SimplicialHoTT.ClanPresentation
