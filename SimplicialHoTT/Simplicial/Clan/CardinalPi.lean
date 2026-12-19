/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.CardinalBounds
import SimplicialHoTT.Simplicial.Clan.SmallMapPi

/-!
# The Π-preclan of bounded Kan fibrations

For an inaccessible cardinal `κ`, the Kan fibrations whose fibres have cardinality less than `κ`
(`KanBelow κ`) are the displays of a `ClanPresentation.PiPreclan` on simplicial sets, a π-preclan
in the sense of Hua–Xu (Definition 3.3), with Π along a display given by the simplicial dependent
product `ClanPresentation.ssetPi`. We combine the bounds on the fibres of an arbitrary right
adjoint to pullback (`SimplicialHoTT.Simplicial.Clan.CardinalBounds`) with the preservation of
fibrations by the chosen simplicial dependent product (`ClanPresentation.ssetPi_fibration`,
`ClanPresentation.ssetPi_map_fibration`).

## Main definitions

* `KanBelow.preclan`: the Π-preclan of Kan fibrations with fibres below an inaccessible `κ`.

## Main results

* `KanBelow.pi`, `KanBelow.pi_map`: for inaccessible `κ`, the dependent product along a map in
  `KanBelow κ` preserves `KanBelow κ`, on objects and on maps of the slice.

## References

* J. Hua, Y. Xu, *Polynomial functors in π-clans for the semantics of type theory*,
  arXiv:2602.05689.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanBelow
universe v
variable {κ : Cardinal.{v}} {X Y : SSet.{v}} {U V : Over X}

/-- For inaccessible `κ`, the dependent product along a map `p` in `KanBelow κ` preserves bounded
fibrations between objects over `X`: if `g.left` is in `KanBelow κ`, so is the underlying map of
`(ssetPi p).map g`. -/
theorem pi_map (hκ : κ.IsInaccessible) (p : X ⟶ Y) (g : U ⟶ V)
    (hp : KanBelow κ p) (hg : KanBelow κ g.left) : KanBelow κ ((ssetPi p).map g).left :=
  ⟨ssetPi_map_fibration p g hp.1 hg.1,
    bounded_pi_map hκ p _ (ssetPiAdjunction p) g hp hg.2⟩

/-- For inaccessible `κ`, the object part of the dependent product along a map in `KanBelow κ`
preserves the principal class `KanBelow κ`. -/
theorem pi (hκ : κ.IsInaccessible) (p : X ⟶ Y) (Q : Over X)
    (hp : KanBelow κ p) (hQ : KanBelow κ Q.hom) : KanBelow κ ((ssetPi p).obj Q).hom :=
  ⟨ssetPi_fibration p Q hp.1 hQ.1, bounded_pi hκ p _ (ssetPiAdjunction p) Q hp hQ.2⟩

/-- For inaccessible `κ`, the Kan fibrations with fibres of cardinality less than `κ`, as a
`PiPreclan` on simplicial sets: they contain the isomorphisms and are closed under composition and
pullback, and Π along such a fibration is the simplicial dependent product `ssetPi`. -/
def preclan (hκ : κ.IsInaccessible) : PiPreclan (C := SSet.{v}) (fun _ _ f => KanBelow κ f) where
  iso f _ := iso hκ f
  comp := comp hκ
  baseChange := baseChange
  products p hp := ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q h => pi hκ p Q hp h)

end SimplicialHoTT.KanBelow
