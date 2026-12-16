import SimplicialHoTT.Simplicial.Clan.CardinalBounds
import SimplicialHoTT.Simplicial.Clan.SmallMapPi

/-!
# The Π-preclan of bounded Kan fibrations

Combine the bounds on the fibres of an arbitrary right adjoint to pullback
with the preservation of fibrations by the chosen simplicial dependent product.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanBelow
universe v
variable {κ : Cardinal.{v}} {X Y : SSet.{v}} {U V : Over X}

/-- The dependent product preserves bounded fibrations of objects over X. -/
theorem pi_map (hκ : κ.IsInaccessible) (p : X ⟶ Y) (g : U ⟶ V)
    (hp : KanBelow κ p) (hg : KanBelow κ g.left) : KanBelow κ ((ssetPi p).map g).left :=
  ⟨ssetPi_map_fibration p g hp.1 hg.1,
    bounded_pi_map hκ p _ (ssetPiAdjunction p) g hp hg.2⟩

/-- The object part of the dependent product preserves the principal class. -/
theorem pi (hκ : κ.IsInaccessible) (p : X ⟶ Y) (Q : Over X)
    (hp : KanBelow κ p) (hQ : KanBelow κ Q.hom) : KanBelow κ ((ssetPi p).obj Q).hom :=
  ⟨ssetPi_fibration p Q hp.1 hQ.1, bounded_pi hκ p _ (ssetPiAdjunction p) Q hp hQ.2⟩

def preclan (hκ : κ.IsInaccessible) : PiPreclan (C := SSet.{v}) (fun _ _ f => KanBelow κ f) where
  iso f _ := iso hκ f
  comp := comp hκ
  baseChange := baseChange
  products p hp := ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q h => pi hκ p Q hp h)

end SimplicialHoTT.KanBelow
