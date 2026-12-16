import SimplicialHoTT.Clan.ClanUniverses
import SimplicialHoTT.Simplicial.Clan.SimplicialPi

/-! # The Kan Π-clan on simplicial sets -/

noncomputable section

section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace SimplicialHoTT.ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
open scoped SSet.modelCategoryQuillen


/-- All Kan fibrations give a π-preclan on SSet. The full subcategory of
Kan complexes gives the π-clan including the terminal projection axiom. -/
def kan : PiClan (fibrations SSet.{v}) (fun X => SSet.KanComplex X) :=
  ofModel fun p hp => ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q hQ => (fibration_iff _).mp (ssetPi_fibration p Q hp ((fibration_iff _).mpr hQ)))

#print axioms kan
end SimplicialHoTT.ClanPresentation
end

section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C]

abbrev Kan := (fibrantContexts (D := SSet.{v})).FullSubcategory
abbrev KanDisplay := PiClan.arrows (fibrations SSet.{v}) fibrantContexts
end SimplicialHoTT.ClanPresentation
end
