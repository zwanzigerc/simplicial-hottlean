/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Clan.ClanUniverses
import SimplicialHoTT.Simplicial.Clan.SimplicialPi

/-!
# The Kan Π-clan on simplicial sets

The base is the full subcategory `Kan` of Kan complexes. All Kan fibrations between these objects
are displays (`KanDisplay`); only the small ones need to be classified by a chosen universe. This
Π-clan is presented in simplicial sets by `kan`, in the sense of `PiClan` (Hua–Xu, Definitions 3.2
and 3.3): Π along a Kan fibration is the simplicial dependent product `ssetPi`, right adjoint to
pullback, which preserves Kan fibrations (`ssetPi_fibration`).

## Main definitions

* `ClanPresentation.kan`: Kan complexes and all Kan fibrations, as a `ClanPresentation.PiClan` in
  simplicial sets.
* `ClanPresentation.Kan`: the full subcategory of Kan complexes.
* `ClanPresentation.KanDisplay`: the maps of Kan complexes that are Kan fibrations.

## References

* J. Hua, Y. Xu, *Polynomial functors in π-clans for the semantics of type theory*,
  arXiv:2602.05689.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.ClanPresentation
universe v

/-- Kan complexes and Kan fibrations as a `PiClan` presented in simplicial sets. All Kan fibrations
give a Π-preclan on `SSet`, with Π along a Kan fibration given by `ssetPi`. The full subcategory of
Kan complexes then presents the Π-clan, including the terminal projection axiom: the map from a
Kan complex to the terminal object is a Kan fibration. -/
def kan : PiClan (fibrations SSet.{v}) (fun X => SSet.KanComplex X) :=
  ofModel fun p hp => ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q hQ => (fibration_iff _).mp (ssetPi_fibration p Q hp ((fibration_iff _).mpr hQ)))

/-- The full subcategory of Kan complexes, the fibrant simplicial sets: the contexts of the Kan
Π-clan. -/
abbrev Kan := (fibrantContexts (D := SSet.{v})).FullSubcategory
/-- The displays of the Kan Π-clan: maps of Kan complexes whose underlying map of simplicial sets
is a Kan fibration. -/
abbrev KanDisplay := PiClan.arrows (fibrations SSet.{v}) fibrantContexts

end SimplicialHoTT.ClanPresentation
