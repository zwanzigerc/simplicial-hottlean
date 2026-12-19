/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.Kan
import SimplicialHoTT.Proposals.GeneratorLifts

/-!
# Kan displays and chosen horn fillers (proposal)

This module is part of the proposal of `SimplicialHoTT.Proposals.GeneratorLifts`; no module
outside `SimplicialHoTT.Proposals` uses it. It characterizes the displays of the Π-clan of Kan
complexes, the Kan fibrations between Kan complexes, by discrete horn-filler data: a map of Kan
complexes is a display exactly when it admits a chosen diagonal for every square from a horn
inclusion. Context morphisms remain ordinary simplicial maps, with no condition on fillers.

## Main results

* `ClanPresentation.display_iff`: a map of Kan complexes is a display if and only if it admits
  chosen fillers against all horn inclusions.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C]

/-- Display membership is exactly admission of discrete horn-filler data: a map of Kan complexes
is a Kan fibration if and only if it has a chosen diagonal for every square from a horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]`. Context morphisms are ordinary simplicial maps. -/
theorem display_iff {E B : Kan.{v}} (p : E ⟶ B) :
    KanDisplay p ↔ Nonempty (SimplicialLifts.Choices SimplicialLifts.horns (Arrow.mk p.hom)) :=
  (fibration_iff p.hom).symm.trans (SimplicialLifts.horns_iff (Arrow.mk p.hom)).symm

end SimplicialHoTT.ClanPresentation
