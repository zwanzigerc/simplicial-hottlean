import SimplicialHoTT.Simplicial.Clan.Kan
import SimplicialHoTT.Proposals.GeneratorLifts

/-! # Displays of Kan complexes as equipped arrows (proposal) -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C]

/-- Display membership is exactly admission of discrete horn-filler data.
Context morphisms are ordinary simplicial maps. -/
theorem display_iff {E B : Kan.{v}} (p : E ⟶ B) :
    KanDisplay p ↔ Nonempty (SimplicialLifts.Choices SimplicialLifts.horns (Arrow.mk p.hom)) :=
  (fibration_iff p.hom).symm.trans (SimplicialLifts.horns_iff (Arrow.mk p.hom)).symm

#print axioms display_iff
end SimplicialHoTT.ClanPresentation
