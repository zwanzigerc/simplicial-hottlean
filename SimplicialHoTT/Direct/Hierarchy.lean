import SimplicialHoTT.Direct.Univalence
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.MixedUnivalence

/-! # The direct presentation: the tower of universes and univalence between levels -/

noncomputable section

section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

def successor : UHom (classifier κ hκ).model (classifier μ hμ).model :=
  (classifier κ hκ).successor (classifier μ hμ) hκ hμ lt

end Direct

#print axioms Direct.successor
end SimplicialHoTT
end

section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

def tower : Tower Kan.{v} :=
  K.tower (fun i => classifier _ (K.inaccessible i))

def formers : (tower K).Formers :=
  K.formers (fun i => classifier _ (K.inaccessible i))

end Direct

#print axioms Direct.tower
#print axioms Direct.formers
end SimplicialHoTT
end

section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

def levels : Levels.{v} :=
  ⟨κ, μ, hκ, hμ, lt.le, classifier κ hκ, classifier μ hμ⟩

def univalenceTerm :=
  (levels hκ hμ lt).univalenceTerm (successor hκ hμ lt) (bridgeAt hκ)

def univalenceAt (K : Cutoffs.{v}) {i j : ℕ} (ij : i < j) :=
  K.univalenceAt (fun k => classifier _ (K.inaccessible k))
    (fun k => bridgeAt (K.inaccessible k)) ij

end Direct

#print axioms Direct.univalenceTerm
#print axioms Direct.univalenceAt
end SimplicialHoTT
end
