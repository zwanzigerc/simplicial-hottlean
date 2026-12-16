import SimplicialHoTT.Univalence.MixedMaps
import SimplicialHoTT.Univalence.CardinalIdentity
import SimplicialHoTT.Univalence.SimplicialSections

/-!
# The same section interpretation at both levels

The two section equations of a mixed equivalence live at different levels.
Each is a self-map equation, so the existing interpretation of isSection
applies once at each cutoff, including its substitution proof.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Classifier
universe v
variable {κ : Cardinal.{v}} (D : Classifier κ) (hκ : κ.IsInaccessible)

def ops : Operations.{v} where
  D := ⟨D.total, D.base, D.p, D.small.1, D.closed, D.pathType hκ⟩
  pi := D.pi D D hκ le_rfl le_rfl
  sigma := D.sigma D D hκ le_rfl le_rfl
  recursor := @UniverseJ.standard _ D.ambient D.small.1

variable {Γ Δ : Kan.{v}} (A : D.Ty Γ) (m : D.Map D A A)

abbrev sectionValue : D.model.ext A ⟶ D.model.Tm := ObjectProperty.homMk (m.val ≫ D.x A)

abbrev sectionCode : D.Ty Γ := (D.ops hκ).sectionCode A m

def readSection : D.Tm (D.sectionCode hκ A m) ≃
    SliceHomotopy (D.pairMap A) (D.pairMap A) m.val (𝟙 (D.X A)) :=
  (D.ops hκ).readSection A m

theorem sectionCode_subst (σ : Δ ⟶ Γ) (m' : D.Map D (σ ≫ A) (σ ≫ A))
    (hm : m'.val ≫ D.wk A σ = D.wk A σ ≫ m.val) :
    D.sectionCode hκ (σ ≫ A) m' = σ ≫ D.sectionCode hκ A m :=
  (D.ops hκ).sectionCode_subst A m σ m' hm

end SimplicialHoTT.Classifier
