import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.MixedUnivalence
import SimplicialHoTT.Univalence.MixedApplication
import SimplicialHoTT.Univalence.TermEquations

/-! # Substitution and reflexivity for the interpreted eliminator -/
noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
  (hκ : κ.IsInaccessible) {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ)
  {A : Γ ⟶ D.model.Ty} (a : Γ ⟶ D.model.Tm) (ha : a ≫ D.model.tp = A)
  (C : (D.idIntro hκ).motiveCtx a ha ⟶ F.model.Ty)
  (r : Γ ⟶ F.model.Tm) (hr : r ≫ F.model.tp = (D.idIntro hκ).reflInst a ha ≫ C)

theorem j_subst :
    (D.idElim F hκ).jElim (A := σ ≫ A) (σ ≫ a) (by simp [ha])
      ((D.idIntro hκ).motiveSubst σ a ha rfl ≫ C) (σ ≫ r)
      (by simp [hr, PolymorphicIdIntro.reflInst_comp_motiveSubst_assoc]) =
    (D.idIntro hκ).motiveSubst σ a ha rfl ≫ (D.idElim F hκ).jElim a ha C r hr :=
  (D.idElim F hκ).jElim_comp σ a ha C r hr

theorem j_refl :
    (D.idIntro hκ).reflInst a ha ≫ (D.idElim F hκ).jElim a ha C r hr = r :=
  (D.idElim F hκ).reflSubst_jElim a ha C r hr

end Classifier

end SimplicialHoTT
