/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.MixedUnivalence
import SimplicialHoTT.Univalence.MixedApplication
import SimplicialHoTT.Univalence.TermEquations

/-!
# Substitution and reflexivity for the interpreted eliminator

For a Kan level `D` and a fibrant display `F`, the identity eliminator `KanLevel.idElim` for the
identity types of `D` with motives in `F` is stable under substitution (`KanLevel.j_subst`) and
computes strictly on reflexivity (`KanLevel.j_refl`). These restate the fields `jElim_comp` and
`reflSubst_jElim` of HoTTLean's `PolymorphicIdElim` for `KanLevel.idElim`, which gives identity
elimination in a tower of Kan levels (`KanUniverseTower.Infinite.towerFormers`). For classifiers
`D` and `F`, with `D` at an inaccessible cutoff κ, the same holds for `Classifier.idElim`, which
gives identity elimination in the tower of universes (`Cutoffs.formers`).

## Main results

* `KanLevel.j_subst`: `jElim` commutes with substitution.
* `KanLevel.j_refl`: restricted along the reflexivity substitution, `jElim` is the base case.
* `Classifier.j_subst`, `Classifier.j_refl`: the same for classifiers.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace KanLevel
variable (D : KanLevel.{v}) (F : FibrantDisplay.{v})
  {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ)
  {A : Γ ⟶ D.model.Ty} (a : Γ ⟶ D.model.Tm) (ha : a ≫ D.model.tp = A)
  (C : D.idIntro.motiveCtx a ha ⟶ F.model.Ty)
  (r : Γ ⟶ F.model.Tm) (hr : r ≫ F.model.tp = D.idIntro.reflInst a ha ≫ C)

/-- `jElim` commutes with substitution. -/
theorem j_subst :
    (D.idElim F).jElim (A := σ ≫ A) (σ ≫ a) (by simp [ha])
      (D.idIntro.motiveSubst σ a ha rfl ≫ C) (σ ≫ r)
      (by simp [hr, PolymorphicIdIntro.reflInst_comp_motiveSubst_assoc]) =
    D.idIntro.motiveSubst σ a ha rfl ≫ (D.idElim F).jElim a ha C r hr :=
  (D.idElim F).jElim_comp σ a ha C r hr

/-- Restricted along the reflexivity substitution, `jElim` is the base case. -/
theorem j_refl :
    D.idIntro.reflInst a ha ≫ (D.idElim F).jElim a ha C r hr = r :=
  (D.idElim F).reflSubst_jElim a ha C r hr

end KanLevel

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
  (D.toKanLevel hκ).j_subst F.toFibrantDisplay σ a ha C r hr

theorem j_refl :
    (D.idIntro hκ).reflInst a ha ≫ (D.idElim F hκ).jElim a ha C r hr = r :=
  (D.toKanLevel hκ).j_refl F.toFibrantDisplay a ha C r hr

end Classifier

end SimplicialHoTT
