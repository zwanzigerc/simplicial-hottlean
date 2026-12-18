import SimplicialHoTT.Univalence.CodePathSquare
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.CardinalIdentity

/-! # The interpreted identity of lower codes at a higher level -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen Simplicial

namespace SimplicialHoTT.Classifier
open UniverseJ

universe v
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
  (e : UHom D.model F.model)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The cylinder is formed in simplicial sets. Recover the ambient pullback
from the chosen display pullback in Kan contexts. -/
theorem ambient_codes : IsPullback e.asTm.hom (terminal.from D.base) F.p e.U.hom := by
  let sq := F.model.disp_pullback e.U
  let i := sq.isoIsPullback _ _ e.U_pb
  refine (KanPolynomial.ambient F.universeOf e.U).of_iso (fibrantContexts.ι.mapIso i)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (sq.isoIsPullback_hom_fst _ _ e.U_pb).symm
  · exact terminalIsTerminal.hom_ext _ _

abbrev pairs : Kan.{v} :=
  ⟨D.base ⨯ D.base, by
    have : IsFibrant D.base := D.fibrant
    change IsFibrant _
    exact isFibrant_of_fibration (prod.snd : _ ⟶ D.base)⟩

abbrev first : D.pairs ⟶ D.model.Ty := ObjectProperty.homMk prod.fst
abbrev second : D.pairs ⟶ D.model.Ty := ObjectProperty.homMk prod.snd

theorem asTerm_tp {Γ : Kan.{v}} (a : Γ ⟶ D.model.Ty) :
    (a ≫ e.asTm) ≫ F.model.tp = e.wkU Γ := by
  rw [Category.assoc, e.U_pb.w, ← Category.assoc, UHom.wkU]
  exact congrArg (· ≫ e.U) (ChosenTerminal.isTerminal.hom_ext _ _)

variable (hμ : μ.IsInaccessible)

/-- The actual identity type on the two terms of the Russell universe. -/
def higherId : D.pairs ⟶ F.model.Ty :=
  (F.idIntro hμ).Id (D.first ≫ e.asTm) (D.second ≫ e.asTm)
    (D.asTerm_tp F e _) (D.asTerm_tp F e _)

/-- Turn a simplicial path of codes into an upper-level identity term. -/
def pathTerm : P D.base ⟶ F.total :=
  pathInFibre (D.ambient_codes F e) ≫
    ((F.classify _).mp (F.small_endpoints hμ)).choose_spec.choose

theorem higherId_square :
    IsPullback (D.pathTerm F e hμ) (prod.lift (p₀ D.base) (p₁ D.base)) F.p
      (D.higherId F e hμ).hom :=
  (pathInFibre_square (D.ambient_codes F e)).paste_horiz
    ((F.classify _).mp (F.small_endpoints hμ)).choose_spec.choose_spec

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The path comparison takes constant paths to HoTTLean reflexivity. -/
theorem pathTerm_refl :
    refl D.base ≫ D.pathTerm F e hμ = ((F.idIntro hμ).refl e.asTm e.U_pb.w).hom := by
  let h := D.ambient_codes F e
  have w : (fst D.base Δ[1] ≫ e.asTm.hom) ≫ F.p =
      fst D.base Δ[1] ≫ terminal.from D.base ≫ e.U.hom := by
    rw [Category.assoc, h.w]
  have eq : refl D.base ≫ pathInFibre h =
      Vertical.pack F.p (A := terminal.from D.base ≫ e.U.hom) (fst D.base Δ[1] ≫ e.asTm.hom) w := by
    have hw : Vertical.run F.p (refl D.base ≫ pathInFibre h) = fst D.base Δ[1] ≫ e.asTm.hom := by
      rw [run_pathInFibre, ← Category.assoc, refl_eval]
    apply Labelled.RelativePath.ext
    · have h₀ := Vertical.run_zero F.p (refl D.base ≫ pathInFibre h)
      rw [hw, Vertical.endpoints_fst] at h₀
      exact h₀.symm.trans Labelled.RelativePath.mk_source.symm
    · exact hw.trans (Vertical.run_pack F.p _ w).symm
  rw [pathTerm, ← Category.assoc, eq]
  rfl

/-- The comparison is stable under every substitution into the pair of codes. -/
theorem higherId_subst {Γ : Kan.{v}} (σ : Γ ⟶ D.pairs) :
    σ ≫ D.higherId F e hμ =
    (F.idIntro hμ).Id (σ ≫ D.first ≫ e.asTm) (σ ≫ D.second ≫ e.asTm)
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU])
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU]) := by
  exact ((F.idIntro hμ).Id_comp σ _ _ (D.asTerm_tp F e D.first) (D.asTerm_tp F e D.second)).symm

end SimplicialHoTT.Classifier
