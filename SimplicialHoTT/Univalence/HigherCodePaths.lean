/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CodePathSquare
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.CardinalIdentity

/-!
# The interpreted identity of lower codes at a higher level

Let `D` and `F` be fibrant displays, and `e` a Russell universe embedding of the universe of `D`
into that of `F` (HoTTLean's `UHom`): the types of `D` correspond to the terms of a closed type
`e.U` of `F`. The simplicial set of codes of `D` is the fibre of the display of `F` over `e.U`
(`FibrantDisplay.ambient_codes`). When `F` is a Kan level, the identity type of `F` between the
two codes of a pair, as terms of `e.U`, is `FibrantDisplay.higherId`. By
`UniverseJ.pathInFibre_square`, the display of `F` pulls back along it to the ordinary path
object of the simplicial set of codes of `D` (`FibrantDisplay.higherId_square`), and constant
paths go to reflexivity (`FibrantDisplay.pathTerm_refl`).

For classifiers `D` and `F` at cutoffs κ and μ, with μ inaccessible, these are the constructions
for the display of `D` and the level of `F` (`Classifier.toFibrantDisplay`,
`Classifier.toKanLevel`).

## Main definitions

* `FibrantDisplay.pairs`, `FibrantDisplay.first`, `FibrantDisplay.second`: the Kan context of
  pairs of codes of `D` and the two codes of a pair.
* `FibrantDisplay.higherId`: the identity type of `F` between the two codes of a pair.
* `FibrantDisplay.pathTerm`: paths of codes of `D` as identity terms of `F`.
* `Classifier.pairs`, `Classifier.first`, `Classifier.second`, `Classifier.higherId`,
  `Classifier.pathTerm`: the same for classifiers.

## Main results

* `FibrantDisplay.ambient_codes`: the codes of `D` form the fibre of the display of `F` over
  `e.U`.
* `FibrantDisplay.higherId_square`: the path object of the codes of `D` is the pullback of the
  display of `F` along `FibrantDisplay.higherId`.
* `FibrantDisplay.pathTerm_refl`: constant paths go to reflexivity.
* `FibrantDisplay.higherId_subst`: `FibrantDisplay.higherId` is stable under substitution.
* `Classifier.ambient_codes`, `Classifier.higherId_square`, `Classifier.pathTerm_refl`,
  `Classifier.higherId_subst`: the same for classifiers.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen Simplicial

namespace SimplicialHoTT
open UniverseJ

universe v

namespace FibrantDisplay

section
variable (D F : FibrantDisplay.{v}) (e : UHom D.model F.model)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The simplicial set of codes of `D` is the fibre of the display `F.p` over the code `e.U`: the
square of `e.asTm` and `e.U` is a pullback of simplicial sets. This ambient square is needed
because the cylinder is formed in simplicial sets; it is recovered from the chosen display
pullback in Kan contexts. -/
theorem ambient_codes : IsPullback e.asTm.hom (terminal.from D.base) F.p e.U.hom := by
  let sq := F.model.disp_pullback e.U
  let i := sq.isoIsPullback _ _ e.U_pb
  refine (KanPolynomial.ambient F.universeOf e.U).of_iso (fibrantContexts.ι.mapIso i)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (sq.isoIsPullback_hom_fst _ _ e.U_pb).symm
  · exact terminalIsTerminal.hom_ext _ _

/-- The product of the simplicial set of codes of `D` with itself, as a Kan context. -/
abbrev pairs : Kan.{v} :=
  ⟨D.base ⨯ D.base, by
    have : IsFibrant D.base := D.fibrant
    change IsFibrant _
    exact isFibrant_of_fibration (prod.snd : _ ⟶ D.base)⟩

/-- The first code of a pair, a type of `D` over `pairs`. -/
abbrev first : D.pairs ⟶ D.model.Ty := ObjectProperty.homMk prod.fst
/-- The second code of a pair, a type of `D` over `pairs`. -/
abbrev second : D.pairs ⟶ D.model.Ty := ObjectProperty.homMk prod.snd

/-- A code of `D`, read as a term of `F` through `e`, has type `e.U`. -/
theorem asTerm_tp {Γ : Kan.{v}} (a : Γ ⟶ D.model.Ty) :
    (a ≫ e.asTm) ≫ F.model.tp = e.wkU Γ := by
  rw [Category.assoc, e.U_pb.w, ← Category.assoc, UHom.wkU]
  exact congrArg (· ≫ e.U) (ChosenTerminal.isTerminal.hom_ext _ _)

end

variable (D : FibrantDisplay.{v}) (F : KanLevel.{v}) (e : UHom D.model F.model)

/-- The actual identity type of the level `F` on the two codes of a pair, read as terms of the
Russell universe `e.U`. -/
def higherId : D.pairs ⟶ F.model.Ty :=
  F.idIntro.Id (D.first ≫ e.asTm) (D.second ≫ e.asTm)
    (D.asTerm_tp F e _) (D.asTerm_tp F e _)

/-- A simplicial path of codes as an upper-level identity term: the path read as a vertical path
of `F.p` (`pathInFibre`), followed by the top map of the chosen square classifying the endpoint map
of the vertical paths of `F.p`. -/
def pathTerm : P D.base ⟶ F.total :=
  pathInFibre (D.ambient_codes F e) ≫
    F.endpoints_square.choose_spec.choose

/-- The path object of the codes of `D` is the pullback of the display of `F` along
`higherId`. -/
theorem higherId_square :
    IsPullback (D.pathTerm F e) (prod.lift (p₀ D.base) (p₁ D.base)) F.p
      (D.higherId F e).hom :=
  (pathInFibre_square (D.ambient_codes F e)).paste_horiz
    F.endpoints_square.choose_spec.choose_spec

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The path comparison takes constant paths to HoTTLean reflexivity. -/
theorem pathTerm_refl :
    refl D.base ≫ D.pathTerm F e = (F.idIntro.refl e.asTm e.U_pb.w).hom := by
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

/-- The identity type `higherId` is stable under every substitution into the pair of codes. -/
theorem higherId_subst {Γ : Kan.{v}} (σ : Γ ⟶ D.pairs) :
    σ ≫ D.higherId F e =
    F.idIntro.Id (σ ≫ D.first ≫ e.asTm) (σ ≫ D.second ≫ e.asTm)
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU])
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU]) := by
  exact (F.idIntro.Id_comp σ _ _ (D.asTerm_tp F e D.first) (D.asTerm_tp F e D.second)).symm

end FibrantDisplay

namespace Classifier

variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
  (e : UHom D.model F.model)

/-- The simplicial set of codes of `D` is the fibre of the display `F.p` over the code `e.U`: the
square of `e.asTm` and `e.U` is a pullback of simplicial sets. This ambient square is needed
because the cylinder is formed in simplicial sets; it is recovered from the chosen display
pullback in Kan contexts. -/
theorem ambient_codes : IsPullback e.asTm.hom (terminal.from D.base) F.p e.U.hom :=
  D.toFibrantDisplay.ambient_codes F.toFibrantDisplay e

/-- The product of the simplicial set of codes of `D` with itself, as a Kan context. -/
abbrev pairs : Kan.{v} :=
  D.toFibrantDisplay.pairs

/-- The first code of a pair, a type of `D` over `pairs`. -/
abbrev first : D.pairs ⟶ D.model.Ty := D.toFibrantDisplay.first
/-- The second code of a pair, a type of `D` over `pairs`. -/
abbrev second : D.pairs ⟶ D.model.Ty := D.toFibrantDisplay.second

theorem asTerm_tp {Γ : Kan.{v}} (a : Γ ⟶ D.model.Ty) :
    (a ≫ e.asTm) ≫ F.model.tp = e.wkU Γ :=
  D.toFibrantDisplay.asTerm_tp F.toFibrantDisplay e a

variable (hμ : μ.IsInaccessible)

/-- The actual identity type of `F`, for μ inaccessible, on the two codes of a pair, read as terms
of the Russell universe `e.U`. -/
def higherId : D.pairs ⟶ F.model.Ty :=
  D.toFibrantDisplay.higherId (F.toKanLevel hμ) e

/-- A simplicial path of codes as an upper-level identity term: the path read as a vertical path
of `F.p` (`pathInFibre`), followed by the top map of the chosen square classifying the endpoint map
of the vertical paths of `F.p`. -/
def pathTerm : P D.base ⟶ F.total :=
  D.toFibrantDisplay.pathTerm (F.toKanLevel hμ) e

theorem higherId_square :
    IsPullback (D.pathTerm F e hμ) (prod.lift (p₀ D.base) (p₁ D.base)) F.p
      (D.higherId F e hμ).hom :=
  D.toFibrantDisplay.higherId_square (F.toKanLevel hμ) e

/-- The path comparison takes constant paths to HoTTLean reflexivity. -/
theorem pathTerm_refl :
    refl D.base ≫ D.pathTerm F e hμ = ((F.idIntro hμ).refl e.asTm e.U_pb.w).hom :=
  D.toFibrantDisplay.pathTerm_refl (F.toKanLevel hμ) e

/-- The identity type `higherId` is stable under every substitution into the pair of codes. -/
theorem higherId_subst {Γ : Kan.{v}} (σ : Γ ⟶ D.pairs) :
    σ ≫ D.higherId F e hμ =
    (F.idIntro hμ).Id (σ ≫ D.first ≫ e.asTm) (σ ≫ D.second ≫ e.asTm)
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU])
      (by rw [Category.assoc, D.asTerm_tp F e, UHom.comp_wkU]) :=
  D.toFibrantDisplay.higherId_subst (F.toKanLevel hμ) e σ

end Classifier

end SimplicialHoTT
