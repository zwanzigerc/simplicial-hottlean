/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Presheaf
import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Dependent products of simplicial sets

Specialize PaperLib's slice adjunction to simplicial sets: `ssetPi p` is the dependent product
along a map `p`, right adjoint to pullback along `p` (`ssetPiAdjunction`). Pullback along a Kan
fibration takes a horn to an anodyne extension (`ssetPi_horn_pullback`), hence the right adjoint
preserves fibrations of objects and maps in the slice (`ssetPi_fibration`,
`ssetPi_map_fibration`). The proof for horns goes through PaperLib's minimal fibrations
(`exists_minimal_subcomplex_sdr`, `trivial_minimal_fibration_over_stdSimplex`).

## Main definitions

* `ClanPresentation.ssetPi`: the dependent product along a map of simplicial sets.
* `ClanPresentation.ssetPiAdjunction`: pullback along `p` is left adjoint to `ssetPi p`.

## Main results

* `ClanPresentation.ssetPi_horn_pullback`: the pullback of a horn inclusion along a Kan fibration
  over the simplex is an anodyne extension.
* `ClanPresentation.ssetPi_map_fibration`: the dependent product along a Kan fibration takes
  fibrations between arbitrary objects of the slice to fibrations.
* `ClanPresentation.ssetPi_fibration`: dependent products of Kan fibrations along Kan fibrations
  are Kan fibrations.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial
namespace SimplicialHoTT.ClanPresentation
universe v
variable {X Y : SSet.{v}} (p : X ⟶ Y)

/-- The dependent product along `p : X ⟶ Y`, a functor `Over X ⥤ Over Y`: PaperLib's dependent
product for presheaves on the simplex category. -/
def ssetPi : Over X ⥤ Over Y :=
  PaperLib.CategoryTheory.FunctorToTypes.overPushforward p

/-- The dependent product is right adjoint to ordinary pullback along `p`. -/
def ssetPiAdjunction : Over.pullback p ⊣ ssetPi p :=
  PaperLib.CategoryTheory.FunctorToTypes.overPullbackPushforwardAdj p

/-! ## Pulling back horns along Kan fibrations

A minimal fibration over a simplex is a product. For a general fibration,
use the fibrewise deformation retract onto a minimal subfibration before
and after restriction to the horn.
-/

open MonoidalCategory CartesianMonoidalCategory SSet

private theorem weakEquivalence_of_deformation {M E : SSet.{v}} (j : M ⟶ E)
    (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E) (hjr : j ≫ r = 𝟙 M)
    (h₀ : ι₀ ≫ H = 𝟙 E) (h₁ : ι₁ ≫ H = r ≫ j) :
    weakEquivalences SSet.{v} j := by
  have hw : weakEquivalences SSet.{v} H :=
    (weakEquivalences _).of_precomp ι₀ H
      (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₀ E))
      (by rw [h₀]; exact (weakEquivalences _).id_mem _)
  have he : weakEquivalences SSet.{v} (r ≫ j) := by
    rw [← h₁]
    exact (weakEquivalences _).comp_mem _ _
      (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₁ E)) hw
  have hr : RetractArrow j (r ≫ j) :=
    { i := Arrow.homMk j (𝟙 E) (by simp [← Category.assoc, hjr])
      r := Arrow.homMk r (𝟙 E) (by simp)
      retract := by ext <;> simp [hjr] }
  exact (weakEquivalences _).of_retract hr he

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- A fibrewise deformation retraction restricts along every base map. -/
private theorem weakEquivalence_pullback_deformation {A B M E : SSet.{v}}
    (a : A ⟶ B) (p : E ⟶ B) (j : M ⟶ E) (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E)
    (hjr : j ≫ r = 𝟙 M) (hrp : r ≫ j ≫ p = p)
    (h₀ : ι₀ ≫ H = 𝟙 E) (h₁ : ι₁ ≫ H = r ≫ j) (hHp : H ≫ p = fst _ _ ≫ p) :
    ∃ k : pullback a (j ≫ p) ⟶ pullback a p, weakEquivalences SSet.{v} k ∧
      k ≫ pullback.snd a p = pullback.snd a (j ≫ p) ≫ j := by
  let k := pullback.lift (pullback.fst a (j ≫ p)) (pullback.snd a (j ≫ p) ≫ j)
    (by rw [Category.assoc, pullback.condition])
  let s := pullback.lift (pullback.fst a p) (pullback.snd a p ≫ r)
    (by rw [Category.assoc, hrp, pullback.condition])
  let K := pullback.lift (fst _ Δ[1] ≫ pullback.fst a p) (pullback.snd a p ▷ Δ[1] ≫ H)
    (by rw [Category.assoc, Category.assoc, hHp, whiskerRight_fst_assoc, pullback.condition])
  refine ⟨k, weakEquivalence_of_deformation k s K ?_ ?_ ?_, pullback.lift_snd _ _ _⟩
  · apply pullback.hom_ext <;>
      simp [k, s, hjr]
  · apply pullback.hom_ext <;>
      simp [K, ι₀_comp_assoc, h₀]
  · apply pullback.hom_ext <;>
      simp [K, s, k,
        ι₁_comp_assoc, h₁]

private theorem anodyne_pullback_minimal {n : ℕ} {M A : SSet.{v}}
    (a : A ⟶ Δ[n]) (ha : anodyneExtensions a) (q : M ⟶ Δ[n]) (hq : IsMinimalFibration q) :
    anodyneExtensions (pullback.snd a q) := by
  obtain ⟨e, he⟩ := trivial_minimal_fibration_over_stdSimplex q hq
  let F : SSet.{v} := fiber q (stdSimplexVertexZero n)
  have sq : IsPullback (snd F A) (F ◁ a) a (snd F Δ[n]) := by
    refine IsPullback.mk' (by simp) ?_ ?_
    · intro T g g' h₁ h₂
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₁
      simpa using congrArg (fun f => f ≫ fst F Δ[n]) h₂
    · intro T g h w
      refine ⟨CartesianMonoidalCategory.lift (h ≫ fst _ _) g, by simp, ?_⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [w]
  have sq' : IsPullback (snd F A) (F ◁ a ≫ e.hom) a q :=
    sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp [he, F])
  have ei : Arrow.mk (F ◁ a) ≅ Arrow.mk (pullback.snd a q) :=
    Arrow.isoMk sq'.isoPullback e sq'.isoPullback_hom_snd
  exact (anodyneExtensions.arrow_mk_iso_iff ei).mp (ha.whiskerLeft F)

/-- Pulling a horn back along a Kan fibration gives an anodyne extension: the pullback of the horn
inclusion `Λ[n + 1, i] ⟶ Δ[n + 1]` along a Kan fibration over `Δ[n + 1]` is anodyne. -/
theorem ssetPi_horn_pullback {n : ℕ} (i : Fin (n + 2)) {E : SSet.{v}} (p : E ⟶ Δ[n + 1])
    [Fibration p] : SSet.anodyneExtensions (pullback.snd Λ[n + 1, i].ι p) := by
  obtain ⟨M, r, H, hm, hjr, hrp, h₀, h₁, _, hHp⟩ := exists_minimal_subcomplex_sdr p
  have hj := weakEquivalence_of_deformation M.ι r H hjr h₀ h₁
  obtain ⟨k, hk, w⟩ :=
    weakEquivalence_pullback_deformation Λ[n + 1, i].ι p M.ι r H hjr hrp h₀ h₁ hHp
  have hmin := anodyne_pullback_minimal Λ[n + 1, i].ι (.horn_ι i) (M.ι ≫ p) hm
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions, mem_trivialCofibrations_iff]
  refine ⟨modelCategoryQuillen.cofibration_of_mono _,
    (HomotopicalAlgebra.weakEquivalence_iff _).mpr ?_⟩
  apply (weakEquivalences _).of_precomp k _ hk
  rw [w]
  exact (weakEquivalences _).comp_mem _ _ (weakEquivalence_of_anodyneExtensions _ hmin) hj

/-- Reindexing a horn in the slice is pullback of that horn along the
projection from the corresponding simplex of the total space. -/
private theorem ssetPi_slice_horn (hp : Fibration p) {n : ℕ} (i : Fin (n + 2))
    (b : (Δ[n + 1] : SSet.{v}) ⟶ Y) :
    let j : Over.mk (Λ[n + 1, i].ι ≫ b) ⟶ Over.mk b := Over.homMk Λ[n + 1, i].ι rfl
    SSet.anodyneExtensions ((Over.pullback p).map j).left := by
  intro j
  let a := Λ[n + 1, i].ι ≫ b
  let f := ((Over.pullback p).map j).left
  have sq : IsPullback (pullback.fst a p) f Λ[n + 1, i].ι (pullback.fst b p) := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback b p).flip
    · have h : f ≫ pullback.snd b p = pullback.snd a p := pullback.lift_snd _ _ _
      rw [h]
      exact (IsPullback.of_hasPullback a p).flip
    · exact pullback.lift_fst _ _ _
  have : Fibration (pullback.fst b p) :=
    (fibration_iff _).mpr ((fibrations SSet).of_isPullback
      (IsPullback.of_hasPullback b p).flip (mem_fibrations p))
  have e : Arrow.mk f ≅ Arrow.mk (pullback.snd Λ[n + 1, i].ι (pullback.fst b p)) :=
    Arrow.isoMk sq.isoPullback (Iso.refl _) (by
      exact sq.isoPullback_hom_snd.trans (Category.comp_id f).symm)
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).mpr (ssetPi_horn_pullback i _)

/-- The dependent product along a Kan fibration preserves fibrations
between arbitrary objects of the slice. -/
theorem ssetPi_map_fibration {U V : Over X} (g : U ⟶ V)
    (hp : Fibration p) (hg : Fibration g.left) : Fibration ((ssetPi p).map g).left := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, k, hk⟩ := hi
  let l : Fin (n + 2) := ⟨k, hk⟩
  refine ⟨fun {a b} sq => ?_⟩
  let y := b ≫ ((ssetPi p).obj V).hom
  let j : Over.mk (Λ[n + 1, l].ι ≫ y) ⟶ Over.mk y := Over.homMk Λ[n + 1, l].ι rfl
  let t : Over.mk (Λ[n + 1, l].ι ≫ y) ⟶ (ssetPi p).obj U := Over.homMk a (by
    rw [← Over.w ((ssetPi p).map g)]
    exact sq.w_assoc _)
  let d : Over.mk y ⟶ (ssetPi p).obj V := Over.homMk b rfl
  have sq' : CommSq t j ((ssetPi p).map g) d :=
    ⟨Over.OverMorphism.ext sq.w⟩
  have : HasLiftingProperty ((Over.pullback p).map j).left g.left :=
    ssetPi_slice_horn p hp l y g.left (mem_fibrations g.left)
  have : HasLiftingProperty j ((ssetPi p).map g) :=
    ((ssetPiAdjunction p).hasLiftingProperty_iff j g).mp (HasLiftingProperty.over _ _)
  exact ⟨⟨{
    l := sq'.lift.left
    fac_left := congrArg (fun r => r.left) sq'.fac_left
    fac_right := congrArg (fun r => r.left) sq'.fac_right
  }⟩⟩

/-- In particular dependent products of Kan fibrations along a Kan fibration are Kan
fibrations. -/
theorem ssetPi_fibration (T : Over X) (hp : Fibration p) (hT : Fibration T.hom) :
    Fibration ((ssetPi p).obj T).hom := by
  let g : T ⟶ Over.mk (𝟙 X) := Over.homMk T.hom (Category.comp_id _)
  have : (ssetPi p).IsRightAdjoint := ⟨_, ⟨ssetPiAdjunction p⟩⟩
  let h := IsTerminal.isTerminalObj (ssetPi p) _ (Over.mkIdTerminal (X := X))
  let e := h.uniqueUpToIso Over.mkIdTerminal
  have w : e.hom.left = ((ssetPi p).obj (Over.mk (𝟙 X))).hom := by
    exact (Category.comp_id e.hom.left).symm.trans (Over.w e.hom)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Fibration ((ssetPi p).map g).left := ssetPi_map_fibration p g hp hT
  rw [← Over.w ((ssetPi p).map g), ← w]
  infer_instance

end SimplicialHoTT.ClanPresentation
