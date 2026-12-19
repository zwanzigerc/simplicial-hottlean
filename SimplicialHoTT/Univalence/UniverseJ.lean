/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath
import Mathlib.AlgebraicTopology.ModelCategory.PathObject

/-!
# Path induction for a simplicial universe

Ordinary paths in a simplicial set `U` are vertical paths over the terminal
object. The minimum connection contracts a path onto its starting point
and fixes constant paths. A lift along this contraction by a normal cleavage that is stable
under substitution therefore computes strictly at reflexivity; `CodeEliminator` uses this for
identity elimination on paths of codes.

This module defines the simplicial set `P U` of paths in `U` with its endpoints and evaluation, the
path object it forms when `U` is a Kan complex, and the contraction. For a map `p : E ⟶ U` it also
defines the pullbacks of `p` along the source and the target maps: pairs of an element of `E` and a
path that starts, or ends, at its image in `U`.

## Main definitions

* `UniverseJ.P`: the simplicial set of paths in `U`, with `p₀`, `p₁` and `eval`.
* `UniverseJ.refl`: the inclusion of constant paths.
* `UniverseJ.pathObject`: the path object of a Kan complex `U` given by `P U`.
* `UniverseJ.contract`: the contraction of a path onto its starting point.
* `UniverseJ.X`, `UniverseJ.Y`: the pullbacks of a map `p : E ⟶ U` along the source and the
  target maps.

## Main results

* `UniverseJ.pathObject_veryGood`: for a Kan complex `U` the path object is very good.
* `UniverseJ.contract_zero`, `UniverseJ.contract_one`, `UniverseJ.contract_refl`: the contraction
  starts at the constant path at the source, ends at the given path, and fixes constant paths.
-/

noncomputable section
universe v
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet SimplicialHoTT.Labelled.RelativePath
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.UniverseJ

section Paths
variable (U : SSet.{v})

/-- The simplicial set of paths in `U`: the vertical paths over the terminal object. -/
abbrev P := Vertical.paths (terminal.from U)
/-- The source of a path. -/
abbrev p₀ : P U ⟶ U := source (terminal.from U) (𝟙 U)
/-- The target of a path. -/
abbrev p₁ : P U ⟶ U := target (terminal.from U) (𝟙 U)
/-- The evaluation of paths on the simplicial interval. -/
abbrev eval : P U ⊗ Δ[1] ⟶ U := trace (terminal.from U) (𝟙 U)

/-- The path represented by a homotopy. -/
def path {T : SSet.{v}} (H : T ⊗ Δ[1] ⟶ U) : T ⟶ P U :=
  Vertical.pack (terminal.from U) (A := terminal.from T) H (terminalIsTerminal.hom_ext _ _)

@[reassoc]
lemma path_eval {T : SSet.{v}} (H : T ⊗ Δ[1] ⟶ U) :
    path U H ▷ Δ[1] ≫ eval U = H := by
  unfold path Vertical.pack
  exact mk_trace

@[reassoc]
lemma path_p₀ {T : SSet.{v}} (H : T ⊗ Δ[1] ⟶ U) :
    path U H ≫ p₀ U = ι₀ ≫ H := by
  unfold path Vertical.pack
  exact mk_source

@[reassoc]
lemma path_p₁ {T : SSet.{v}} (H : T ⊗ Δ[1] ⟶ U) :
    path U H ≫ p₁ U = ι₁ ≫ H := by
  unfold path Vertical.pack
  exact mk_target

@[reassoc]
lemma zero_eval : ι₀ ≫ eval U = p₀ U :=
  (trace_zero _ _).trans (Category.comp_id _)

lemma path_ext {T : SSet.{v}} {a b : T ⟶ P U}
    (h : a ▷ Δ[1] ≫ eval U = b ▷ Δ[1] ≫ eval U) : a = b := by
  refine Labelled.RelativePath.ext ?_ h
  have e := congrArg (ι₀ ≫ ·) h
  rw [ι₀_comp_assoc, ι₀_comp_assoc, zero_eval] at e
  exact e

/-- The inclusion of constant paths. -/
def refl : U ⟶ P U := path U (fst U Δ[1])

@[reassoc (attr := simp)]
lemma refl_p₀ : refl U ≫ p₀ U = 𝟙 U := (path_p₀ _ _).trans (ι₀_fst _)

@[reassoc (attr := simp)]
lemma refl_p₁ : refl U ≫ p₁ U = 𝟙 U := (path_p₁ _ _).trans (ι₁_fst _)

@[reassoc (attr := simp)]
lemma refl_eval : refl U ▷ Δ[1] ≫ eval U = fst U Δ[1] := path_eval _ _

variable [IsFibrant U]

/-- The ordinary simplicial path object of a Kan complex. -/
def pathObject : PathObject U where
  P := P U
  p₀ := p₀ U
  p₁ := p₁ U
  ι := refl U
  ι_p₀ := refl_p₀ U
  ι_p₁ := refl_p₁ U
  weakEquivalence_ι := by
    have hs := source_rlp (terminal.from U) (𝟙 U)
    rw [← modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
      mem_trivialFibrations_iff] at hs
    have : WeakEquivalence (p₀ U) := hs.2
    exact weakEquivalence_of_postcomp_of_fac (refl_p₀ U)

instance pathObject_veryGood : (pathObject U).IsVeryGood where
  fibration_p := by
    change Fibration (prod.lift (p₀ U) (p₁ U))
    have h : prod.lift (p₀ U) (p₁ U) =
        Vertical.endpoints (terminal.from U) ≫ (prodIsoPullback U U).inv := by
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, prodIsoPullback_inv_fst, Vertical.endpoints_fst]
      · rw [prod.lift_snd, Category.assoc, prodIsoPullback_inv_snd, Vertical.endpoints_snd]
    rw [h]
    have := Vertical.endpoints_fibration (terminal.from U)
    infer_instance
  cofibration_ι := (modelCategoryQuillen.cofibration_iff _).mpr (mono_of_mono_fac (refl_p₀ U))

lemma fibrant_P : IsFibrant (P U) :=
  inferInstanceAs (IsFibrant (pathObject U).P)

end Paths

section Contraction

/-- On a double cylinder take the minimum of the two interval coordinates. -/
private def shorten (T : SSet.{v}) : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ T ⊗ Δ[1] where
  app _ := ↾fun z => (z.1.1, stdSimplex.objMk
    ((stdSimplex.objEquiv z.1.2).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom))
  naturality _ _ _ := rfl

private lemma shorten_zero (T : SSet.{v}) :
    (ι₀ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1] ≫ shorten T = fst T Δ[1] ≫ ι₀ := by
  rfl

private lemma shorten_one (T : SSet.{v}) :
    (ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1] ≫ shorten T = 𝟙 (T ⊗ Δ[1]) := by
  ext n x
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    exact top_inf_eq (α := Fin 2) _

private lemma shorten_zero_right (T : SSet.{v}) :
    ι₀ ≫ shorten T = fst T Δ[1] ≫ ι₀ := by
  ext n x
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    exact inf_bot_eq (α := Fin 2) _

private lemma shorten_one_right (T : SSet.{v}) :
    ι₁ ≫ shorten T = 𝟙 (T ⊗ Δ[1]) := by
  ext n x
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    exact inf_top_eq (α := Fin 2) _

@[reassoc]
private lemma shorten_natural {T D : SSet.{v}} (u : D ⟶ T) :
    (u ▷ Δ[1]) ▷ Δ[1] ≫ shorten T = shorten D ≫ u ▷ Δ[1] := rfl

private lemma shorten_fst (T : SSet.{v}) :
    shorten T ≫ fst T Δ[1] = fst _ Δ[1] ≫ fst T Δ[1] := rfl

variable (U : SSet.{v})

/-- At time `s`, a path `z` becomes the path `t ↦ z (min s t)`. -/
def contract : P U ⊗ Δ[1] ⟶ P U := path U (shorten (P U) ≫ eval U)

@[reassoc]
lemma contract_zero : ι₀ ≫ contract U = p₀ U ≫ refl U := by
  apply path_ext
  rw [comp_whiskerRight_assoc, contract, path_eval, ← Category.assoc, shorten_zero,
    Category.assoc, zero_eval, comp_whiskerRight_assoc, refl_eval, whiskerRight_fst]

@[reassoc]
lemma contract_one : ι₁ ≫ contract U = 𝟙 (P U) := by
  apply path_ext
  rw [comp_whiskerRight_assoc, contract, path_eval, ← Category.assoc, shorten_one,
    id_whiskerRight]

@[reassoc]
lemma contract_refl : refl U ▷ Δ[1] ≫ contract U = fst U Δ[1] ≫ refl U := by
  apply path_ext
  rw [comp_whiskerRight_assoc, contract, path_eval, shorten_natural_assoc, refl_eval,
    shorten_fst, comp_whiskerRight_assoc, refl_eval, whiskerRight_fst]

@[reassoc]
lemma contract_p₀ : contract U ≫ p₀ U = fst (P U) Δ[1] ≫ p₀ U := by
  rw [contract, path_p₀, ← Category.assoc, shorten_zero_right, Category.assoc, zero_eval]

@[reassoc]
lemma contract_p₁ : contract U ≫ p₁ U = eval U := by
  rw [contract, path_p₁, ← Category.assoc, shorten_one_right, Category.id_comp]

end Contraction

section Transport
variable {U E : SSet.{v}} (p : E ⟶ U)

/-- Elements of the source family over a path of codes: pairs of a path and an element of `E`
over its source. -/
abbrev X := pullback p (p₀ U)
/-- Elements of the target family over a path of codes: pairs of a path and an element of `E`
over its target. -/
abbrev Y := pullback p (p₁ U)

/-- An element of `E` with the constant path at its code, as an element over the source. -/
def reflX : E ⟶ X p := pullback.lift (𝟙 E) (p ≫ refl U) (by simp)
/-- An element of `E` with the constant path at its code, as an element over the target. -/
def reflY : E ⟶ Y p := pullback.lift (𝟙 E) (p ≫ refl U) (by simp)

@[reassoc (attr := simp)]
lemma reflX_fst : reflX p ≫ pullback.fst p (p₀ U) = 𝟙 E := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
lemma reflX_snd : reflX p ≫ pullback.snd p (p₀ U) = p ≫ refl U := pullback.lift_snd _ _ _
@[reassoc (attr := simp)]
lemma reflY_fst : reflY p ≫ pullback.fst p (p₁ U) = 𝟙 E := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
lemma reflY_snd : reflY p ≫ pullback.snd p (p₁ U) = p ≫ refl U := pullback.lift_snd _ _ _

end Transport

end SimplicialHoTT.UniverseJ
