/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.ToEquiv

/-!
# The arrow of the interpreted comparison, before change of codomain

The generic term over paths gives a map into the actual total space of
the nested sum. Its image under the canonical isomorphism is `toEquiv`.

In detail, the interpreted pair `toEquivTerm` over the context of paths of codes is a term of the
interpreted type `Σ f, isEquiv₀₀ f` of equivalences from the source to the target of the path.
With the pair of endpoints it forms the substitution `comparison` from the context of paths into
the context extension of the pairs of codes by the interpreted type of equivalences
`Interpretation.equivCode`, the total space of the nested Σ-type. Followed by the isomorphism
`Interpretation.genericIso'` with a witness object `W` whose map to the pairs of codes is a Kan
fibration, it is `toEquiv'` (`comparison_commutes'`). On constant paths it is therefore the
reflexivity of `W` (`comparison_genericIso'_refl`). For the witness object of a
`WitnessSemantics`, bi-inverse data for `toEquiv` give bi-inverse data for `comparison`
(`transfer`).

## Main definitions

* `Operations.endpoints`: the pair of endpoints of a path of codes.
* `Operations.comparison`: the map from paths of codes to the total space of the interpreted type
  of equivalences over the pairs of codes.
* `Operations.transfer`: bi-inverse data for `toEquiv` correspond to bi-inverse data for
  `comparison`.

## Main results

* `Operations.comparison_commutes'`, `Operations.comparison_commutes`: followed by
  `Interpretation.genericIso'`, the comparison is `toEquiv'`.
* `Operations.comparison_genericIso'_refl`: on constant paths, the comparison followed by
  `Interpretation.genericIso'` is the reflexivity of the witness object.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
open Interpretation (codePairs first second)
universe v
variable (M : Operations.{v})

/-- The pair of endpoints of a path of codes, as a map from the context of paths to the context of
pairs of codes. -/
def endpoints : M.pathCtx ⟶ codePairs M := ObjectProperty.homMk M.codePaths.p

lemma endpoints_first : M.endpoints ≫ first M = M.src :=
  ObjectProperty.hom_ext _ (prod.lift_fst ..)
lemma endpoints_second : M.endpoints ≫ second M = M.tgt :=
  ObjectProperty.hom_ext _ (prod.lift_snd ..)

lemma comparison_tp :
    M.toEquivTerm.val ≫ M.U.tp = M.endpoints ≫ M.interpretation.equivCode := by
  refine M.toEquivTerm.property.trans ?_
  change M.equivCode M.src M.tgt = M.endpoints ≫ M.equivCode (first M) (second M)
  rw [← M.equivCode_subst, M.endpoints_first, M.endpoints_second]

/-- The comparison map: the pair of endpoints of a path of codes, extended by the interpreted pair
`toEquivTerm`, as a map into the context extension of the pairs of codes by the interpreted type
of equivalences. -/
def comparison : M.pathCtx ⟶ M.U.ext M.interpretation.equivCode :=
  M.U.substCons M.endpoints _ M.toEquivTerm.val M.comparison_tp

theorem comparison_over :
    M.comparison.hom ≫ M.p M.interpretation.equivCode = M.codePaths.p :=
  congrArg (fun f => f.hom) (M.U.substCons_disp _ _ _ M.comparison_tp)

theorem comparison_var :
    M.comparison ≫ M.U.var M.interpretation.equivCode = M.toEquivTerm.val :=
  M.U.substCons_var ..

section WitnessObject

variable (W : WitnessObject M.D.ambient.tp)

private theorem apply_at' {Γ Δ : Kan.{v}}
    (A B : M.Ty Γ) (σ : Δ ⟶ Γ) (A' B' : M.Ty Δ)
    (ha : σ ≫ A = A') (hb : σ ≫ B = B')
    (r : Δ ⟶ M.U.ext (M.equivCode A B)) (hr : r ≫ M.U.disp _ = σ)
    (t : M.Tm (M.equivCode A' B')) (ht : r ≫ M.U.var _ = t.val) :
    r.hom ≫ M.interpretation.toWitness' W A B =
      (M.interpretation.compare' W A' B' t).val := by
  subst A' B'
  exact M.interpretation.toWitness'_apply W A B r σ hr t ht

variable [Fibration W.pair]

/-- The comparison to the actual sum agrees after changing codomain to `W`. -/
theorem comparison_commutes' :
    M.comparison.hom ≫ (M.interpretation.genericIso' W).hom = M.toEquiv' W :=
  M.apply_at' W (first M) (second M) M.endpoints M.src M.tgt
    M.endpoints_first M.endpoints_second M.comparison (M.U.substCons_disp ..)
    M.toEquivTerm M.comparison_var

/-- On constant paths, the comparison followed by the isomorphism `Interpretation.genericIso'`
with `W` is the reflexivity of `W`. -/
theorem comparison_genericIso'_refl :
    M.codePaths.ι ≫ M.comparison.hom ≫ (M.interpretation.genericIso' W).hom = W.refl :=
  (congrArg (M.codePaths.ι ≫ ·) (M.comparison_commutes' W)).trans (M.toEquiv'_refl W)

end WitnessObject

variable (W : WitnessSemantics M.D.ambient.tp)

private theorem apply_at {Γ Δ : Kan.{v}}
    (A B : M.Ty Γ) (σ : Δ ⟶ Γ) (A' B' : M.Ty Δ)
    (ha : σ ≫ A = A') (hb : σ ≫ B = B')
    (r : Δ ⟶ M.U.ext (M.equivCode A B)) (hr : r ≫ M.U.disp _ = σ)
    (t : M.Tm (M.equivCode A' B')) (ht : r ≫ M.U.var _ = t.val) :
    r.hom ≫ M.interpretation.toWitness W A B =
      (M.interpretation.compare W A' B' t).val :=
  M.apply_at' W.toWitnessObject A B σ A' B' ha hb r hr t ht

/-- The comparison to the actual sum agrees after changing codomain to `W`. -/
theorem comparison_commutes :
    M.comparison.hom ≫ (M.interpretation.genericIso W).hom = M.toEquiv W :=
  haveI := W.fibration
  M.comparison_commutes' W.toWitnessObject

/-- Carry the full semantic inverse, including both homotopies, back to the
actual map whose codomain is the interpreted dependent sum. -/
def transfer :
    BiInverse M.codePaths.p W.pair (M.toEquiv W) ≃
      BiInverse M.codePaths.p (M.p M.interpretation.equivCode) M.comparison.hom :=
  (biInverseCongr (Iso.refl _) (M.interpretation.genericIso W)
    (Category.id_comp _) (M.interpretation.genericIso_over W)
    ((Category.id_comp _).trans (M.comparison_commutes W).symm)).symm

end SimplicialHoTT.Operations
