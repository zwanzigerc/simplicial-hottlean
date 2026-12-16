import SimplicialHoTT.Univalence.ToEquiv

/-!
# The arrow of the interpreted comparison, before change of codomain

The generic term over paths gives a map into the actual total space of
the nested sum. Its image under the canonical isomorphism is toEquiv.
-/
noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
open Interpretation (codePairs first second)
universe v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : Operations.{v})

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

def comparison : M.pathCtx ⟶ M.U.ext M.interpretation.equivCode :=
  M.U.substCons M.endpoints _ M.toEquivTerm.val M.comparison_tp

theorem comparison_over :
    M.comparison.hom ≫ M.p M.interpretation.equivCode = M.codePaths.p :=
  congrArg (fun f => f.hom) (M.U.substCons_disp _ _ _ M.comparison_tp)

theorem comparison_var :
    M.comparison ≫ M.U.var M.interpretation.equivCode = M.toEquivTerm.val :=
  M.U.substCons_var ..

variable (W : WitnessSemantics M.D.ambient.tp)

private theorem apply_at {Γ Δ : Kan.{v}}
    (A B : M.Ty Γ) (σ : Δ ⟶ Γ) (A' B' : M.Ty Δ)
    (ha : σ ≫ A = A') (hb : σ ≫ B = B')
    (r : Δ ⟶ M.U.ext (M.equivCode A B)) (hr : r ≫ M.U.disp _ = σ)
    (t : M.Tm (M.equivCode A' B')) (ht : r ≫ M.U.var _ = t.val) :
    r.hom ≫ M.interpretation.toWitness W A B =
      (M.interpretation.compare W A' B' t).val := by
  subst A' B'
  exact M.interpretation.toWitness_apply W A B r σ hr t ht

/-- The comparison to the actual sum agrees after changing codomain to W. -/
theorem comparison_commutes :
    M.comparison.hom ≫ (M.interpretation.genericIso W).hom = M.toEquiv W :=
  M.apply_at W (first M) (second M) M.endpoints M.src M.tgt
    M.endpoints_first M.endpoints_second M.comparison (M.U.substCons_disp ..)
    M.toEquivTerm M.comparison_var

/-- Carry the full semantic inverse, including both homotopies, back to the
actual map whose codomain is the interpreted dependent sum. -/
def transfer :
    BiInverse M.codePaths.p W.pair (M.toEquiv W) ≃
      BiInverse M.codePaths.p (M.p M.interpretation.equivCode) M.comparison.hom :=
  (biInverseCongr (Iso.refl _) (M.interpretation.genericIso W)
    (Category.id_comp _) (M.interpretation.genericIso_over W)
    ((Category.id_comp _).trans (M.comparison_commutes W).symm)).symm

end SimplicialHoTT.Operations
