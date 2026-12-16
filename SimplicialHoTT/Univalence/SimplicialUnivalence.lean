import SimplicialHoTT.Univalence.InterpretedComparison

/-! # The univalence criterion for the J comparison -/
noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

/-- A natural representation of bi-inverse data with weakly equivalent reflexivity. -/
structure Bridge (M : Operations.{v}) where
  witnesses : WitnessSemantics M.D.ambient.tp

namespace Bridge
variable {M : Operations.{v}} (B : Bridge M)

theorem criterion (P : PathObject M.D.ambient.Ty) [h : P.IsGood]
    (j : P.P ⟶ B.witnesses.W) (over : j ≫ B.witnesses.pair = P.p)
    (hRefl : P.ι ≫ j = B.witnesses.refl) :
    Nonempty (BiInverse P.p B.witnesses.pair j) := by
  have := h.fibration_p
  have := B.witnesses.fibration
  have := B.witnesses.weak
  exact (nonempty_biInverse_iff_weakEquivalence _ _ _ over).mpr
    (weakEquivalence_of_precomp_of_fac hRefl)

def equivIso : M.X M.interpretation.equivCode ≅ B.witnesses.W :=
  M.interpretation.genericIso B.witnesses

def toEquiv : M.codePaths.P ⟶ B.witnesses.W := M.toEquiv B.witnesses

theorem toEquiv_over : B.toEquiv ≫ B.witnesses.pair = M.codePaths.p :=
  M.toEquiv_over B.witnesses

theorem toEquiv_refl : M.codePaths.ι ≫ B.toEquiv = B.witnesses.refl :=
  M.toEquiv_refl B.witnesses

theorem commutes : M.comparison.hom ≫ B.equivIso.hom = B.toEquiv :=
  M.comparison_commutes B.witnesses

def witnessInverse : BiInverse M.codePaths.p B.witnesses.pair B.toEquiv := by
  have := M.codePaths_good
  exact (B.criterion M.codePaths B.toEquiv B.toEquiv_over B.toEquiv_refl).some


/-- Full data for the actual map into the interpreted sum over the pair of codes. -/
def univalence : BiInverse M.codePaths.p (M.p M.interpretation.equivCode) M.comparison.hom :=
  M.transfer B.witnesses B.witnessInverse

end Bridge

end SimplicialHoTT
