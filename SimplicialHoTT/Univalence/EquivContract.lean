import SimplicialHoTT.Univalence.WitnessFibre

/-! # Verification of the interpreted comparison -/
noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
namespace Bridge
variable {M : Operations.{v}} (B : Bridge M)

theorem classifies :
    IsPullback (B.equivIso.inv ≫ M.x M.interpretation.equivCode) B.witnesses.pair
      M.D.ambient.tp M.interpretation.equivCode.hom :=
  M.interpretation.classify_witness B.witnesses

include B in
theorem comparison_weak : WeakEquivalence M.comparison.hom := by
  have : Fibration M.codePaths.p := M.codePaths_good.fibration_p
  have : Fibration (M.p M.interpretation.equivCode) :=
    (fibration_iff _).mpr (kan.baseChange (M.square _) ((fibration_iff _).mp M.D.fib))
  exact B.univalence.weakEquivalence

end Bridge

#print axioms Operations.readIsEquiv
#print axioms Operations.readEquiv
#print axioms Operations.read_identityPair
#print axioms Operations.toEquiv_decode
#print axioms Operations.toEquiv_refl
#print axioms Operations.comparison_commutes
#print axioms Bridge.isEquivFibre
#print axioms Bridge.classifies
#print axioms Bridge.comparison_weak

end SimplicialHoTT
