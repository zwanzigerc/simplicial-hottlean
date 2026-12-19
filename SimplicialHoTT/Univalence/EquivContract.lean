/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.WitnessFibre

/-!
# Verification of the interpreted comparison

Two consequences of a `Bridge` for operations `M`, that is, of an object representing
bi-inverse data over pairs of codes whose pair map is a Kan fibration and whose reflexivity is a
weak equivalence. The interpreted code of the type of equivalences classifies the witness object
(`Bridge.classifies`). The comparison map defined by identity elimination, from the path object
of the simplicial set of codes to the total space of the interpreted type of equivalences, is a
weak equivalence (`Bridge.comparison_weak`).

## Main results

* `Bridge.classifies`: the pair map of the witness object is the pullback of the display of the
  ambient universe along the interpreted code of equivalences.
* `Bridge.comparison_weak`: the interpreted comparison is a weak equivalence.
-/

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

end SimplicialHoTT
