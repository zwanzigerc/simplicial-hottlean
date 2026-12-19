/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.InterpretedComparison

/-!
# The univalence criterion for the J comparison

A `Bridge` for `Operations` is a witness object `W` for its display: an object over the pairs of
codes that represents bi-inverse data naturally, whose map to the pairs of codes is a Kan
fibration and whose reflexivity is a weak equivalence. The criterion: a map from a good path
object of the codes to `W` over the pairs of codes that restricts on constant paths to the
reflexivity of `W` is a weak equivalence, by two out of three, and so has bi-inverse data over the
pairs of codes, by Whitehead's theorem over a base
(`Labelled.nonempty_biInverse_iff_weakEquivalence`). It applies to `toEquiv`, the map that
represents the interpreted `Identity.toEquiv₀₀`. Moving the resulting data along
`Interpretation.genericIso` gives univalence for the J-defined comparison: bi-inverse data for
`comparison`, the map from paths of codes into the total space of the interpreted type of
equivalences over the pairs of codes.

## Main definitions

* `Bridge`: a witness object for the display of `Operations`.
* `Bridge.witnessInverse`: bi-inverse data for `toEquiv`, chosen by the criterion.
* `Bridge.univalence`: bi-inverse data over the pairs of codes for the comparison map.

## Main results

* `Bridge.criterion`: a map from a good path object to `W` over the pairs of codes that restricts
  to the reflexivity of `W` has bi-inverse data.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

/-- A natural representation of bi-inverse data with weakly equivalent reflexivity, for the
display of `M`. -/
structure Bridge (M : Operations.{v}) where
  /-- The witness object over the pairs of codes, with its fibration and reflexivity. -/
  witnesses : WitnessSemantics M.D.ambient.tp

namespace Bridge
variable {M : Operations.{v}} (B : Bridge M)

/-- The univalence criterion: a map `j` from a good path object `P` of the codes to the witness
object over the pairs of codes whose restriction along `P.ι` is the reflexivity of the witness
object has bi-inverse data over the pairs of codes. -/
theorem criterion (P : PathObject M.D.ambient.Ty) [h : P.IsGood]
    (j : P.P ⟶ B.witnesses.W) (over : j ≫ B.witnesses.pair = P.p)
    (hRefl : P.ι ≫ j = B.witnesses.refl) :
    Nonempty (BiInverse P.p B.witnesses.pair j) := by
  have := h.fibration_p
  have := B.witnesses.fibration
  have := B.witnesses.weak
  exact (nonempty_biInverse_iff_weakEquivalence _ _ _ over).mpr
    (weakEquivalence_of_precomp_of_fac hRefl)

/-- The isomorphism of the total space of the interpreted type of equivalences over the pairs of
codes with the witness object (`Interpretation.genericIso`). -/
def equivIso : M.X M.interpretation.equivCode ≅ B.witnesses.W :=
  M.interpretation.genericIso B.witnesses

/-- The map from paths of codes to the witness object that represents the interpreted
`Identity.toEquiv₀₀` (`Operations.toEquiv`). -/
def toEquiv : M.codePaths.P ⟶ B.witnesses.W := M.toEquiv B.witnesses

theorem toEquiv_over : B.toEquiv ≫ B.witnesses.pair = M.codePaths.p :=
  M.toEquiv_over B.witnesses

theorem toEquiv_refl : M.codePaths.ι ≫ B.toEquiv = B.witnesses.refl :=
  M.toEquiv_refl B.witnesses

theorem commutes : M.comparison.hom ≫ B.equivIso.hom = B.toEquiv :=
  M.comparison_commutes B.witnesses

/-- Bi-inverse data over the pairs of codes for `toEquiv`, chosen by `criterion`. -/
def witnessInverse : BiInverse M.codePaths.p B.witnesses.pair B.toEquiv := by
  have := M.codePaths_good
  exact (B.criterion M.codePaths B.toEquiv B.toEquiv_over B.toEquiv_refl).some

/-- Univalence for the J-defined comparison: full data for the actual map into the interpreted sum
over the pair of codes. These are bi-inverse data over the pairs of codes, with both inverses and
both homotopies, for the map `comparison` from paths of codes to the total space of the
interpreted type of equivalences, moved from `witnessInverse` along `equivIso`. -/
def univalence : BiInverse M.codePaths.p (M.p M.interpretation.equivCode) M.comparison.hom :=
  M.transfer B.witnesses B.witnessInverse

end Bridge

end SimplicialHoTT
