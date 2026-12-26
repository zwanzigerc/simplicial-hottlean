/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Univalence.PairFibration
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

The criterion does not depend on the choice of the witness object among those whose map to the
pairs of codes is a Kan fibration. Each of them is isomorphic to the total space of the
interpreted type of equivalences over the pairs of codes (`Interpretation.genericIso'`), and the
isomorphism carries the restriction of `comparison` to constant paths to the reflexivity of the
witness object (`Operations.comparison_genericIso'_refl`). So the reflexivity of any such witness
object is a weak equivalence if and only if `comparison` is
(`Operations.weakEquivalence_refl_iff_comparison`), and the reflexivity of one is a weak
equivalence if and only if that of another is (`Operations.weakEquivalence_refl_iff`). Given one
bridge, every such witness object is the witness object of a bridge (`Bridge.ofFibrant`).

The criterion is also necessary for its conclusion. The witness object `WitnessObject.ofDisplay`
of the display maps to the pairs of codes by a Kan fibration (`WitnessObject.pair_fibration`), and
if `comparison` has bi-inverse data, it is a weak equivalence, so the reflexivity of this witness
object is one too. Hence the operations have a bridge if and only if `comparison` has bi-inverse
data over the pairs of codes (`Operations.nonempty_bridge_iff`).

## Main definitions

* `Bridge`: a witness object for the display of `Operations`.
* `Bridge.witnessInverse`: bi-inverse data for `toEquiv`, chosen by the criterion.
* `Bridge.univalence`: bi-inverse data over the pairs of codes for the comparison map.
* `Bridge.ofFibrant`: given a bridge, the bridge with any witness object whose map to the pairs of
  codes is a Kan fibration.

## Main results

* `Bridge.criterion`: a map from a good path object to `W` over the pairs of codes that restricts
  to the reflexivity of `W` has bi-inverse data.
* `Operations.weakEquivalence_refl_iff_comparison`: for a witness object whose map to the pairs of
  codes is a Kan fibration, the reflexivity is a weak equivalence if and only if the comparison is.
* `Operations.weakEquivalence_refl_iff`: for two witness objects whose maps to the pairs of codes
  are Kan fibrations, the reflexivity of one is a weak equivalence if and only if the reflexivity
  of the other is.
* `Bridge.weakEquivalence_refl`: given a bridge, the reflexivity of every witness object whose map
  to the pairs of codes is a Kan fibration is a weak equivalence.
* `Operations.nonempty_bridge_iff`: the operations have a bridge if and only if the comparison has
  bi-inverse data over the pairs of codes.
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

/-- For a witness object of the display of `M` whose map to the pairs of codes is a Kan fibration,
the reflexivity is a weak equivalence if and only if the comparison is. The reflexivity is the
inclusion of constant paths, which is a weak equivalence, followed by the comparison and an
isomorphism (`Operations.comparison_genericIso'_refl`). -/
theorem Operations.weakEquivalence_refl_iff_comparison (M : Operations.{v})
    (W : WitnessObject M.D.ambient.tp) [Fibration W.pair] :
    WeakEquivalence W.refl ↔ WeakEquivalence M.comparison.hom := by
  rw [← M.comparison_genericIso'_refl W]
  exact (weakEquivalence_precomp_iff M.codePaths.ι _).trans (weakEquivalence_postcomp_iff _ _)

/-- For two witness objects of the display of `M` whose maps to the pairs of codes are Kan
fibrations, the reflexivity of one is a weak equivalence if and only if the reflexivity of the
other is: both are equivalent to the comparison being a weak equivalence
(`Operations.weakEquivalence_refl_iff_comparison`). -/
theorem Operations.weakEquivalence_refl_iff (M : Operations.{v})
    (W₁ W₂ : WitnessObject M.D.ambient.tp) [Fibration W₁.pair] [Fibration W₂.pair] :
    WeakEquivalence W₁.refl ↔ WeakEquivalence W₂.refl :=
  (M.weakEquivalence_refl_iff_comparison W₁).trans (M.weakEquivalence_refl_iff_comparison W₂).symm

namespace Bridge
variable {M : Operations.{v}} (B : Bridge M)

include B in
/-- Given a bridge, the reflexivity of every witness object of the display whose map to the pairs
of codes is a Kan fibration is a weak equivalence (`Operations.weakEquivalence_refl_iff`). -/
theorem weakEquivalence_refl (W : WitnessObject M.D.ambient.tp) [Fibration W.pair] :
    WeakEquivalence W.refl := by
  have := B.witnesses.fibration
  exact (M.weakEquivalence_refl_iff B.witnesses.toWitnessObject W).mp B.witnesses.weak

/-- Given a bridge, the bridge whose witness object is `W`, for any witness object `W` of the
display whose map to the pairs of codes is a Kan fibration. Its reflexivity is a weak equivalence
by `weakEquivalence_refl`. -/
def ofFibrant (W : WitnessObject M.D.ambient.tp) [Fibration W.pair] : Bridge M where
  witnesses :=
    { toWitnessObject := W
      fibration := inferInstance
      weak := B.weakEquivalence_refl W }

@[simp]
theorem ofFibrant_toWitnessObject (W : WitnessObject M.D.ambient.tp) [Fibration W.pair] :
    (B.ofFibrant W).witnesses.toWitnessObject = W :=
  rfl

end Bridge

/-- The univalence criterion is necessary and sufficient for its conclusion: `M` has a bridge if and
only if the comparison has bi-inverse data over the pairs of codes. A bridge gives the data by
`Bridge.univalence`. Conversely, the data make the comparison a weak equivalence, so the witness
object `WitnessObject.ofDisplay` of the display, whose map to the pairs of codes is a Kan fibration
(`WitnessObject.pair_fibration`), is the witness object of a bridge. -/
theorem Operations.nonempty_bridge_iff (M : Operations.{v}) :
    Nonempty (Bridge M) ↔
      Nonempty (BiInverse M.codePaths.p (M.p M.interpretation.equivCode) M.comparison.hom) := by
  refine ⟨fun ⟨B⟩ ↦ ⟨B.univalence⟩, fun ⟨ua⟩ ↦ ?_⟩
  have : Fibration M.D.ambient.tp := M.D.fib
  have : Fibration M.codePaths.p := M.codePaths_good.fibration_p
  have : Fibration (M.p M.interpretation.equivCode) :=
    (fibration_iff _).mpr (kan.baseChange (M.square _) ((fibration_iff _).mp M.D.fib))
  have h : Fibration (WitnessObject.ofDisplay M.D.ambient.tp).pair :=
    WitnessObject.pair_fibration _
  exact ⟨⟨{ toWitnessObject := .ofDisplay M.D.ambient.tp
            fibration := h
            weak := (M.weakEquivalence_refl_iff_comparison _).mpr ua.weakEquivalence }⟩⟩

end SimplicialHoTT
