/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge
import SimplicialHoTTTest.DefEq
import SimplicialHoTTTest.StandardAxioms

/-!
# The structured sequence of a tower of Kan levels at the classifiers

Tests for the constructions of the bridge over fibrant displays and towers of Kan levels:
`displayLevel`, `towerSequence` with its Π, Σ and identity instances (`Bridge.Tower`), the
comparison of polynomials `displayPolynomialIso` (`Bridge.Polynomial`) and the soundness of the
empty signature `towerSequence.core_sound` (`Bridge.Interpretation`). For classifiers they are
taken at the fibrant display `D.toFibrantDisplay` of a classifier `D`, and at the truncations of
the tower `K.kanUniverseTower D` of a family `D` of classifiers at the cutoffs `K`. The bridge
defines `level D`, and `sequence K D n` with its instances, directly. It obtains the comparison of
polynomials and the soundness of the empty signature for classifiers from the general ones.

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that the
general construction at such a display or tower is definitionally the construction for classifiers.
Each `check_corollary` states the statement of a theorem for classifiers, proved by the general
theorem at such a display or tower. The sections:

1. One classifier: its structured universe, and the comparison of the two polynomial functors.
2. A family of classifiers at a sequence of cutoffs: the structured sequence of its tower, with
   its Π, Σ and identity instances and its embeddings, and the soundness of the empty signature.
3. Instance selection on `sequence K D n`, with the instances of the towers in scope.
4. The axioms of the theorems stated here.
-/

open CategoryTheory SimplicialHoTT SimplicialHoTT.ClanPresentation SimplicialHoTT.PR178
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SimplicialHoTTTest.PR178

universe v

/-! ## 1. One classifier -/

section
variable {κ : Cardinal.{v}} (D : Classifier κ) (X : Kan.{v})

check_defeq level_eq : displayLevel D.toFibrantDisplay ≟ level D
check_defeq encode_eq : DisplayPolynomial.encode D.toFibrantDisplay X ≟ Polynomial.encode D X
check_defeq decode_eq : DisplayPolynomial.decode D.toFibrantDisplay X ≟ Polynomial.decode D X
check_defeq iso_eq : DisplayPolynomial.iso D.toFibrantDisplay X ≟ Polynomial.iso D X
check_defeq polynomialIso_eq : displayPolynomialIso D.toFibrantDisplay ≟ polynomialIso D
check_corollary polynomialIso_mk_eq : @polynomialIso_mk κ D :=
  @displayPolynomialIso_mk D.toFibrantDisplay

end

/-! ## 2. A family of classifiers at a sequence of cutoffs -/

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (n : ℕ)

check_defeq sequence_eq : towerSequence ((K.kanUniverseTower D).truncate n) ≟ sequence K D n
check_defeq piSeq_eq : towerSequence.piSeq ((K.kanUniverseTower D).truncate n) ≟ piSeq K D n
check_defeq sigSeq_eq : towerSequence.sigSeq ((K.kanUniverseTower D).truncate n) ≟ sigSeq K D n
check_defeq idSeq_eq : towerSequence.idSeq ((K.kanUniverseTower D).truncate n) ≟ idSeq K D n
check_corollary forget_eq : forget_sequence K D n :=
  towerSequence.forget ((K.kanUniverseTower D).truncate n)
check_corollary same_level_eq : @same_level K D n := fun {_ _} h h' =>
  towerSequence.same_level (K.kanUniverseTower D) h h'
check_corollary forget_step_eq : forget_step K D n :=
  towerSequence.forget_step ((K.kanUniverseTower D).truncate n)
check_corollary forget_embedding_eq : forget_embedding K D n := fun i j ij jn =>
  (towerSequence.forget_embedding ((K.kanUniverseTower D).truncate n) i j ij
    (Nat.lt_succ_of_le jn)).trans ((K.tower D).truncate_hom ij jn)
check_corollary coherent_eq : coherent K D n :=
  towerSequence.coherent ((K.kanUniverseTower D).truncate n)
check_corollary core_sound_eq : Generic.core_sound K D := fun χ n =>
  towerSequence.core_sound ((K.kanUniverseTower D).truncate n) χ

end

/-! ## 3. Instance selection on the sequence of a family of classifiers

The instances `towerSequence.piSeq`, `towerSequence.sigSeq` and `towerSequence.idSeq` of the towers
are in scope, and `sequence K D n` is definitionally the sequence of a tower (`sequence_eq`). The
instances found for `sequence K D n` are its own, printed here with their full names, so that
statements elaborated over it mention these instances and not those of a tower. -/

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (n : ℕ)

/-- info: SimplicialHoTT.PR178.piSeq K D n -/
#guard_msgs in
set_option pp.fullNames true in
#synth (sequence K D n).PiSeq

/-- info: SimplicialHoTT.PR178.sigSeq K D n -/
#guard_msgs in
set_option pp.fullNames true in
#synth (sequence K D n).SigSeq

/-- info: SimplicialHoTT.PR178.idSeq K D n -/
#guard_msgs in
set_option pp.fullNames true in
#synth (sequence K D n).IdSeq

end

/-! ## 4. Axioms -/

assert_standard_axioms
  level_eq encode_eq decode_eq iso_eq polynomialIso_eq polynomialIso_mk_eq
  sequence_eq piSeq_eq sigSeq_eq idSeq_eq
  forget_eq same_level_eq forget_step_eq forget_embedding_eq coherent_eq core_sound_eq

end SimplicialHoTTTest.PR178

end
