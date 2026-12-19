/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.WitnessFibration

/-!
# From reflexivity data to the comparison map

Let `f` be a weak equivalence over `B` between Kan fibrations `p` and `q`, so that the projection
`InverseData.forget w` from the simplicial set of inverse data to `B` is a trivial fibration
(`SimplicialHoTT.Simplicial.Homotopy.WitnessFibration`). Let `r : U ⟶ B` be a monomorphism and
`d` inverse data over `r`. The results hold for any such `B`, `r` and `d`; the motivating case
is the following. Suppose `B` is the simplicial object of frames, `r : U ⟶ B` is the identity
frame and `d` specifies the two inverse witnesses there. The trivial fibration of witnesses
splits with exactly that value on `r`: `InverseData.comparison` is a section of `forget w` whose
restriction along `r` is the classifying map of `d`. The splitting admits the forgetful map
itself as both inverses over the pair of codes: over any `b : B ⟶ C`, `forget w` serves as both
inverses of the comparison (`InverseData.comparisonInverse`).

## Main definitions

* `InverseData.comparison`: a section of `forget w` that extends the classifying map of `d`.
* `InverseData.comparisonInverse`: bi-inverse data for the comparison over any `b : B ⟶ C`, with
  `forget w` as both inverses.

## Main results

* `InverseData.comparison_forget`, `InverseData.comparison_refl`: the comparison is a section of
  `forget w`, and its restriction along `r` is the classifying map of `d`.
* `InverseData.comparison_weak`: the comparison is a weak equivalence.
* `InverseData.encode_weak`: the classifying map of inverse data is a weak equivalence whenever
  their parameter is.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

namespace InverseData

variable (w : f ≫ q = p) [Fibration p] [Fibration q] [WeakEquivalence f]
    {U C : SSet.{u}} (r : U ⟶ B) [Mono r] (d : InverseData w U) (h : d.base = r)

/-- A compatible choice of witnesses on every frame, fixed on reflexivity. For a weak equivalence
`f` between Kan fibrations, a monomorphism `r` and inverse data `d` with parameter `r`, this is a
section of `forget w`, obtained by lifting against `r`, whose restriction along `r` is the
classifying map of `d`. -/
def comparison (h : d.base = r) : B ⟶ space w := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  exact (show CommSq d.encode r (forget w) (𝟙 B) from
    ⟨by rw [encode_forget, h, Category.comp_id]⟩).lift

include h in
/-- The comparison is a section of `forget w`. -/
@[reassoc (attr := simp)] theorem comparison_forget :
    comparison w r d h ≫ forget w = 𝟙 B := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  unfold comparison
  exact CommSq.fac_right _

include h in
/-- The restriction of the comparison along `r` is the classifying map of `d`. -/
@[reassoc (attr := simp)] theorem comparison_refl :
    r ≫ comparison w r d h = d.encode := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  unfold comparison
  exact CommSq.fac_left _

include h in
/-- The comparison is a weak equivalence, as a section of the weak equivalence `forget w`. -/
theorem comparison_weak : WeakEquivalence (comparison w r d h) := by
  have := forget_weak w
  exact weakEquivalence_of_postcomp_of_fac (comparison_forget w r d h)

/-- Over any `b : B ⟶ C`, the comparison has bi-inverse data with `forget w` as both inverses.
The inverse is explicitly the map erasing the choices. The first homotopy is constant; the
second, between a fresh choice and the given one, is vertical even over `B`. -/
def comparisonInverse (h : d.base = r) (b : B ⟶ C) :
    BiInverse b (forget w ≫ b) (comparison w r d h) := by
  let j := comparison w r d h
  have e : j ≫ forget w = 𝟙 _ := comparison_forget w r d h
  have over : j ≫ forget w ≫ b = b := by rw [← Category.assoc, e, Category.id_comp]
  have comm : (forget w ≫ j) ≫ forget w = 𝟙 _ ≫ forget w := by
    rw [Category.assoc, e, Category.comp_id, Category.id_comp]
  let fill := SSet.exists_homotopy_of_rlp_monomorphisms
    (forget_rlp w) (forget w ≫ j) (𝟙 _) comm
  refine ⟨over, forget w, rfl, ⟨.mk' (fst B Δ[1]) ?_ ?_, rfl⟩,
    forget w, rfl, ⟨fill.choose, ?_⟩⟩
  · rw [SSet.ι₀_fst]
    exact e.symm
  · exact SSet.ι₁_fst B
  · rw [← Category.assoc, fill.choose_spec]
    simp [Category.assoc, e]

/-- The identity witness map is weak whenever the identity frame is weak: for a weak equivalence
`f` between Kan fibrations and inverse data `d` over `U`, the classifying map `d.encode` is a
weak equivalence whenever the parameter `d.base` is. -/
theorem encode_weak (d : InverseData w U) [WeakEquivalence d.base] :
    WeakEquivalence d.encode := by
  have := forget_weak w
  exact weakEquivalence_of_postcomp_of_fac (encode_forget d)

end InverseData
end SimplicialHoTT.Labelled
