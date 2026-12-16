import SimplicialHoTT.Simplicial.Homotopy.WitnessFibration

/-!
# From reflexivity data to the comparison map

Suppose B is the simplicial object of frames, r : U ⟶ B is the identity
frame and d specifies the two inverse witnesses there. The trivial fibration
of witnesses splits with exactly that value on r. The splitting admits the
forgetful map itself as both inverses over the pair of codes.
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

/-- A compatible choice of witnesses on every frame, fixed on reflexivity. -/
def comparison (h : d.base = r) : B ⟶ space w := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  exact (show CommSq d.encode r (forget w) (𝟙 B) from
    ⟨by rw [encode_forget, h, Category.comp_id]⟩).lift

include h in
@[reassoc (attr := simp)] theorem comparison_forget :
    comparison w r d h ≫ forget w = 𝟙 B := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  unfold comparison
  exact CommSq.fac_right _

include h in
@[reassoc (attr := simp)] theorem comparison_refl :
    r ≫ comparison w r d h = d.encode := by
  have : HasLiftingProperty r (forget w) :=
    forget_rlp w r (MorphismProperty.monomorphisms.infer_property _)
  unfold comparison
  exact CommSq.fac_left _

include h in
theorem comparison_weak : WeakEquivalence (comparison w r d h) := by
  have := forget_weak w
  exact weakEquivalence_of_postcomp_of_fac (comparison_forget w r d h)

/-- The inverse is explicitly the map erasing the choices. The homotopy
between a fresh choice and the given one is vertical even over B. -/
def comparison_inverse (h : d.base = r) (b : B ⟶ C) :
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

/-- The identity witness map is weak whenever the identity frame is weak. -/
theorem encode_weak (d : InverseData w U) [WeakEquivalence d.base] :
    WeakEquivalence d.encode := by
  have := forget_weak w
  exact weakEquivalence_of_postcomp_of_fac (encode_forget d)

end InverseData
end SimplicialHoTT.Labelled
