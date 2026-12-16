module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen

/-!
# Frames and bi-inverses in a simplicial slice

A frame is witnessed by one map with both inverse homotopies. The definition of
`isEquiv` in HoTTLean allows a separate map for each homotopy. For Kan fibrations
over a common base, the two types of witnesses have the same inhabitation
predicate. This does not identify the spaces of witnesses.

The horn argument in `SliceHomotopy.between` adapts the argument for
`SSet.trivial_minimal_fibration_over_stdSimplex` from Google DeepMind's PaperLib,
`CategoryTheory/HigherToposAlgebra/ModelEquivalence/MinimalTrivialization.lean`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled

variable {X Y Z B : SSet.{u}}

/-- A simplicial homotopy whose projection to the base is constant in time. -/
structure SliceHomotopy (p : X ⟶ B) (q : Y ⟶ B) (f g : X ⟶ Y) where
  homotopy : SSet.Homotopy f g
  over : homotopy.h ≫ q = fst X Δ[1] ≫ p

namespace SliceHomotopy

variable {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B} {f g k : X ⟶ Y}

/-- Precomposition by a map over the base. -/
noncomputable def precomp (H : SliceHomotopy p q f g) (e : Z ⟶ X) (he : e ≫ p = r) :
    SliceHomotopy r q (e ≫ f) (e ≫ g) where
  homotopy := H.homotopy.precomp e
  over := by rw [Homotopy.precomp_h, Category.assoc, H.over, whiskerRight_fst_assoc, he]

/-- Postcomposition by a map over the base. -/
noncomputable def postcomp (H : SliceHomotopy p q f g) (e : Y ⟶ Z) (he : e ≫ r = q) :
    SliceHomotopy p r (f ≫ e) (g ≫ e) where
  homotopy := H.homotopy.postcomp e
  over := by rw [Homotopy.postcomp_h, Category.assoc, he, H.over]

/-- Two homotopies with the same source determine a homotopy between their targets.
Fill the outer horn over the constant simplex in the base. -/
noncomputable def between [Fibration q] (H : SliceHomotopy p q f g)
    (K : SliceHomotopy p q f k) : SliceHomotopy p q g k := by
  have po : IsPushout (X ◁ stdSimplex.δ (1 : Fin 2)) (X ◁ stdSimplex.δ (1 : Fin 2))
      (X ◁ horn₂₀.ι₀₁) (X ◁ horn₂₀.ι₀₂) := horn₂₀.isPushout.map (tensorLeft X)
  have common : X ◁ stdSimplex.δ (1 : Fin 2) ≫ H.homotopy.h =
      X ◁ stdSimplex.δ (1 : Fin 2) ≫ K.homotopy.h := by
    rw [← cancel_epi (isoProdDeltaZero X).inv,
      ← Category.assoc, ← ι₀_eq_isoProdDeltaZero_inv_δ₁, H.homotopy.h₀,
      ← Category.assoc, ← ι₀_eq_isoProdDeltaZero_inv_δ₁, K.homotopy.h₀]
  let hornMap := po.desc H.homotopy.h K.homotopy.h common
  have sq : CommSq hornMap (X ◁ Λ[2, 0].ι) q (fst X Δ[2] ≫ p) := by
    refine ⟨po.hom_ext ?_ ?_⟩
    · dsimp [hornMap]
      rw [IsPushout.inl_desc_assoc, H.over, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
    · dsimp [hornMap]
      rw [IsPushout.inr_desc_assoc, K.over, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  have : HasLiftingProperty (X ◁ Λ[2, 0].ι) q :=
    ((anodyneExtensions.horn_ι (0 : Fin 3)).whiskerLeft X) q (mem_fibrations q)
  let edge := X ◁ stdSimplex.δ (0 : Fin 3) ≫ sq.lift
  refine ⟨.mk' edge ?_ ?_, ?_⟩
  · have face : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ Λ[2, 0].ι := by
      rw [horn.ι_ι]
      exact (stdSimplex.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide)).symm
    dsimp [edge]
    rw [ι₀_eq_isoProdDeltaZero_inv_δ₁, Category.assoc, ← whiskerLeft_comp_assoc,
      face, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, sq.fac_left]
    dsimp [hornMap]
    rw [IsPushout.inl_desc, ← Category.assoc, ← ι₁_eq_isoProdDeltaZero_inv_δ₀,
      H.homotopy.h₁]
  · have face : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ Λ[2, 0].ι := by
      rw [horn.ι_ι]
      exact (stdSimplex.δ_comp_δ (show (0 : Fin 2) ≤ 0 by decide)).symm
    dsimp [edge]
    rw [ι₁_eq_isoProdDeltaZero_inv_δ₀, Category.assoc, ← whiskerLeft_comp_assoc,
      face, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, sq.fac_left]
    dsimp [hornMap]
    rw [IsPushout.inr_desc, ← Category.assoc, ← ι₁_eq_isoProdDeltaZero_inv_δ₀,
      K.homotopy.h₁]
  · rw [Homotopy.mk'_h, Category.assoc, sq.fac_right, whiskerLeft_fst_assoc]

end SliceHomotopy

/-- One inverse over the base with both inverse homotopies. -/
structure FrameWitness (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y) where
  over : f ≫ q = p
  inv : Y ⟶ X
  inv_over : inv ≫ p = q
  left : SliceHomotopy p p (f ≫ inv) (𝟙 X)
  right : SliceHomotopy q q (inv ≫ f) (𝟙 Y)

/-- The independent left and right inverses of HoTTLean's `isEquiv`. -/
structure BiInverse (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y) where
  over : f ≫ q = p
  leftInv : Y ⟶ X
  leftInv_over : leftInv ≫ p = q
  left : SliceHomotopy p p (f ≫ leftInv) (𝟙 X)
  rightInv : Y ⟶ X
  rightInv_over : rightInv ≫ p = q
  right : SliceHomotopy q q (rightInv ≫ f) (𝟙 Y)

variable {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

/-- The same inverse can be used on both sides. -/
def FrameWitness.toBiInverse (w : FrameWitness p q f) : BiInverse p q f :=
  ⟨w.over, w.inv, w.inv_over, w.left, w.inv, w.inv_over, w.right⟩

/-- The two inverses are homotopic over the base by comparison with their composite
through `f`. -/
noncomputable def BiInverse.compare [Fibration p] (w : BiInverse p q f) :
    SliceHomotopy q p w.rightInv w.leftInv := by
  have h := w.left.precomp w.rightInv w.rightInv_over
  have k := w.right.postcomp w.leftInv w.leftInv_over
  rw [Category.comp_id] at h
  rw [Category.assoc, Category.id_comp] at k
  exact h.between k

/-- Keeping the left inverse, use a second outer horn to supply its right homotopy. -/
noncomputable def BiInverse.toFrameWitness [Fibration p] [Fibration q] (w : BiInverse p q f) :
    FrameWitness p q f :=
  ⟨w.over, w.leftInv, w.leftInv_over, w.left, (w.compare.postcomp f w.over).between w.right⟩

/-- Equality of the existence predicates for each map in the slice. -/
theorem nonempty_frameWitness_iff_biInverse (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    [Fibration p] [Fibration q] : Nonempty (FrameWitness p q f) ↔ Nonempty (BiInverse p q f) :=
  ⟨Nonempty.map FrameWitness.toBiInverse, Nonempty.map BiInverse.toFrameWitness⟩

/-- Forgetting the base gives an ordinary simplicial homotopy equivalence. -/
theorem FrameWitness.weakEquivalence (w : FrameWitness p q f) : WeakEquivalence f :=
  SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv f w.inv
    w.left.homotopy w.right.homotopy

/-- Bi-invertibility over the base implies a Kan–Quillen weak equivalence. -/
theorem BiInverse.weakEquivalence [Fibration p] [Fibration q] (w : BiInverse p q f) :
    WeakEquivalence f :=
  w.toFrameWitness.weakEquivalence

end SimplicialHoTT.Labelled
