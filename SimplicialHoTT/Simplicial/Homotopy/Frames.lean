/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen

/-!
# Frames and bi-inverses in a simplicial slice

Fix a simplicial set `B`. A `SliceHomotopy` between maps over `B` is a simplicial homotopy whose
projection to `B` is constant in time. A frame is witnessed by one map with both inverse
homotopies: a `FrameWitness` for a map `f` over `B` is a single inverse over `B` together with
homotopies over `B` from both composites to the identities, that is, data exhibiting `f` as a
homotopy equivalence in the slice over `B`. The definition of `isEquiv` in HoTTLean allows a
separate map for each homotopy, like the bi-invertible maps of the HoTT Book; `BiInverse` records
such a left inverse and right inverse, each with its homotopy over `B`.

For Kan fibrations over a common base, the two types of witnesses have the same inhabitation
predicate (`nonempty_frameWitness_iff_biInverse`). This does not identify the spaces of
witnesses. A frame witness makes the map a weak equivalence of the Kan–Quillen model structure,
and so do bi-inverse data between Kan fibrations; the converse is Whitehead's theorem over `B`,
in `SimplicialHoTT.Simplicial.Homotopy.Whitehead`.

## Main definitions

* `SliceHomotopy p q f g`: a homotopy from `f` to `g` whose projection to the base is constant.
* `SliceHomotopy.between`: two homotopies over the base with a common source give a homotopy
  between their targets, when `q` is a Kan fibration.
* `FrameWitness p q f`: one inverse of `f` over the base, with both homotopies.
* `BiInverse p q f`: a left inverse and a right inverse of `f` over the base, each with its
  homotopy.
* `BiInverse.toFrameWitness`: for Kan fibrations, bi-inverse data give a frame witness with the
  same left inverse.

## Main results

* `nonempty_frameWitness_iff_biInverse`: for Kan fibrations, a map has a frame witness if and
  only if it has bi-inverse data.
* `FrameWitness.weakEquivalence`: a map with a frame witness is a weak equivalence.
* `BiInverse.weakEquivalence`: a map with bi-inverse data between Kan fibrations is a weak
  equivalence.

## References

* The horn argument in `SliceHomotopy.between` adapts the argument for
  `SSet.trivial_minimal_fibration_over_stdSimplex` from Google DeepMind's PaperLib,
  `CategoryTheory/HigherToposAlgebra/ModelEquivalence/MinimalTrivialization.lean`, at revision
  6fbdced1be1cb1154052f19f5ca64052e32dc819 of the Formal Papers repository.
* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
  Mathematics* (2013), Definition 4.3.1 (bi-invertible maps).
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
  /-- The underlying simplicial homotopy from `f` to `g`. -/
  homotopy : SSet.Homotopy f g
  /-- Over the base, the homotopy is the projection to `X` followed by `p`. -/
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

/-- If `q` is a Kan fibration, two homotopies over the base with the same source determine a
homotopy over the base between their targets. Fill the outer horn `Λ[2, 0]` over the constant
simplex in the base. -/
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

/-- One inverse over the base with both inverse homotopies: data exhibiting `f` as a homotopy
equivalence in the slice over the base. -/
structure FrameWitness (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y) where
  /-- The map `f` lies over the base. -/
  over : f ≫ q = p
  /-- The inverse of `f`, up to the homotopies `left` and `right`. -/
  inv : Y ⟶ X
  /-- The inverse lies over the base. -/
  inv_over : inv ≫ p = q
  /-- A homotopy over the base from `f ≫ inv` to the identity of `X`. -/
  left : SliceHomotopy p p (f ≫ inv) (𝟙 X)
  /-- A homotopy over the base from `inv ≫ f` to the identity of `Y`. -/
  right : SliceHomotopy q q (inv ≫ f) (𝟙 Y)

/-- The independent left and right inverses of HoTTLean's `isEquiv`, over the base: a left
inverse and a right inverse of `f` over the base, each with its homotopy over the base. -/
structure BiInverse (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y) where
  /-- The map `f` lies over the base. -/
  over : f ≫ q = p
  /-- The left inverse of `f`, up to the homotopy `left`. -/
  leftInv : Y ⟶ X
  /-- The left inverse lies over the base. -/
  leftInv_over : leftInv ≫ p = q
  /-- A homotopy over the base from `f ≫ leftInv` to the identity of `X`, which makes `leftInv`
  a left inverse of `f` up to homotopy. -/
  left : SliceHomotopy p p (f ≫ leftInv) (𝟙 X)
  /-- The right inverse of `f`, up to the homotopy `right`. -/
  rightInv : Y ⟶ X
  /-- The right inverse lies over the base. -/
  rightInv_over : rightInv ≫ p = q
  /-- A homotopy over the base from `rightInv ≫ f` to the identity of `Y`, which makes `rightInv`
  a right inverse of `f` up to homotopy. -/
  right : SliceHomotopy q q (rightInv ≫ f) (𝟙 Y)

variable {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

/-- The same inverse can be used on both sides. -/
def FrameWitness.toBiInverse (w : FrameWitness p q f) : BiInverse p q f :=
  ⟨w.over, w.inv, w.inv_over, w.left, w.inv, w.inv_over, w.right⟩

/-- If `p` is a Kan fibration, the two inverses are homotopic over the base, from the right
inverse to the left one, by comparison with their composite `rightInv ≫ f ≫ leftInv` through
`f`. -/
noncomputable def BiInverse.compare [Fibration p] (w : BiInverse p q f) :
    SliceHomotopy q p w.rightInv w.leftInv := by
  have h := w.left.precomp w.rightInv w.rightInv_over
  have k := w.right.postcomp w.leftInv w.leftInv_over
  rw [Category.comp_id] at h
  rw [Category.assoc, Category.id_comp] at k
  exact h.between k

/-- For Kan fibrations `p` and `q`, bi-inverse data give a frame witness. Keeping the left
inverse, use a second outer horn to supply its right homotopy. -/
noncomputable def BiInverse.toFrameWitness [Fibration p] [Fibration q] (w : BiInverse p q f) :
    FrameWitness p q f :=
  ⟨w.over, w.leftInv, w.leftInv_over, w.left, (w.compare.postcomp f w.over).between w.right⟩

/-- For Kan fibrations `p` and `q`, a map over the base has a frame witness if and only if it has
bi-inverse data: equality of the existence predicates for each map in the slice. -/
theorem nonempty_frameWitness_iff_biInverse (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    [Fibration p] [Fibration q] : Nonempty (FrameWitness p q f) ↔ Nonempty (BiInverse p q f) :=
  ⟨Nonempty.map FrameWitness.toBiInverse, Nonempty.map BiInverse.toFrameWitness⟩

/-- A map with a frame witness is a weak equivalence: forgetting the base gives an ordinary
simplicial homotopy equivalence. -/
theorem FrameWitness.weakEquivalence (w : FrameWitness p q f) : WeakEquivalence f :=
  SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv f w.inv
    w.left.homotopy w.right.homotopy

/-- For Kan fibrations `p` and `q`, bi-invertibility over the base implies a Kan–Quillen weak
equivalence. -/
theorem BiInverse.weakEquivalence [Fibration p] [Fibration q] (w : BiInverse p q f) :
    WeakEquivalence f :=
  w.toFrameWitness.weakEquivalence

end SimplicialHoTT.Labelled
