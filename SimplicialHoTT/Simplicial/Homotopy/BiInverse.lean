/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.InverseChange

/-!
# Transport of bi-inverse data through isomorphisms over a base

Bi-inverse data (`Labelled.BiInverse`) for a map over a simplicial set `B` move along
isomorphisms of its source and target over `B`. The bijection `biInverseCongr` conjugates both
inverses and both homotopies by the isomorphisms, so it retains the inverse choices and the
interval maps themselves, not only their existence. In
`SimplicialHoTT.Simplicial.Univalence.Witnesses` it carries bi-inverse data from test families
to arbitrary pullback presentations of the same codes.

`identityData` gives bi-inverse data for a map equal to the identity: identity inverses and
constant homotopies. A `WitnessObject` (`SimplicialHoTT.Simplicial.Homotopy.WitnessSemantics`)
requires reflexivity to decode to the identity map with these data.

## Main definitions

* `biInverseCongr`: bi-inverse data for `f` and for `f'` correspond when isomorphisms over the
  base carry `f` to `f'`.
* `identityData`: bi-inverse data for a map equal to the identity, with constant homotopies.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open SimplicialHoTT.Labelled (InverseData BiInverse SliceHomotopy)
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe u v w

section Transport

variable {B X Y X' Y' : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}
    {p' : X' ⟶ B} {q' : Y' ⟶ B} {f' : X' ⟶ Y'}
    (α : X ≅ X') (β : Y ≅ Y') (hp : α.hom ≫ p' = p) (hq : β.hom ≫ q' = q)
    (hf : α.hom ≫ f' = f ≫ β.hom)

private theorem inv_over (hp : α.hom ≫ p' = p) : α.inv ≫ p = p' := by
  rw [← hp, Iso.inv_hom_id_assoc]

private theorem inv_square (hf : α.hom ≫ f' = f ≫ β.hom) :
    α.inv ≫ f = f' ≫ β.inv := by
  rw [← cancel_mono β.hom, Category.assoc, ← hf, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def movePath {j : X ⟶ X} {j' : X' ⟶ X'} (hp : α.hom ≫ p' = p)
    (hj : α.hom ≫ j' = j ≫ α.hom) (H : SliceHomotopy p p j (𝟙 _)) :
    SliceHomotopy p' p' j' (𝟙 _) where
  homotopy := SSet.Homotopy.mk' (α.inv ▷ Δ[1] ≫ H.homotopy.h ≫ α.hom)
    (by rw [SSet.ι₀_comp_assoc, H.homotopy.h₀_assoc, ← hj, Iso.inv_hom_id_assoc])
    (by rw [SSet.ι₁_comp_assoc, H.homotopy.h₁_assoc, Category.id_comp, Iso.inv_hom_id])
  over := by
    rw [SSet.Homotopy.mk'_h, Category.assoc, Category.assoc, hp, H.over,
      whiskerRight_fst_assoc, inv_over α hp]

private def moveData (hp : α.hom ≫ p' = p) (hq : β.hom ≫ q' = q)
    (hf : α.hom ≫ f' = f ≫ β.hom) (d : BiInverse p q f) : BiInverse p' q' f' where
  over := by rw [← cancel_epi α.hom, ← Category.assoc, hf, Category.assoc, hq, d.over, hp]
  leftInv := β.inv ≫ d.leftInv ≫ α.hom
  leftInv_over := by
    rw [Category.assoc, Category.assoc, hp, d.leftInv_over, inv_over β hq]
  left := movePath α hp (by
    rw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]) d.left
  rightInv := β.inv ≫ d.rightInv ≫ α.hom
  rightInv_over := by
    rw [Category.assoc, Category.assoc, hp, d.rightInv_over, inv_over β hq]
  right := movePath β hq (by
    rw [← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, hf, Category.assoc]) d.right

include hp hq hf in
private theorem moveData_back (d : BiInverse p q f) :
    moveData α.symm β.symm (inv_over α hp) (inv_over β hq) (inv_square α β hf)
      (moveData α β hp hq hf d) = d := by
  apply BiInverse.ext
  · change β.hom ≫ (β.inv ≫ d.leftInv ≫ α.hom) ≫ α.inv = d.leftInv
    simp
  · change β.hom ≫ (β.inv ≫ d.rightInv ≫ α.hom) ≫ α.inv = d.rightInv
    simp
  · change α.hom ▷ Δ[1] ≫ (α.inv ▷ Δ[1] ≫ d.left.homotopy.h ≫ α.hom) ≫ α.inv =
      d.left.homotopy.h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← comp_whiskerRight_assoc,
      id_whiskerRight, Category.id_comp]
  · change β.hom ▷ Δ[1] ≫ (β.inv ▷ Δ[1] ≫ d.right.homotopy.h ≫ β.hom) ≫ β.inv =
      d.right.homotopy.h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← comp_whiskerRight_assoc,
      id_whiskerRight, Category.id_comp]

/-- Isomorphisms `α : X ≅ X'` and `β : Y ≅ Y'` over the base that carry `f` to `f'` give a
bijection between bi-inverse data for `f` and for `f'`, conjugating the inverses and the
homotopies by `α` and `β`. Change of presentations by isomorphisms retains both inverse choices
and both of the specified interval maps. -/
def biInverseCongr (hp : α.hom ≫ p' = p) (hq : β.hom ≫ q' = q)
    (hf : α.hom ≫ f' = f ≫ β.hom) : BiInverse p q f ≃ BiInverse p' q' f' where
  toFun := moveData α β hp hq hf
  invFun := moveData α.symm β.symm (inv_over α hp) (inv_over β hq) (inv_square α β hf)
  left_inv := moveData_back α β hp hq hf
  right_inv := moveData_back α.symm β.symm (inv_over α hp) (inv_over β hq) (inv_square α β hf)

/-- Bi-inverse data for a map `f` equal to the identity: the two identity maps as inverses, and
their constant homotopies over the base, given by the projection `X ⊗ Δ[1] ⟶ X`. -/
def identityData (p : X ⟶ B) (f : X ⟶ X) (h : f = 𝟙 _) : BiInverse p p f where
  over := by rw [h, Category.id_comp]
  leftInv := 𝟙 X
  leftInv_over := Category.id_comp _
  left := ⟨.mk' (fst X Δ[1]) (by rw [h, SSet.ι₀_fst, Category.id_comp]) (SSet.ι₁_fst X), rfl⟩
  rightInv := 𝟙 X
  rightInv_over := Category.id_comp _
  right := ⟨.mk' (fst X Δ[1]) (by rw [h, SSet.ι₀_fst, Category.id_comp]) (SSet.ι₁_fst X), rfl⟩

end Transport

end SimplicialHoTT
