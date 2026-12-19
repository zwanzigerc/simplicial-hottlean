/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.InverseData

/-!
# Bi-inverses after a change of base

Let `f : X ⟶ Y` be a map over `B`, with `w : f ≫ q = p`. For a fixed test parameter
`a : T ⟶ B`, the inverse data over `a` (`InverseData`) determine the same witnesses as
bi-inverses of the reindexed map `TestFamily.map w a` between the test families over `T`:
`InverseData.fibreEquiv` is a bijection, with no fibrancy assumption. The comparison retains both
interval maps.

Restricting global bi-inverse data along `a` (`InverseData.ofGlobal`) then shows, with
Whitehead's theorem over `B`, that base change along any map takes a weak equivalence between
Kan fibrations over `B` to a weak equivalence (`TestFamily.map_weak`).

## Main definitions

* `InverseData.toBiInverse`, `InverseData.ofBiInverse`: the two directions of the comparison.
* `InverseData.fibreEquiv`: inverse data over `a` correspond to bi-inverse data for the map of
  test families over `a`.
* `InverseData.ofGlobal`: the restriction of bi-inverse data for `f` along a parameter.

## Main results

* `BiInverse.ext`: bi-inverse data are determined by the two inverses and the two interval maps.
* `TestFamily.map_weak`: weak equivalences between Kan fibrations are stable under base change.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T V : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

/-- A bi-inverse is determined by the two inverse maps and the two interval maps. -/
theorem BiInverse.ext {b c : BiInverse p q f} (l : b.leftInv = c.leftInv)
    (r : b.rightInv = c.rightInv) (h : b.left.homotopy.h = c.left.homotopy.h)
    (k : b.right.homotopy.h = c.right.homotopy.h) : b = c := by
  rcases b with ⟨_, L, _, H, R, _, K⟩
  rcases c with ⟨_, L', _, H', R', _, K'⟩
  change L = L' at l
  change R = R' at r
  subst L' R'
  have eh : H = H' := InverseData.slice_ext h
  have ek : K = K' := InverseData.slice_ext k
  rw [eh, ek]

namespace TestFamily

/-- The coordinate formula for a lift makes both projections compute. -/
private def pair (p : X ⟶ B) (a : T ⟶ B) (x : V ⟶ X) (t : V ⟶ T)
    (e : x ≫ p = t ≫ a) : V ⟶ obj p a where
  app n := ↾fun v => ⟨(t.app n v, x.app n v),
    congrArg (fun k : V ⟶ B => k.app n v) e.symm⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    apply Prod.ext
    · exact t.naturality_apply i v
    · exact x.naturality_apply i v

/-- Lift an interval map to the pullback, keeping its test parameter constant. -/
private def liftHomotopy {a : T ⟶ B} {t : V ⟶ T} {g h : V ⟶ obj p a} {s : V ⟶ B}
    (eg : g ≫ proj p a = t) (eh : h ≫ proj p a = t) (es : s = t ≫ a)
    (H : SliceHomotopy s p (g ≫ orig p a) (h ≫ orig p a)) :
    SliceHomotopy t (proj p a) g h := by
  let k := pair p a H.homotopy.h (fst V Δ[1] ≫ t) (by rw [H.over, es, Category.assoc])
  refine ⟨.mk' k ?_ ?_, rfl⟩
  · apply (square p a).hom_ext
    · exact H.homotopy.h₀
    · change SSet.ι₀ ≫ fst V Δ[1] ≫ t = g ≫ proj p a
      rw [SSet.ι₀_fst_assoc, eg]
  · apply (square p a).hom_ext
    · exact H.homotopy.h₁
    · change SSet.ι₁ ≫ fst V Δ[1] ≫ t = h ≫ proj p a
      rw [SSet.ι₁_fst_assoc, eh]

end TestFamily

open TestFamily

namespace InverseData

/-- Lift both inverses and both specified homotopies into the reindexed families. -/
def toBiInverse {w : f ≫ q = p} (d : InverseData w T) :
    BiInverse (proj p d.base) (proj q d.base) (TestFamily.map w d.base) where
  over := map_proj w d.base
  leftInv := pair p d.base d.left (proj q d.base) (d.left_over.trans (square q d.base).w)
  leftInv_over := rfl
  left := liftHomotopy rfl rfl (square p d.base).w d.H
  rightInv := pair p d.base d.right (proj q d.base) (d.right_over.trans (square q d.base).w)
  rightInv_over := rfl
  right := liftHomotopy rfl rfl (square q d.base).w d.K

/-- Project the witnesses in a reindexed family back to the original family. -/
def ofBiInverse (w : f ≫ q = p) (a : T ⟶ B)
    (b : BiInverse (proj p a) (proj q a) (TestFamily.map w a)) : InverseData w T where
  base := a
  left := b.leftInv ≫ orig p a
  right := b.rightInv ≫ orig p a
  left_over := by rw [Category.assoc, (square p a).w, ← Category.assoc,
    b.leftInv_over, (square q a).w]
  right_over := by rw [Category.assoc, (square p a).w, ← Category.assoc,
    b.rightInv_over, (square q a).w]
  H := ⟨b.left.homotopy.postcomp (orig p a), by
    rw [SSet.Homotopy.postcomp_h, Category.assoc, (square p a).w, ← Category.assoc,
      b.left.over, Category.assoc]⟩
  K := ⟨b.right.homotopy.postcomp (orig q a), by
    rw [SSet.Homotopy.postcomp_h, Category.assoc, (square q a).w, ← Category.assoc,
      b.right.over, Category.assoc]⟩

/-- The inverse data projected from bi-inverse data over `a` have parameter `a`. -/
@[simp] theorem ofBiInverse_base (w : f ≫ q = p) (a : T ⟶ B)
    (b : BiInverse (proj p a) (proj q a) (TestFamily.map w a)) :
    (ofBiInverse w a b).base = a := rfl

/-- Lifting inverse data and projecting back recovers them. -/
@[simp] theorem ofBiInverse_toBiInverse {w : f ≫ q = p} (d : InverseData w T) :
    ofBiInverse w d.base d.toBiInverse = d := by cases d; rfl

/-- Projecting bi-inverse data of the map of test families and lifting back recovers them. -/
@[simp] theorem toBiInverse_ofBiInverse (w : f ≫ q = p) (a : T ⟶ B)
    (b : BiInverse (proj p a) (proj q a) (TestFamily.map w a)) :
    (ofBiInverse w a b).toBiInverse = b := by
  apply BiInverse.ext
  · exact (square p a).hom_ext rfl b.leftInv_over.symm
  · exact (square p a).hom_ext rfl b.rightInv_over.symm
  · exact (square p a).hom_ext rfl b.left.over.symm
  · exact (square q a).hom_ext rfl b.right.over.symm

/-- The entire fibre of specified inverse data, without any fibrancy assumption: inverse data over
the parameter `a` correspond to bi-inverse data for the map of test families over `a`. -/
def fibreEquiv (w : f ≫ q = p) (a : T ⟶ B) :
    {d : InverseData w T // d.base = a} ≃
      BiInverse (proj p a) (proj q a) (TestFamily.map w a) where
  toFun := fun d => d.property ▸ d.val.toBiInverse
  invFun := fun b => ⟨ofBiInverse w a b, rfl⟩
  left_inv := by
    rintro ⟨d, h⟩
    subst a
    exact Subtype.ext (ofBiInverse_toBiInverse d)
  right_inv := toBiInverse_ofBiInverse w a

/-- Restrict a global bi-inverse along any parameter. -/
def ofGlobal (w : f ≫ q = p) (a : T ⟶ B) (b : BiInverse p q f) : InverseData w T where
  base := a
  left := orig q a ≫ b.leftInv
  right := orig q a ≫ b.rightInv
  left_over := by rw [Category.assoc, b.leftInv_over]
  right_over := by rw [Category.assoc, b.rightInv_over]
  H := b.left.precomp (orig p a) rfl
  K := b.right.precomp (orig q a) rfl

end InverseData

/-- A weak equivalence between Kan fibrations over a common base remains one after base change
along an arbitrary map `a : T ⟶ B`. -/
theorem TestFamily.map_weak (w : f ≫ q = p) (a : T ⟶ B)
    [Fibration p] [Fibration q] [WeakEquivalence f] :
    WeakEquivalence (TestFamily.map w a) := by
  obtain ⟨b⟩ := (nonempty_biInverse_iff_weakEquivalence p q f w).mpr inferInstance
  exact (InverseData.ofGlobal w a b).toBiInverse.weakEquivalence

end SimplicialHoTT.Labelled
