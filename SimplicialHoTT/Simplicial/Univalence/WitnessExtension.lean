/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.WitnessSemantics
import SimplicialHoTT.Simplicial.Homotopy.Extension
import SimplicialHoTT.Simplicial.Universe.Classification

/-!
# Extending a prescribed point of the bi-inverse classifier

Let `W` be a witness object for a map `π`. A point of `W` over `A` decodes to a map between two
families over `A` with bi-inverse data. Suppose these families are the restrictions along
`i : A ⟶ B` of two Kan fibrations over `B`, with monomorphic inclusions into them, and the decoded
map is a weak equivalence that is the restriction of a weak equivalence between the two
fibrations. Then the point extends along `i` to a point of `W` over the codes of the two
fibrations. Given a weak equivalence extending the underlying map on a subobject, extend both
inverses and both homotopies. Naturality and monicity recover the exact original point of the
classifier.

## Main results

* `WitnessObject.extend`: a point of a witness object extends along `i`, given a weak
  equivalence extending its underlying map.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open SimplicialHoTT.Labelled
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.WitnessObject
universe v

variable {E U A B X Y S T : SSet.{v}} {π : E ⟶ U} (W : WitnessObject π)
    {p : X ⟶ B} {q : Y ⟶ B} {r : S ⟶ A} {s : T ⟶ A} {i : A ⟶ B}
    {x : S ⟶ X} {y : T ⟶ Y} {a b : B ⟶ U} {a₀ b₀ : A ⟶ U}
    {u : X ⟶ E} {v' : Y ⟶ E} {u₀ : S ⟶ E} {v₀ : T ⟶ E}

private theorem extendData [Fibration p] [Fibration q] [Mono x] [Mono y]
    (hx : IsPullback x r p i) (hy : IsPullback y s q i)
    {f : X ⟶ Y} (over : f ≫ q = p) [WeakEquivalence f]
    {l : S ⟶ T} [WeakEquivalence l] (hl : IsPullback x l f y) (d : BiInverse r s l) :
    ∃ D : BiInverse p q f,
      d.leftInv ≫ x = y ≫ D.leftInv ∧ d.rightInv ≫ x = y ≫ D.rightInv ∧
      d.left.homotopy.h ≫ x = x ▷ Δ[1] ≫ D.left.homotopy.h ∧
      d.right.homotopy.h ≫ y = y ▷ Δ[1] ≫ D.right.homotopy.h := by
  let H : SliceHomotopy (x ≫ p) p (l ≫ d.leftInv ≫ x) x :=
    ⟨.mk' (d.left.homotopy.h ≫ x) (by rw [← Category.assoc, d.left.homotopy.h₀, Category.assoc])
      (by rw [← Category.assoc, d.left.homotopy.h₁, Category.id_comp]),
      by rw
          [SSet.Homotopy.mk'_h, Category.assoc, hx.w, ← Category.assoc, d.left.over,
          Category.assoc]⟩
  let K : SliceHomotopy (y ≫ q) q ((d.rightInv ≫ x) ≫ f) y :=
    ⟨.mk' (d.right.homotopy.h ≫ y)
      (by rw [← Category.assoc, d.right.homotopy.h₀, Category.assoc, Category.assoc, hl.w])
      (by rw [← Category.assoc, d.right.homotopy.h₁, Category.id_comp]),
      by rw
          [SSet.Homotopy.mk'_h, Category.assoc, hy.w, ← Category.assoc, d.right.over,
          Category.assoc]⟩
  obtain ⟨L, hL, C, eL, eC⟩ := extend_left p q f over x y l hl (d.leftInv ≫ x)
    (by rw [Category.assoc, hx.w, ← Category.assoc, d.leftInv_over, hy.w]) H
  obtain ⟨R, hR, D, eR, eD⟩ := extend_right p q f over y (d.rightInv ≫ x)
    (by rw [Category.assoc, hx.w, ← Category.assoc, d.rightInv_over, hy.w]) K
  exact ⟨⟨over, L, hL, C, R, hR, D⟩, eL.symm, eR.symm, eC.symm, eD.symm⟩

private theorem eq_of_components [Mono x] [Mono y] {l : S ⟶ T} (d : BiInverse r s l)
    (z : Σ f : S ⟶ T, BiInverse r s f) (h : z.1 ≫ y = l ≫ y)
    (hL : z.2.leftInv ≫ x = d.leftInv ≫ x) (hR : z.2.rightInv ≫ x = d.rightInv ≫ x)
    (hC : z.2.left.homotopy.h ≫ x = d.left.homotopy.h ≫ x)
    (hD : z.2.right.homotopy.h ≫ y = d.right.homotopy.h ≫ y) : z = ⟨l, d⟩ := by
  rcases z with ⟨m, e⟩
  have he : m = l := (cancel_mono y).mp h
  subst m
  have : e = d := BiInverse.ext ((cancel_mono x).mp hL) ((cancel_mono x).mp hR)
    ((cancel_mono x).mp hC) ((cancel_mono y).mp hD)
  subst e
  rfl

/-- Extension of a point of a witness object along `i : A ⟶ B`. Let `p` and `q` be Kan
fibrations over `B`, presented as pullbacks of `π` along `a` and `b`, whose restrictions `r` and
`s` along `i`, included by monomorphisms `x` and `y`, are presented compatibly along `i ≫ a` and
`i ≫ b`. Suppose that `e : A ⟶ W.W` over these codes decodes to a weak equivalence `l` with
bi-inverse data, and that `l` is the restriction of a weak equivalence `f` from `p` to `q` over
`B`. Then `e` extends along `i` to a point of `W.W` over `(a, b)`. -/
theorem extend [Fibration p] [Fibration q] [Mono x] [Mono y]
    (hx : IsPullback x r p i) (hy : IsPullback y s q i)
    (hX : IsPullback u p π a) (hY : IsPullback v' q π b)
    (hS : IsPullback u₀ r π a₀) (hT : IsPullback v₀ s π b₀)
    (ea : i ≫ a = a₀) (eb : i ≫ b = b₀) (ex : x ≫ u = u₀) (ey : y ≫ v' = v₀)
    (e : A ⟶ W.W) (he : e ≫ W.pair = prod.lift a₀ b₀)
    {l : S ⟶ T} [WeakEquivalence l] (d : BiInverse r s l)
    (hd : W.decode hS hT ⟨e, he⟩ = ⟨l, d⟩)
    {f : X ⟶ Y} (over : f ≫ q = p) [WeakEquivalence f] (hl : IsPullback x l f y) :
    ∃ w : B ⟶ W.W, i ≫ w = e ∧ w ≫ W.pair = prod.lift a b := by
  obtain ⟨D, hL, hR, hC, hD⟩ := extendData hx hy over hl d
  let w := (W.decode hX hY).symm ⟨f, D⟩
  let t : {w : A ⟶ W.W // w ≫ W.pair = prod.lift a₀ b₀} :=
    ⟨i ≫ w.val, by rw [Category.assoc, w.property, prod.comp_lift, ea, eb]⟩
  have h := W.natural hS hT hX hY t w i x y ex hx.w ey hy.w rfl
  dsimp only [w] at h
  rw [Equiv.apply_symm_apply] at h
  refine ⟨w.val, ?_, w.property⟩
  change t.val = (⟨e, he⟩ : {a : A ⟶ W.W // a ≫ W.pair = prod.lift a₀ b₀}).val
  apply congrArg Subtype.val
  apply (W.decode hS hT).injective
  rw [hd]
  obtain ⟨m, n, o, c, k⟩ := h
  exact eq_of_components d _ (m.trans hl.w) (n.trans hL.symm)
    (o.trans hR.symm) (c.trans hC.symm) (k.trans hD.symm)

end SimplicialHoTT.WitnessObject
