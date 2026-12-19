/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.TestFamily

/-!
# Bi-inverse data over a parameter

Let `f : X ⟶ Y` be a map over `B`, with `w : f ≫ q = p`. Inverse data for `f` over a parameter
`a : T ⟶ B` (`InverseData w T`) consist of a left and a right inverse, defined on the test family
of `q` over `a`, and their homotopies over `B`. By the bijection `InverseData.fibreEquiv`
(`SimplicialHoTT.Simplicial.Homotopy.InverseChange`) they are the bi-inverse data of the map of
test families over `a`. Inverse data restrict along maps of parameters (`InverseData.pull`),
strictly functorially; `InverseData.space` (`SimplicialHoTT.Simplicial.Homotopy.WitnessSpace`)
is the simplicial set that they form.

## Main definitions

* `InverseData w T`: inverse data for `f` over a parameter on `T`.
* `InverseData.pull`: restriction of inverse data along a map of parameters.

## Main results

* `InverseData.pull_id`, `InverseData.pull_comp`: restriction is functorial.
* `InverseData.slice_ext`: a homotopy over the base is determined by its interval map.
* `InverseData.ext`: inverse data are determined by their parameter and their four maps.

## Implementation notes

The two inverses and their specified homotopies land in the original families. The equations
over the base give unique lifts to the reindexed families.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

open TestFamily

/-- Inverse data for `f` over a parameter `base : T ⟶ B`, with values in the original families:
a left and a right inverse from the test family of `q` over `base` to `X`, over `B`, with
homotopies over `B` from `TestFamily.map w base ≫ left` to `orig p base` and from `right ≫ f` to
`orig q base`. They correspond to bi-inverse data for `TestFamily.map w base`
(`InverseData.fibreEquiv`). -/
structure InverseData (w : f ≫ q = p) (T : SSet.{u}) where
  /-- The parameter. -/
  base : T ⟶ B
  /-- The left inverse, from the test family of `q` over `base` to `X`. -/
  left : obj q base ⟶ X
  /-- The right inverse, from the test family of `q` over `base` to `X`. -/
  right : obj q base ⟶ X
  /-- The left inverse lies over `B`. -/
  left_over : left ≫ p = orig q base ≫ q
  /-- The right inverse lies over `B`. -/
  right_over : right ≫ p = orig q base ≫ q
  /-- A homotopy over `B` from `TestFamily.map w base ≫ left` to the projection `orig p base`. -/
  H : SliceHomotopy (orig p base ≫ p) p (TestFamily.map w base ≫ left) (orig p base)
  /-- A homotopy over `B` from `right ≫ f` to the projection `orig q base`. -/
  K : SliceHomotopy (orig q base ≫ q) q (right ≫ f) (orig q base)

namespace InverseData
variable {w : f ≫ q = p} (d : InverseData w T)

/-- Restriction along `i : S ⟶ T`: the parameter becomes `i ≫ d.base`, and the inverses and the
homotopies are precomposed with the restriction maps of the test families. Restriction retains
the witnesses, including the actual interval maps. -/
def pull (i : S ⟶ T) : InverseData w S where
  base := i ≫ d.base
  left := restrict q d.base i ≫ d.left
  right := restrict q d.base i ≫ d.right
  left_over := by rw [Category.assoc, d.left_over]; rfl
  right_over := by rw [Category.assoc, d.right_over]; rfl
  H := d.H.precomp (restrict p d.base i) rfl
  K := d.K.precomp (restrict q d.base i) rfl

/-- Restriction along the identity is the identity. -/
@[simp] theorem pull_id : d.pull (𝟙 T) = d := by cases d; rfl

/-- Restriction along a composite is iterated restriction, by definition. -/
theorem pull_comp (i : S ⟶ T) (j : R ⟶ S) :
    (d.pull i).pull j = d.pull (j ≫ i) := rfl

/-- A homotopy over the base is determined by its interval map. -/
theorem slice_ext {V W : SSet.{u}} {a : V ⟶ B} {b : W ⟶ B} {i j : V ⟶ W}
    {P Q : SliceHomotopy a b i j} (e : P.homotopy.h = Q.homotopy.h) : P = Q := by
  rcases P with ⟨⟨c, _, _, _⟩, _⟩
  rcases Q with ⟨⟨d, _, _, _⟩, _⟩
  change c = d at e
  subst d
  rfl

/-- Inverse data `d` and `e` over `T` are equal if their parameters agree and all four maps agree
pointwise, on simplices with the same coordinates. -/
theorem ext {d e : InverseData w T} (h : d.base = e.base)
    (hL : ∀ n (t : T.obj n) (x : Y.obj n) a b,
      d.left.app n ⟨(t, x), a⟩ = e.left.app n ⟨(t, x), b⟩)
    (hR : ∀ n (t : T.obj n) (x : Y.obj n) a b,
      d.right.app n ⟨(t, x), a⟩ = e.right.app n ⟨(t, x), b⟩)
    (hH : ∀ n (t : T.obj n) (x : X.obj n) a b s,
      d.H.homotopy.h.app n (⟨(t, x), a⟩, s) = e.H.homotopy.h.app n (⟨(t, x), b⟩, s))
    (hK : ∀ n (t : T.obj n) (x : Y.obj n) a b s,
      d.K.homotopy.h.app n (⟨(t, x), a⟩, s) = e.K.homotopy.h.app n (⟨(t, x), b⟩, s)) :
    d = e := by
  rcases d with ⟨b, L, R, _, _, H, K⟩
  rcases e with ⟨b', L', R', _, _, H', K'⟩
  change b = b' at h
  subst b'
  have eL : L = L' := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact hL n _ _ z.2 z.2
  subst L'
  have eR : R = R' := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact hR n _ _ z.2 z.2
  subst R'
  have eH : H.homotopy.h = H'.homotopy.h := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact hH n _ _ z.1.2 z.1.2 z.2
  have eK : K.homotopy.h = K'.homotopy.h := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact hK n _ _ z.1.2 z.1.2 z.2
  rw [slice_ext eH, slice_ext eK]

end InverseData
end SimplicialHoTT.Labelled
