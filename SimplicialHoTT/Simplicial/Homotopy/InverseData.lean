import SimplicialHoTT.Simplicial.Homotopy.TestFamily

/-!
# Bi-inverse data over a parameter

The two inverses and their specified homotopies land in the original families.
The equations over the base give unique lifts to the reindexed families.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

open TestFamily

structure InverseData (w : f ≫ q = p) (T : SSet.{u}) where
  base : T ⟶ B
  left : obj q base ⟶ X
  right : obj q base ⟶ X
  left_over : left ≫ p = orig q base ≫ q
  right_over : right ≫ p = orig q base ≫ q
  H : SliceHomotopy (orig p base ≫ p) p (TestFamily.map w base ≫ left) (orig p base)
  K : SliceHomotopy (orig q base ≫ q) q (right ≫ f) (orig q base)

namespace InverseData
variable {w : f ≫ q = p} (d : InverseData w T)

/-- Restriction retains the witnesses, including the actual interval maps. -/
def pull (i : S ⟶ T) : InverseData w S where
  base := i ≫ d.base
  left := restrict q d.base i ≫ d.left
  right := restrict q d.base i ≫ d.right
  left_over := by rw [Category.assoc, d.left_over]; rfl
  right_over := by rw [Category.assoc, d.right_over]; rfl
  H := d.H.precomp (restrict p d.base i) rfl
  K := d.K.precomp (restrict q d.base i) rfl

@[simp] theorem pull_id : d.pull (𝟙 T) = d := by cases d; rfl

theorem pull_comp (i : S ⟶ T) (j : R ⟶ S) :
    (d.pull i).pull j = d.pull (j ≫ i) := rfl

theorem slice_ext {V W : SSet.{u}} {a : V ⟶ B} {b : W ⟶ B} {i j : V ⟶ W}
    {P Q : SliceHomotopy a b i j} (e : P.homotopy.h = Q.homotopy.h) : P = Q := by
  rcases P with ⟨⟨c,_,_,_⟩,_⟩
  rcases Q with ⟨⟨d,_,_,_⟩,_⟩
  change c = d at e
  subst d
  rfl

/-- Two tests agree if their parameters and all four maps agree pointwise. -/
theorem ext {d e : InverseData w T} (h : d.base = e.base)
    (hL : ∀ n (t : T.obj n) (x : Y.obj n) a b,
      d.left.app n ⟨(t,x),a⟩ = e.left.app n ⟨(t,x),b⟩)
    (hR : ∀ n (t : T.obj n) (x : Y.obj n) a b,
      d.right.app n ⟨(t,x),a⟩ = e.right.app n ⟨(t,x),b⟩)
    (hH : ∀ n (t : T.obj n) (x : X.obj n) a b s,
      d.H.homotopy.h.app n (⟨(t,x),a⟩,s) = e.H.homotopy.h.app n (⟨(t,x),b⟩,s))
    (hK : ∀ n (t : T.obj n) (x : Y.obj n) a b s,
      d.K.homotopy.h.app n (⟨(t,x),a⟩,s) = e.K.homotopy.h.app n (⟨(t,x),b⟩,s)) :
    d = e := by
  rcases d with ⟨b,L,R,_,_,H,K⟩
  rcases e with ⟨b',L',R',_,_,H',K'⟩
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
