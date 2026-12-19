/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.Whitehead

/-!
# Testing a simplicial map on a change of base

For `p : X ⟶ B` and a parameter `a : T ⟶ B`, the test family `TestFamily.obj p a` is the pullback
of `p` along `a`: its `n`-simplices are pairs of an `n`-simplex of `T` and an `n`-simplex of `X`
with the same image in `B`. A map `f : X ⟶ Y` over `B` induces the map of test families
`TestFamily.map`, the pullback of `f`, and a map of parameters `i : S ⟶ T` induces
`TestFamily.restrict`, which changes only the parameter coordinate. Bi-inverse data over a
parameter (`SimplicialHoTT.Simplicial.Homotopy.InverseData`) are defined on these families.

## Main definitions

* `TestFamily.obj p a`: the pullback of `p` along `a`, as pairs of simplices.
* `TestFamily.orig`, `TestFamily.proj`: its projections to `X` and to the parameter object `T`.
* `TestFamily.restrict`: the map of test families induced by a map of parameters.
* `TestFamily.map`: the map of test families induced by a map over the base.

## Main results

* `TestFamily.square`: the test family is a pullback of `p` along `a`.
* `TestFamily.restrict_square`, `TestFamily.map_square`, `TestFamily.restrict_map_square`: the
  squares formed by restriction and by the induced maps are pullback squares.

## Implementation notes

Use a concrete pullback to keep both the parameter and the simplex of the original family
visible. Restriction of a witness only changes its parameter.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

namespace TestFamily

/-- The test family of `p : X ⟶ B` over a parameter `a : T ⟶ B`: the pullback of `p` along `a`,
whose `n`-simplices are pairs of an `n`-simplex `t` of `T` and an `n`-simplex `x` of `X` with
`a t = p x`. -/
def obj (p : X ⟶ B) (a : T ⟶ B) : SSet.{u} where
  obj n := {z : T.obj n × X.obj n // a.app n z.1 = p.app n z.2}
  map i := ↾fun z => ⟨(T.map i z.1.1, X.map i z.1.2), by
    dsimp
    rw [a.naturality_apply, p.naturality_apply, z.2]⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext <;> simp
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact T.map_comp_apply _ _ _
    · exact X.map_comp_apply _ _ _

/-- The projection from the test family to the original simplicial set `X`. -/
def orig (p : X ⟶ B) (a : T ⟶ B) : obj p a ⟶ X where
  app _ := ↾fun z => z.1.2
  naturality _ _ _ := rfl

/-- The projection from the test family to the parameter object `T`. It is a Kan fibration when
`p` is. -/
def proj (p : X ⟶ B) (a : T ⟶ B) : obj p a ⟶ T where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

/-- The test family is a pullback of `p` along `a`. -/
theorem square (p : X ⟶ B) (a : T ⟶ B) : IsPullback (orig p a) (proj p a) p a := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff ..).mpr ⟨by apply ConcreteCategory.hom_ext; intro z; exact z.2.symm,
      ?_, ?_⟩
  · rintro x y ⟨h, e⟩
    apply Subtype.ext
    apply Prod.ext
    · exact e
    · exact h
  · intro x t e
    exact ⟨⟨(t, x), e.symm⟩, rfl, rfl⟩

/-- The projection of a test family to the parameter object is a Kan fibration when `p` is. -/
instance instFibrationSSetProj (p : X ⟶ B) [Fibration p] (a : T ⟶ B) : Fibration (proj p a) :=
  (fibration_iff _).mpr ((fibrations SSet).of_isPullback (square p a) (mem_fibrations _))

/-- Restriction along a map of parameters `i : S ⟶ T`: a simplex `(s, x)` of the test family over
`i ≫ a` goes to the simplex `(i s, x)` over `a`. It is a monomorphism when `i` is. -/
def restrict (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) : obj p (i ≫ a) ⟶ obj p a where
  app n := ↾fun z => ⟨(i.app n z.1.1, z.1.2), z.2⟩
  naturality n m j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact i.naturality_apply _ _
    · rfl

/-- Restriction keeps the simplex of `X`. -/
@[reassoc (attr := simp)] theorem restrict_orig (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    restrict p a i ≫ orig p a = orig p (i ≫ a) := rfl

/-- Restriction applies `i` to the parameter. -/
@[reassoc (attr := simp)] theorem restrict_proj (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    restrict p a i ≫ proj p a = proj p (i ≫ a) ≫ i := rfl

/-- The test family over `i ≫ a` is the pullback along `i` of the test family over `a`. -/
theorem restrict_square (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    IsPullback (restrict p a i) (proj p (i ≫ a)) (proj p a) i :=
  IsPullback.of_right (square p (i ≫ a)) (restrict_proj p a i) (square p a)

/-- Restriction along a monomorphism of parameters is a monomorphism. -/
instance instMonoSSetRestrict (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) [Mono i] :
    Mono (restrict p a i) :=
  (restrict_square p a i).flip.mono_snd_of_mono

/-- The map of test families over `a` induced by a map `f : X ⟶ Y` over `B`: it sends a simplex
`(t, x)` to `(t, f x)`. -/
def map (w : f ≫ q = p) (a : T ⟶ B) : obj p a ⟶ obj q a where
  app n := ↾fun z => ⟨(z.1.1, f.app n z.1.2),
    z.2.trans (congrArg (fun g : X ⟶ B => g.app n z.1.2) w.symm)⟩
  naturality n m j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact f.naturality_apply _ _

/-- The map of test families applies `f` to the simplex of `X`. -/
@[reassoc (attr := simp)] theorem map_orig (w : f ≫ q = p) (a : T ⟶ B) :
    map w a ≫ orig q a = orig p a ≫ f := rfl

/-- The map of test families keeps the parameter. -/
@[reassoc (attr := simp)] theorem map_proj (w : f ≫ q = p) (a : T ⟶ B) :
    map w a ≫ proj q a = proj p a := rfl

/-- The map of test families over `a` is the pullback of `f` along `orig q a`. -/
theorem map_square (w : f ≫ q = p) (a : T ⟶ B) :
    IsPullback (orig p a) (map w a) f (orig q a) := by
  apply IsPullback.of_bot _ (map_orig w a).symm (square q a)
  rw [w]
  exact square _ _

/-- Restriction along `i` and the maps of test families over `a` and over `i ≫ a` form a pullback
square. -/
theorem restrict_map_square (w : f ≫ q = p) (a : T ⟶ B) (i : S ⟶ T) :
    IsPullback (restrict p a i) (map w (i ≫ a)) (map w a) (restrict q a i) := by
  exact IsPullback.of_bot (restrict_square p a i) rfl (restrict_square q a i)

end TestFamily
end SimplicialHoTT.Labelled
