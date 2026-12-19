/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.InverseData

/-!
# The simplicial set of bi-inverse data

Let `f : X ⟶ Y` be a map over `B`, with `w : f ≫ q = p`. The simplicial set
`InverseData.space w` represents inverse data for `f`. An `n`-simplex is a full witness over a
map from `Δ[n]` to the common base: inverse data over a parameter `Δ[n] ⟶ B`, with both inverses
and both homotopies. The projection `InverseData.forget w` to `B` records the parameter.
Evaluation on the generic simplex is inverse to restriction along every simplex of a test: maps
`T ⟶ space w` correspond to inverse data over `T` (`InverseData.sections`), naturally in `T`,
and maps over a fixed parameter to inverse data over that parameter
(`InverseData.sectionsOver`). This represents choices of inverse data before taking any image or
truncation.

## Main definitions

* `InverseData.space w`: the simplicial set of inverse data for `f`.
* `InverseData.forget w`: its projection to `B`.
* `InverseData.encode`: the classifying map of inverse data.
* `InverseData.generic w`: the generic inverse data over `space w`.
* `InverseData.decode`: the inverse data classified by a map, restricted from the generic ones.
* `InverseData.sections`, `InverseData.sectionsOver`: the representing bijections.

## Main results

* `InverseData.encode_forget`, `InverseData.decode_base`: the parameters correspond.
* `InverseData.encode_pull`, `InverseData.decode_pull`: both directions commute with restriction.
* `InverseData.decode_encode`, `InverseData.encode_decode`: the two directions are mutually
  inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

open TestFamily
namespace InverseData

/-- The standard simplex `Δ[n]`, for an object `n` of `SimplexCategoryᵒᵖ`. -/
abbrev simplex (n : SimplexCategoryᵒᵖ) := SSet.stdSimplex.{u}.obj n.unop

/-- The map `Δ[n] ⟶ T` that classifies an `n`-simplex `x` of `T`, by the Yoneda lemma. -/
def point {n : SimplexCategoryᵒᵖ} (x : T.obj n) : simplex n ⟶ T :=
  (SSet.yonedaEquiv (X := T) (n := n.unop)).symm x

/-- The generic `n`-simplex of `Δ[n]`, given by the identity of `[n]`. -/
def gen (n : SimplexCategoryᵒᵖ) : (simplex.{u} n).obj n :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

/-- The map classifying `x` sends the generic simplex to `x`. -/
@[simp] lemma point_gen {n : SimplexCategoryᵒᵖ} (x : T.obj n) :
    (point x).app n (gen n) = x := by
  change T.map (𝟙 n) x = x
  simp

/-- For `i : n ⟶ m`, the map `Δ[m] ⟶ Δ[n]` induced by `i` sends the generic simplex of `Δ[m]` to
the restriction along `i` of the generic simplex of `Δ[n]`. -/
lemma gen_map {n m : SimplexCategoryᵒᵖ} (i : n ⟶ m) :
    (SSet.stdSimplex.{u}.map i.unop).app m (gen m) = (simplex n).map i (gen n) := by
  apply SSet.stdSimplex.objEquiv.injective
  change 𝟙 m.unop ≫ i.unop = i.unop ≫ 𝟙 n.unop
  simp

/-- The simplicial set of inverse data for `f`: its `n`-simplices are inverse data over
parameters `Δ[n] ⟶ B`, and simplicial operators act by restriction along the corresponding maps
of standard simplices. -/
def space (w : f ≫ q = p) : SSet.{u} where
  obj n := InverseData w (simplex n)
  map i := ↾fun d => d.pull (SSet.stdSimplex.map i.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro d
    change d.pull (SSet.stdSimplex.map (𝟙 n.unop)) = d
    rw [CategoryTheory.Functor.map_id, pull_id]
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro d
    change d.pull (SSet.stdSimplex.map (j.unop ≫ i.unop)) =
      (d.pull (SSet.stdSimplex.map i.unop)).pull (SSet.stdSimplex.map j.unop)
    rw [CategoryTheory.Functor.map_comp, pull_comp]

/-- The projection to `B`: an `n`-simplex of `space w` goes to the `n`-simplex of `B` classified
by its parameter. -/
def forget (w : f ≫ q = p) : space w ⟶ B where
  app n := ↾fun d => d.base.app n (gen n)
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro d
    change d.base.app m ((SSet.stdSimplex.map i.unop).app m (gen m)) =
      B.map i (d.base.app n (gen n))
    rw [gen_map, NatTrans.naturality_apply]

variable {w : f ≫ q = p}

/-- The classifying map of inverse data `d` over `T`: an `n`-simplex `t` of `T` goes to the
restriction of `d` along `point t : Δ[n] ⟶ T`. -/
def encode (d : InverseData w T) : T ⟶ space w where
  app _ := ↾fun t => d.pull (point t)
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro t
    change d.pull (point (T.map i t)) = (d.pull (point t)).pull (SSet.stdSimplex.map i.unop)
    rw [pull_comp]
    unfold point
    rw [SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The classifying map of inverse data lies over their parameter. -/
@[simp] lemma encode_forget (d : InverseData w T) : d.encode ≫ forget w = d.base := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro t
  change d.base.app n ((point t).app n (gen n)) = d.base.app n t
  rw [point_gen]

/-- The classifying map of a restriction is the restricted classifying map. -/
lemma encode_pull (d : InverseData w T) (i : S ⟶ T) :
    (d.pull i).encode = i ≫ d.encode := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro t
  change (d.pull i).pull (point t) = d.pull (point (i.app n t))
  rw [pull_comp]
  unfold point
  rw [SSet.yonedaEquiv_symm_comp]

section Evaluation
variable (w : f ≫ q = p)

private def leftAt : obj q (forget w) ⟶ X where
  app n := ↾fun z => z.1.1.left.app n ⟨(gen n, z.1.2), z.2⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Eq.trans ?_ (z.1.1.left.naturality_apply i ⟨(gen n, z.1.2), z.2⟩)
    apply congrArg (fun v => z.1.1.left.app m v)
    apply Subtype.ext
    apply Prod.ext
    · exact gen_map i
    · rfl

private def rightAt : obj q (forget w) ⟶ X where
  app n := ↾fun z => z.1.1.right.app n ⟨(gen n, z.1.2), z.2⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Eq.trans ?_ (z.1.1.right.naturality_apply i ⟨(gen n, z.1.2), z.2⟩)
    apply congrArg (fun v => z.1.1.right.app m v)
    apply Subtype.ext
    apply Prod.ext
    · exact gen_map i
    · rfl

private def leftPath : obj p (forget w) ⊗ Δ[1] ⟶ X where
  app n := ↾fun z => z.1.1.1.H.homotopy.h.app n (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro z
    let v : (obj p z.1.1.1.base ⊗ Δ[1]).obj n := (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
    have h := z.1.1.1.H.homotopy.h.naturality_apply i v
    refine Eq.trans ?_ h
    apply congrArg (fun v => z.1.1.1.H.homotopy.h.app m v)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact gen_map i
    · rfl

private def rightPath : obj q (forget w) ⊗ Δ[1] ⟶ Y where
  app n := ↾fun z => z.1.1.1.K.homotopy.h.app n (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro z
    let v : (obj q z.1.1.1.base ⊗ Δ[1]).obj n := (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
    have h := z.1.1.1.K.homotopy.h.naturality_apply i v
    refine Eq.trans ?_ h
    apply congrArg (fun v => z.1.1.1.K.homotopy.h.app m v)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact gen_map i
    · rfl

/-- The generic pair of inverse functions and the generic interval maps: inverse data over
`space w`, with parameter `forget w`, whose inverses and homotopies at a simplex `d` of
`space w` are those of `d` at the generic simplex. -/
def generic : InverseData w (space w) where
  base := forget w
  left := leftAt w
  right := rightAt w
  left_over := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.left_over n)
      ⟨(gen n, z.1.2), z.2⟩
  right_over := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.right_over n)
      ⟨(gen n, z.1.2), z.2⟩
  H := by
    refine ⟨.mk' (leftPath w) ?_ ?_, ?_⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.H.homotopy.h₀ n)
        ⟨(gen n, z.1.2), z.2⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.H.homotopy.h₁ n)
        ⟨(gen n, z.1.2), z.2⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      let a : (obj p z.1.1.1.base ⊗ Δ[1]).obj n := (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.1.H.over n) a
  K := by
    refine ⟨.mk' (rightPath w) ?_ ?_, ?_⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.K.homotopy.h₀ n)
        ⟨(gen n, z.1.2), z.2⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.K.homotopy.h₁ n)
        ⟨(gen n, z.1.2), z.2⟩
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      let a : (obj q z.1.1.1.base ⊗ Δ[1]).obj n := (⟨(gen n, z.1.1.2), z.1.2⟩, z.2)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app z.1.1.1.K.over n) a

end Evaluation

/-- The inverse data over `T` classified by a map `g : T ⟶ space w`: the restriction of the
generic inverse data along `g`. -/
def decode (g : T ⟶ space w) : InverseData w T := (generic w).pull g

/-- The parameter of the decoded inverse data is `g ≫ forget w`, by definition. -/
@[simp] theorem decode_base (g : T ⟶ space w) :
    (decode g).base = g ≫ forget w := rfl

/-- Decoding commutes with restriction, by definition. -/
theorem decode_pull (g : T ⟶ space w) (i : S ⟶ T) :
    (decode g).pull i = decode (i ≫ g) := rfl

/-- Decoding the classifying map of inverse data recovers them. -/
@[simp] theorem decode_encode (d : InverseData w T) : decode d.encode = d := by
  apply InverseData.ext
  · exact encode_forget d
  · intro m t x a b
    apply congrArg (fun z => d.left.app m z)
    apply Subtype.ext
    apply Prod.ext
    · exact point_gen t
    · rfl
  · intro m t x a b
    apply congrArg (fun z => d.right.app m z)
    apply Subtype.ext
    apply Prod.ext
    · exact point_gen t
    · rfl
  · intro m t x a b s
    apply congrArg (fun z => d.H.homotopy.h.app m z)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact point_gen t
    · rfl
  · intro m t x a b s
    apply congrArg (fun z => d.K.homotopy.h.app m z)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact point_gen t
    · rfl

private theorem at_gen {m n : SimplexCategoryᵒᵖ} (t : (simplex.{u} n).obj m) :
    (SSet.stdSimplex.{u}.map (SSet.stdSimplex.objEquiv t)).app m (gen m) = t := by
  apply SSet.stdSimplex.objEquiv.injective
  exact Category.id_comp (SSet.stdSimplex.objEquiv t)

/-- The generic inverse data are classified by the identity of `space w`. -/
@[simp] theorem encode_generic (w : f ≫ q = p) :
    (generic w).encode = 𝟙 (space w) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro d
  change (generic w).pull (point (T := space w) (n := n) d) = d
  apply InverseData.ext
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg (fun z => d.base.app m z) (at_gen t)
  · intro m t x a b
    apply congrArg (fun z => d.left.app m z)
    apply Subtype.ext
    apply Prod.ext
    · exact at_gen t
    · rfl
  · intro m t x a b
    apply congrArg (fun z => d.right.app m z)
    apply Subtype.ext
    apply Prod.ext
    · exact at_gen t
    · rfl
  · intro m t x a b s
    apply congrArg (fun z => d.H.homotopy.h.app m z)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact at_gen t
    · rfl
  · intro m t x a b s
    apply congrArg (fun z => d.K.homotopy.h.app m z)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Prod.ext
    · exact at_gen t
    · rfl

/-- The classifying map of decoded inverse data is the original map. -/
@[simp] theorem encode_decode (g : T ⟶ space w) : (decode g).encode = g := by
  rw [decode, encode_pull, encode_generic, Category.comp_id]

/-- The representing bijection between maps `T ⟶ space w` and inverse data over `T`, natural by
`encode_pull` and `decode_pull`. -/
def sections (w : f ≫ q = p) (T : SSet.{u}) :
    (T ⟶ space w) ≃ InverseData w T :=
  ⟨decode, encode, encode_decode, decode_encode⟩

/-- The representing bijection over a fixed parameter `a : T ⟶ B`. Fix the base map while
retaining all data upstairs. -/
def sectionsOver (w : f ≫ q = p) (a : T ⟶ B) :
    {g : T ⟶ space w // g ≫ forget w = a} ≃ {d : InverseData w T // d.base = a} :=
  Equiv.subtypeEquiv (sections w T) fun _ => Iff.rfl

end InverseData
end SimplicialHoTT.Labelled
