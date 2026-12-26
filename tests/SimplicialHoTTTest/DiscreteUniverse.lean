/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DiscreteSets

/-!
# Discrete universes of sets have no witness semantics

The univalence criterion `Bridge M` consists of a `WitnessSemantics` for the display of `M`: a
witness object, which represents bi-inverse data between the families presented over pairs of
codes, naturally in the base, whose map `pair` to the pairs of codes is a Kan fibration and whose
reflexivity `refl` is a weak equivalence. In sets, with all maps as displays, the universe of small
sets and the trivial interval (Awodey–Hua, Example 3.1), Π, Σ, a universe and path types are
present, yet the only path from a two-element set to itself is reflexivity, while the swap is an
automorphism of it.

This module proves that the image of that universe in simplicial sets fails the criterion. The
discrete universe of small sets is `codes`, the constant simplicial set on small types, with the
display `display : elements ⟶ codes`, the projection from the constant simplicial set on pairs of a
small type and an element. That display has no witness semantics (`isEmpty_witnessSemantics`). The
argument needs only a code with two different elements, so it applies to every map of constant
simplicial sets given by a map of sets `f : T ⟶ S` that is not injective
(`isEmpty_witnessSemantics_of_not_injective`). `SimplicialHoTTTest.DiscreteTower` uses it for the
universes of sets below inaccessible cardinals.

Suppose `W` is a witness semantics for such a map. Constant simplicial sets are Kan complexes and
`W.pair` is a Kan fibration, so the witness object `W.W` is a Kan complex, and Whitehead's theorem
over the point (`Labelled.nonempty_biInverse_iff_weakEquivalence`) gives `W.refl` a homotopy inverse
with homotopies. One of them gives an edge of `W.W` from a reflexivity point to the point that
decodes to the swap of two elements of a fibre of `f`. Decoded over `Δ[1]`, the edge is a map of
constant families that restricts at one vertex to the swap and at the other to the identity
(`WitnessObject.natural` and `WitnessObject.decode_refl`). A map of constant families over `Δ[1]`
is constant along `Δ[1]`, so the swap would be the identity.

## Main definitions

* `DiscreteUniverse.codes`: the constant simplicial set on small types.
* `DiscreteUniverse.elements`: the constant simplicial set on pairs of a small type and an
  element of it.
* `DiscreteUniverse.display`: the projection of a pair to its type.

## Main results

* `DiscreteUniverse.isEmpty_witnessSemantics_of_not_injective`: the map of constant simplicial sets
  given by a map of sets that is not injective has no witness semantics.
* `DiscreteUniverse.isEmpty_witnessSemantics`: the display of the discrete universe of small sets
  has no witness semantics.

## References

* S. Awodey, J. Hua, *Path types in algebraic type theory*, arXiv:2601.06567, Example 3.1.
-/

universe u

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
open CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen Simplicial

noncomputable section

namespace SimplicialHoTT.DiscreteUniverse

/-- The discrete universe of small sets: the constant simplicial set on `Type u`. -/
abbrev codes : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (Type u)

/-- The constant simplicial set on pairs of a small type and an element of it. -/
abbrev elements : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (Σ X : Type u, X)

/-- The display of the discrete universe of small sets: the projection of a pair to its type. It
is the image of the universe of small sets of the set model under the constant simplicial set
functor. -/
abbrev display : elements.{u} ⟶ codes.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾Sigma.fst)

section Fibre

variable {S T : Type u} (f : T ⟶ S) (s : S)

/-- The constant simplicial set on the fibre of `f` over `s`. -/
private abbrev fibre : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj {t : T // f t = s}

/-- The inclusion of the fibre of `f` over `s`. -/
private abbrev incl : fibre f s ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾Subtype.val)

/-- The constant map at the code `s`. -/
private abbrev code (B : SSet.{u}) : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
  SSet.const (s : ((Functor.const SimplexCategoryᵒᵖ).obj S : SSet.{u}) _⦋0⦌)

/-- Over any base `B`, the projection `fibre f s ⊗ B ⟶ B` presents the constant code `s`: it is a
pullback of the map of constant simplicial sets given by `f` along the constant map at `s`. -/
private theorem isPullback (B : SSet.{u}) :
    IsPullback (fst (fibre f s) B ≫ incl f s) (snd (fibre f s) B)
      ((Functor.const SimplexCategoryᵒᵖ).map f) (code s B) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff ..).mpr ⟨?_, ?_, ?_⟩
  · ext ⟨x, b⟩
    exact x.2
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨h, e⟩
    exact Prod.ext (Subtype.ext h) e
  · intro t b e
    exact ⟨(⟨t, e⟩, b), rfl, rfl⟩

end Fibre

/-- If a map of sets `f` is not injective, the map of constant simplicial sets given by `f` has no
witness semantics. Let `t₀` and `t₁` be two elements of the fibre over `s`, and let the swap be the
automorphism of the fibre that exchanges them. A witness semantics `W` would give an edge of `W.W`
from a reflexivity point to the point that decodes to the swap. Decoded over `Δ[1]`, the edge would
be a map of constant families that is the identity at one vertex and the swap at the other, but
such a map is constant along `Δ[1]`. -/
theorem isEmpty_witnessSemantics_of_not_injective {S T : Type u} {f : T ⟶ S}
    (hf : ¬ Function.Injective f) :
    IsEmpty (WitnessSemantics ((Functor.const SimplexCategoryᵒᵖ).map f)) := by
  classical
  refine ⟨fun W ↦ ?_⟩
  -- The code `s`, its fibre and the swap of two points of the fibre.
  obtain ⟨t₁, t₀, h, ne⟩ := Function.not_injective_iff.mp hf
  let U : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S
  let s : S := f t₀
  let e : Equiv.Perm {t : T // f t = s} := Equiv.swap ⟨t₀, rfl⟩ ⟨t₁, h⟩
  let swap : fibre f s ⟶ fibre f s := (Functor.const SimplexCategoryᵒᵖ).map (↾e)
  -- `W.W` is a Kan complex, and Whitehead's theorem over the point gives `W.refl` a homotopy
  -- inverse `d.rightInv` with a homotopy `d.right` from `d.rightInv ≫ W.refl` to the identity.
  have := W.fibration
  have : IsFibrant (U ⨯ U) := isFibrant_of_fibration (prod.snd : U ⨯ U ⟶ U)
  have : IsFibrant W.W := isFibrant_of_fibration W.pair
  obtain ⟨d⟩ := (Labelled.nonempty_biInverse_iff_weakEquivalence (terminal.from U)
    (terminal.from W.W) W.refl (terminal.comp_from _)).mpr W.weak
  -- The constant families with fibre `fibre f s` over `Δ[0]` and over `Δ[1]` present the code `s`.
  have P₀ := isPullback f s Δ[0]
  have P₁ := isPullback f s Δ[1]
  -- The swap of the fibre over `Δ[0]`, with itself as both inverses and constant homotopies.
  have hw : swap ≫ swap = 𝟙 _ := by
    ext n x
    exact DFunLike.congr_fun (Equiv.swap_swap (α := {t : T // f t = s}) _ _) x
  let σ : fibre f s ⊗ Δ[0] ⟶ fibre f s ⊗ Δ[0] := swap ▷ Δ[0]
  have hσ : σ ≫ σ = 𝟙 _ := by
    rw [← comp_whiskerRight, hw, id_whiskerRight]
  let swapData : Labelled.BiInverse (snd (fibre f s) Δ[0]) (snd (fibre f s) Δ[0]) σ :=
    { over := whiskerRight_snd _ _
      leftInv := σ
      leftInv_over := whiskerRight_snd _ _
      left := ⟨.mk' (fst _ Δ[1]) (by rw [SSet.ι₀_fst, hσ]) (SSet.ι₁_fst _), rfl⟩
      rightInv := σ
      rightInv_over := whiskerRight_snd _ _
      right := ⟨.mk' (fst _ Δ[1]) (by rw [SSet.ι₀_fst, hσ]) (SSet.ι₁_fst _), rfl⟩ }
  -- The point `w` of `W.W` that decodes to the swap, and the edge `γ` that `d.right` gives at
  -- `w`, from a reflexivity point to `w`.
  let w := (W.decode P₀ P₀).symm ⟨σ, swapData⟩
  have hs : W.decode P₀ P₀ w = ⟨σ, swapData⟩ := Equiv.apply_symm_apply _ _
  let γ : Δ[1] ⟶ W.W :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ w.1) (𝟙 Δ[1]) ≫ d.right.homotopy.h
  have γ₀ : SSet.stdSimplex.δ 1 ≫ γ = w.1 ≫ d.rightInv ≫ W.refl := by
    have : SSet.stdSimplex.δ 1 ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ w.1)
        (𝟙 Δ[1]) = w.1 ≫ SSet.ι₀ := by
      rw [comp_lift, ← Category.assoc, SSet.stdSimplex.ext₀ (f := _ ≫ _) (g := 𝟙 _),
        Category.id_comp, Category.comp_id, SSet.stdSimplex.δ_one_eq_const]
      rfl
    rw [← Category.assoc, this, Category.assoc, d.right.homotopy.h₀]
  have γ₁ : SSet.stdSimplex.δ 0 ≫ γ = w.1 := by
    have : SSet.stdSimplex.δ 0 ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ w.1)
        (𝟙 Δ[1]) = w.1 ≫ SSet.ι₁ := by
      rw [comp_lift, ← Category.assoc, SSet.stdSimplex.ext₀ (f := _ ≫ _) (g := 𝟙 _),
        Category.id_comp, Category.comp_id, SSet.stdSimplex.δ_zero_eq_const]
      rfl
    rw [← Category.assoc, this, Category.assoc, d.right.homotopy.h₁, Category.comp_id]
  -- Maps from `Δ[1]` to the codes are constant, so `γ` lies over the constant pair of codes at
  -- `s`, and it starts at the reflexivity point at `s`.
  have const₁ (g : Δ[1] ⟶ U) (hg : SSet.stdSimplex.δ 0 ≫ g = code s Δ[0]) :
      g = code s Δ[1] :=
    (isDiscreteSSet_const S).hom_ext _ (SSet.stdSimplex.obj₀Equiv.symm 0) hg
  have hγ : γ ≫ W.pair = prod.lift (code s Δ[1]) (code s Δ[1]) := by
    have e : SSet.stdSimplex.δ 0 ≫ γ ≫ W.pair = prod.lift (code s Δ[0]) (code s Δ[0]) := by
      rw [← Category.assoc, γ₁]
      exact w.2
    apply prod.hom_ext
    · rw [prod.lift_fst]
      apply const₁
      rw [Category.assoc, reassoc_of% e, prod.lift_fst]
    · rw [prod.lift_snd]
      apply const₁
      rw [Category.assoc, reassoc_of% e, prod.lift_snd]
  have hc : w.1 ≫ d.rightInv = code s Δ[0] := by
    have e : SSet.stdSimplex.δ 1 ≫ γ ≫ W.pair ≫ prod.fst = code s Δ[0] := by
      rw [reassoc_of% hγ, prod.lift_fst, SSet.comp_const]
    rw [reassoc_of% γ₀, ← Category.assoc W.refl, W.refl_pair, prod.lift_fst,
      Category.comp_id] at e
    exact e
  have hr : SSet.stdSimplex.δ 1 ≫ γ = code s Δ[0] ≫ W.refl := by
    rw [γ₀, reassoc_of% hc]
  -- Decoded over `Δ[1]`, `γ` restricts at the vertex `0` to the identity and at the vertex `1`
  -- to the swap.
  have n₀ := (W.natural P₀ P₀ P₁ P₁
    ⟨code s Δ[0] ≫ W.refl, by rw [Category.assoc, W.refl_pair, prod.comp_lift,
      Category.comp_id]⟩ ⟨γ, hγ⟩ (SSet.stdSimplex.δ 1)
    (fibre f s ◁ SSet.stdSimplex.δ 1) (fibre f s ◁ SSet.stdSimplex.δ 1)
    (whiskerLeft_fst_assoc _ _ _) (whiskerLeft_snd _ _) (whiskerLeft_fst_assoc _ _ _)
    (whiskerLeft_snd _ _) hr).1
  have n₁ := (W.natural P₀ P₀ P₁ P₁ w ⟨γ, hγ⟩ (SSet.stdSimplex.δ 0)
    (fibre f s ◁ SSet.stdSimplex.δ 0) (fibre f s ◁ SSet.stdSimplex.δ 0)
    (whiskerLeft_fst_assoc _ _ _) (whiskerLeft_snd _ _) (whiskerLeft_fst_assoc _ _ _)
    (whiskerLeft_snd _ _) γ₁).1
  rw [W.decode_refl P₀] at n₀
  rw [hs] at n₁
  -- That decoding is a map of constant families over `Δ[1]`, so it is constant along `Δ[1]`: on
  -- the point `t₀` of the fibre, the swap would agree with the identity.
  let x : (fibre f s) _⦋0⦌ := (⟨t₀, rfl⟩ : {t : T // f t = s})
  let ℓ : Δ[1] ⟶ fibre f s ⊗ Δ[1] := lift (SSet.const x) (𝟙 Δ[1])
  let pt : Δ[0] ⟶ fibre f s ⊗ Δ[0] := lift (SSet.const x) (𝟙 Δ[0])
  have hℓ (k : Fin 2) : SSet.stdSimplex.δ k ≫ ℓ = pt ≫ (fibre f s ◁ SSet.stdSimplex.δ k) := by
    rw [comp_lift, lift_whiskerLeft, SSet.comp_const, Category.comp_id, Category.id_comp]
  have key := (isDiscreteSSet_const {t : T // f t = s}).comp_eq_comp
    (ℓ ≫ (W.decode P₁ P₁ ⟨γ, hγ⟩).1 ≫ fst (fibre f s) Δ[1])
    (SSet.stdSimplex.δ 0) (SSet.stdSimplex.δ 1)
  rw [reassoc_of% (hℓ 0), reassoc_of% (hℓ 1), ← reassoc_of% n₁, ← reassoc_of% n₀,
    whiskerLeft_fst, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc,
    lift_fst, SSet.const_comp] at key
  have := congrArg SSet.yonedaEquiv key
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  exact ne (congrArg Subtype.val ((Equiv.swap_apply_left _ _).symm.trans this))

/-- The display of the discrete universe of small sets has no witness semantics: the fibre over the
two-element type `ULift Bool` has two elements
(`isEmpty_witnessSemantics_of_not_injective`). -/
theorem isEmpty_witnessSemantics : IsEmpty (WitnessSemantics display.{u}) :=
  isEmpty_witnessSemantics_of_not_injective fun h ↦ by
    have : (⟨ULift.{u} Bool, ⟨true⟩⟩ : Σ X : Type u, X) = ⟨ULift.{u} Bool, ⟨false⟩⟩ := h rfl
    simp at this

end SimplicialHoTT.DiscreteUniverse
