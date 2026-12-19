/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# The discrete universe of small sets has no witness semantics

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
small type and an element. That display has no witness semantics (`isEmpty_witnessSemantics`).

Suppose `W` is one. Constant simplicial sets are Kan complexes and `W.pair` is a Kan fibration, so
the witness object `W.W` is a Kan complex, and Whitehead's theorem over the point
(`Labelled.nonempty_biInverse_iff_weakEquivalence`) gives `W.refl` a homotopy inverse with
homotopies. One of them gives an edge of `W.W` from a reflexivity point to the point that decodes
to the swap of the two-element fibre. Decoded over `Δ[1]`, the edge is a map of constant families
that restricts at one vertex to the swap and at the other to the identity (`WitnessObject.natural`
and `WitnessObject.decode_refl`). A map of constant families over `Δ[1]` is constant along `Δ[1]`,
so the swap would be the identity.

## Main definitions

* `DiscreteUniverse.codes`: the constant simplicial set on small types.
* `DiscreteUniverse.elements`: the constant simplicial set on pairs of a small type and an
  element of it.
* `DiscreteUniverse.display`: the projection of a pair to its type.

## Main results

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

/-- The code of the two-element type `ULift Bool`. -/
private abbrev two : codes.{u} _⦋0⦌ := ULift.{u} Bool

/-- The constant simplicial set on two points, the fibre of `display` over the code `two`. -/
private abbrev fibre : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)

/-- The inclusion of `fibre` into `elements`, onto the pairs over the code `two`. -/
private abbrev incl : fibre.{u} ⟶ elements.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun x ↦ ⟨ULift.{u} Bool, ⟨x.down⟩⟩)

/-- The swap of the two points of `fibre`. -/
private abbrev swap : fibre.{u} ⟶ fibre.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun x ↦ ⟨!x.down⟩)

/-- Over any base `B`, the projection `fibre ⊗ B ⟶ B` presents the constant code `two`: it is a
pullback of `display` along the constant map at `two`. -/
private theorem isPullback (B : SSet.{u + 1}) :
    IsPullback (fst fibre B ≫ incl) (snd fibre B) display (SSet.const two) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff ..).mpr ⟨rfl, ?_, ?_⟩
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨h, e⟩
    have h' : (⟨ULift.{u} Bool, ⟨x.down⟩⟩ : Σ X : Type u, X) = ⟨ULift.{u} Bool, ⟨y.down⟩⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, ULift.up.injEq, true_and] at h'
    exact Prod.ext (ULift.ext _ _ h') e
  · rintro ⟨X, y⟩ b e
    change X = ULift.{u} Bool at e
    subst e
    exact ⟨(⟨y.down⟩, b), rfl, rfl⟩

/-- A map from a standard simplex to a constant simplicial set is constant: its composites with
any two maps into the standard simplex agree. -/
private theorem comp_eq_comp {ι : Type u} {X : SSet.{u}} {n : ℕ}
    (h : Δ[n] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) (f g : X ⟶ Δ[n]) :
    f ≫ h = g ≫ h := by
  have e (m : SimplexCategoryᵒᵖ) (x : Δ[n].obj m) :
      (h.app m x : ι) = (SSet.yonedaEquiv h : ι) := by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply h]
    rfl
  ext m x
  change (h.app m (f.app m x) : ι) = h.app m (g.app m x)
  rw [e, e]

/-- The display of the discrete universe of small sets has no witness semantics. A witness
semantics `W` would give an edge of `W.W` from a reflexivity point to the point that decodes to the
swap of a two-element fibre. Decoded over `Δ[1]`, the edge would be a map of constant families
that is the identity at one vertex and the swap at the other, but such a map is constant along
`Δ[1]`. -/
theorem isEmpty_witnessSemantics : IsEmpty (WitnessSemantics display.{u}) := by
  refine ⟨fun W ↦ ?_⟩
  -- `W.W` is a Kan complex, and Whitehead's theorem over the point gives `W.refl` a homotopy
  -- inverse `d.rightInv` with a homotopy `d.right` from `d.rightInv ≫ W.refl` to the identity.
  have := W.fibration
  have : IsFibrant (codes.{u} ⨯ codes.{u}) :=
    isFibrant_of_fibration (prod.snd : codes.{u} ⨯ codes.{u} ⟶ codes.{u})
  have : IsFibrant W.W := isFibrant_of_fibration W.pair
  obtain ⟨d⟩ := (Labelled.nonempty_biInverse_iff_weakEquivalence (terminal.from codes.{u})
    (terminal.from W.W) W.refl (terminal.comp_from _)).mpr W.weak
  -- The constant families with fibre `fibre` over `Δ[0]` and over `Δ[1]` present the code `two`.
  have P₀ := isPullback.{u} Δ[0]
  have P₁ := isPullback.{u} Δ[1]
  -- The swap of the fibre over `Δ[0]`, with itself as both inverses and constant homotopies.
  have hw : swap.{u} ≫ swap = 𝟙 _ := by
    ext n ⟨b⟩
    cases b <;> rfl
  let σ : fibre.{u} ⊗ Δ[0] ⟶ fibre ⊗ Δ[0] := swap ▷ Δ[0]
  have hσ : σ ≫ σ = 𝟙 _ := by
    rw [← comp_whiskerRight, hw, id_whiskerRight]
  let swapData : Labelled.BiInverse (snd fibre.{u} Δ[0]) (snd fibre Δ[0]) σ :=
    { over := whiskerRight_snd _ _
      leftInv := σ
      leftInv_over := whiskerRight_snd _ _
      left := ⟨.mk' (fst _ Δ[1]) (by rw [SSet.ι₀_fst, hσ]) (SSet.ι₁_fst _), rfl⟩
      rightInv := σ
      rightInv_over := whiskerRight_snd _ _
      right := ⟨.mk' (fst _ Δ[1]) (by rw [SSet.ι₀_fst, hσ]) (SSet.ι₁_fst _), rfl⟩ }
  -- The point `s` of `W.W` that decodes to the swap, and the edge `γ` that `d.right` gives at
  -- `s`, from a reflexivity point to `s`.
  let s := (W.decode P₀ P₀).symm ⟨σ, swapData⟩
  have hs : W.decode P₀ P₀ s = ⟨σ, swapData⟩ := Equiv.apply_symm_apply _ _
  let γ : Δ[1] ⟶ W.W :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ s.1) (𝟙 Δ[1]) ≫ d.right.homotopy.h
  have γ₀ : SSet.stdSimplex.δ 1 ≫ γ = s.1 ≫ d.rightInv ≫ W.refl := by
    have : SSet.stdSimplex.δ 1 ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ s.1)
        (𝟙 Δ[1]) = s.1 ≫ SSet.ι₀ := by
      rw [comp_lift, ← Category.assoc, SSet.stdSimplex.ext₀ (f := _ ≫ _) (g := 𝟙 _),
        Category.id_comp, Category.comp_id, SSet.stdSimplex.δ_one_eq_const]
      rfl
    rw [← Category.assoc, this, Category.assoc, d.right.homotopy.h₀]
  have γ₁ : SSet.stdSimplex.δ 0 ≫ γ = s.1 := by
    have : SSet.stdSimplex.δ 0 ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ s.1)
        (𝟙 Δ[1]) = s.1 ≫ SSet.ι₁ := by
      rw [comp_lift, ← Category.assoc, SSet.stdSimplex.ext₀ (f := _ ≫ _) (g := 𝟙 _),
        Category.id_comp, Category.comp_id, SSet.stdSimplex.δ_zero_eq_const]
      rfl
    rw [← Category.assoc, this, Category.assoc, d.right.homotopy.h₁, Category.comp_id]
  -- Maps from `Δ[1]` to the codes are constant, so `γ` lies over the constant pair of codes at
  -- `two`, and it starts at the reflexivity point at `two`.
  have const₁ (g : Δ[1] ⟶ codes.{u}) (hg : SSet.stdSimplex.δ 0 ≫ g = SSet.const two) :
      g = SSet.const two := by
    have := comp_eq_comp g (𝟙 _)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ SSet.stdSimplex.δ 0)
    rw [Category.id_comp, Category.assoc, hg] at this
    exact this
  have hγ : γ ≫ W.pair = prod.lift (SSet.const two) (SSet.const two) := by
    have e : SSet.stdSimplex.δ 0 ≫ γ ≫ W.pair = prod.lift (SSet.const two) (SSet.const two) := by
      rw [← Category.assoc, γ₁]
      exact s.2
    apply prod.hom_ext
    · rw [prod.lift_fst]
      apply const₁
      rw [Category.assoc, reassoc_of% e, prod.lift_fst]
    · rw [prod.lift_snd]
      apply const₁
      rw [Category.assoc, reassoc_of% e, prod.lift_snd]
  have hc : s.1 ≫ d.rightInv = SSet.const two := by
    have e : SSet.stdSimplex.δ 1 ≫ γ ≫ W.pair ≫ prod.fst = SSet.const two := by
      rw [reassoc_of% hγ, prod.lift_fst, SSet.comp_const]
    rw [reassoc_of% γ₀, ← Category.assoc W.refl, W.refl_pair, prod.lift_fst,
      Category.comp_id] at e
    exact e
  have hr : SSet.stdSimplex.δ 1 ≫ γ = SSet.const two ≫ W.refl := by
    rw [γ₀, reassoc_of% hc]
  -- Decoded over `Δ[1]`, `γ` restricts at the vertex `0` to the identity and at the vertex `1`
  -- to the swap.
  have n₀ := (W.natural P₀ P₀ P₁ P₁
    ⟨SSet.const two ≫ W.refl, by rw [Category.assoc, W.refl_pair, prod.comp_lift,
      Category.comp_id]⟩ ⟨γ, hγ⟩ (SSet.stdSimplex.δ 1)
    (fibre ◁ SSet.stdSimplex.δ 1) (fibre ◁ SSet.stdSimplex.δ 1)
    (whiskerLeft_fst_assoc _ _ _) (whiskerLeft_snd _ _) (whiskerLeft_fst_assoc _ _ _)
    (whiskerLeft_snd _ _) hr).1
  have n₁ := (W.natural P₀ P₀ P₁ P₁ s ⟨γ, hγ⟩ (SSet.stdSimplex.δ 0)
    (fibre ◁ SSet.stdSimplex.δ 0) (fibre ◁ SSet.stdSimplex.δ 0)
    (whiskerLeft_fst_assoc _ _ _) (whiskerLeft_snd _ _) (whiskerLeft_fst_assoc _ _ _)
    (whiskerLeft_snd _ _) γ₁).1
  rw [W.decode_refl P₀] at n₀
  rw [hs] at n₁
  -- That decoding is a map of constant families over `Δ[1]`, so it is constant along `Δ[1]`: on
  -- the point `true` of the fibre, the swap would agree with the identity.
  let x : fibre.{u} _⦋0⦌ := ⟨true⟩
  let ℓ : Δ[1] ⟶ fibre.{u} ⊗ Δ[1] := lift (SSet.const x) (𝟙 Δ[1])
  let pt : Δ[0] ⟶ fibre.{u} ⊗ Δ[0] := lift (SSet.const x) (𝟙 Δ[0])
  have hℓ (k : Fin 2) : SSet.stdSimplex.δ k ≫ ℓ = pt ≫ (fibre ◁ SSet.stdSimplex.δ k) := by
    rw [comp_lift, lift_whiskerLeft, SSet.comp_const, Category.comp_id, Category.id_comp]
  have key := comp_eq_comp (ℓ ≫ (W.decode P₁ P₁ ⟨γ, hγ⟩).1 ≫ fst fibre Δ[1])
    (SSet.stdSimplex.δ 0) (SSet.stdSimplex.δ 1)
  rw [reassoc_of% (hℓ 0), reassoc_of% (hℓ 1), ← reassoc_of% n₁, ← reassoc_of% n₀,
    whiskerLeft_fst, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc,
    lift_fst, SSet.const_comp] at key
  have := congrArg SSet.yonedaEquiv key
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  exact Bool.false_ne_true (congrArg ULift.down this)

end SimplicialHoTT.DiscreteUniverse
