/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# Equivalence extension, fibrancy of the universe and univalence

Tests for `equivalenceExtension`, `Direct.universe_kan`, `WitnessObject.pair_fibration`,
`WitnessObject.refl_weak`, `Bridge.univalence`, `Direct.univalence` and `Direct.univalenceAt`.

Except in the tests of univalence between levels, the cutoff is `κ = Cardinal.univ.{0, 1}`,
inaccessible by `Cardinal.IsInaccessible.univ`, so the simplicial sets live at universe level
`1`. The other instances are built from the discrete simplicial set `𝔻` on two points, a Kan
complex (`SSet.kanComplex_const`), from the nerve `𝕁` of the codiscrete groupoid on two objects,
a Kan complex (`CategoryTheory.nerve.kanComplex`) whose map to the point is shown here to be a
trivial fibration, from the universal family of `κ`-small Kan fibrations, and from the direct
classifier at `κ`.

Hypotheses left as variables, per theorem:
* `equivalenceExtension`: none.
* `Direct.universe_kan`: none.
* `WitnessObject.pair_fibration`: none.
* `WitnessObject.refl_weak`: none.
* `Bridge.univalence`: none.
* `Direct.univalence`: none.
* `Direct.univalenceAt`: the sequence of cutoffs `K : Cutoffs`, a strictly increasing sequence
  `ℕ → Cardinal.{v}` of inaccessible cardinals in a single universe. Lean's universe hierarchy
  provides the inaccessible `Cardinal.univ.{w, v}` for each of the finitely many levels `w < v`
  (`Cardinal.IsInaccessible.univ`), but not an infinite sequence of inaccessibles in one
  universe, so this hypothesis cannot be discharged in Lean. The levels `i < j` are discharged,
  as `0 < 1` and as `0 < 2`. The two-level form `Direct.univalenceTerm` needs only two
  inaccessibles in one universe; it is tested with `Cardinal.univ.{0, 2} < Cardinal.univ.{1, 2}`.
-/

universe u

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen Simplicial

noncomputable section

/-- The discrete simplicial set on two points at universe level `1`, a Kan complex by
`SSet.kanComplex_const`. -/
local macro "𝔻" : term =>
  `(((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{1} Bool) : SSet.{1}))

/-- The nerve of the codiscrete groupoid on two objects at universe level `1`, a Kan complex by
`CategoryTheory.nerve.kanComplex`. -/
local macro "𝕁" : term => `((nerve (Codiscrete (ULift.{1} Bool)) : SSet.{1}))

/-! ## `equivalenceExtension` at `κ = Cardinal.univ.{0, 1}`

The monomorphism is the boundary inclusion `∂Δ[1] ⟶ Δ[1]` and the `κ`-small Kan fibration is the
projection `𝔻 ⨯ Δ[1] ⟶ Δ[1]`, whose fibres have two elements in each degree. The square is the
pullback square of that projection along the boundary; its corner `𝕋` has two vertices over each
vertex of `Δ[1]`. An `n`-simplex of `𝕁` amounts to a family of `n + 1` vertices, so every map into
`𝕁` extends along every monomorphism, by extending its values on vertices, and the map from `𝕁`
to the point is a trivial fibration.

In the first test the weak equivalence is the projection to `𝕋` of the subcomplex `𝕐` of
`𝕋 ⨯ 𝕁` whose simplices have `𝕁`-component `false` at each vertex over the vertex `1` of `Δ[1]`:
all of `𝕋 ⨯ 𝕁` over the vertex `0`, and `𝕋 ⨯ {false}` over the vertex `1`. Extending values on
vertices in the same way shows that this projection is a trivial fibration. Over the two
vertices of `∂Δ[1]` the fibres of `𝕐` are `𝔻 ⨯ 𝕁` and `𝔻` up to isomorphism, with four and two
vertices. Since the square in the conclusion is a pullback, they are also the fibres of
`g ≫ prod.snd` over the two endpoints of `Δ[1]`, so `g ≫ prod.snd` is not, up to isomorphism, a
product projection `F ⨯ Δ[1] ⟶ Δ[1]`. The second test shows that, unlike the weak equivalence of
the third test, this one is not, up to isomorphism over `𝕋`, a product projection `𝕋 ⨯ F ⟶ 𝕋`.
An extension can also be written down directly, without the theorem: the subcomplex of
`(𝔻 ⨯ Δ[1]) ⨯ 𝕁` cut out by the same condition, whose projection to `𝔻 ⨯ Δ[1]` is a trivial
fibration by the same argument.

The third test is degenerate. Its weak equivalence is the projection `𝕋 ⨯ 𝕁 ⟶ 𝕋`, the
restriction to `𝕋` of the projection `(𝔻 ⨯ Δ[1]) ⨯ 𝕁 ⟶ 𝔻 ⨯ Δ[1]`, which is already a weak
equivalence whose composite with the projection to `Δ[1]` is a `κ`-small Kan fibration. So the
conclusion also follows directly, with `G = (𝔻 ⨯ Δ[1]) ⨯ 𝕁`, and the test shows only that the
hypotheses hold together for a weak equivalence that is not an isomorphism, as the fourth test
checks. -/

/-- The corner of the pullback square of the projection `𝔻 ⨯ Δ[1] ⟶ Δ[1]` along the boundary
inclusion `∂Δ[1] ⟶ Δ[1]`. -/
local macro "𝕋" : term => `((pullback (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1]) ∂Δ[1].ι : SSet.{1}))

/-- The subcomplex of `𝕋 ⨯ 𝕁` of the simplices whose `𝕁`-component is `false` at each vertex
over the vertex `1` of `Δ[1]`. -/
local macro "𝕐" : term =>
  `(({  obj n := {x | ∀ k, SSet.stdSimplex.asOrderHom
          ((prod.fst ≫ pullback.snd _ _ ≫ ∂Δ[1].ι : 𝕋 ⨯ 𝕁 ⟶ Δ[1]).app n x) k = 1 →
            (((prod.snd : 𝕋 ⨯ 𝕁 ⟶ 𝕁).app n x).obj k).as = ⟨false⟩}
        map θ x hx k hk := by
          rw [NatTrans.naturality_apply] at hk ⊢
          exact hx _ hk } : SSet.Subcomplex (𝕋 ⨯ 𝕁)))

example :
    let Y := 𝕐
    ∃ (G : SSet.{1}) (a : (Y : SSet.{1}) ⟶ G) (g : G ⟶ 𝔻 ⨯ Δ[1]),
      IsPullback a (Y.ι ≫ prod.fst) g (pullback.fst _ _) ∧
        KanBelow Cardinal.univ.{0, 1} (g ≫ prod.snd) ∧ WeakEquivalence g := by
  intro Y
  have hκ := Cardinal.IsInaccessible.univ.{0, 1}
  -- The projection `Y ⟶ 𝕋` lifts against a monomorphism `i`: extend the values on vertices of
  -- the `𝕁`-component along `i`, by `false` elsewhere. A vertex in the image of `i` that lies
  -- over the vertex `1` of `Δ[1]` has the value `false`, since its preimage maps into `Y`.
  have hY : (MorphismProperty.monomorphisms SSet.{1}).rlp (Y.ι ≫ prod.fst) := by
    intro K L i (_ : Mono i)
    refine ⟨fun {a b} sq => ?_⟩
    have inj : Function.Injective (i.app (Opposite.op ⦋0⦌)) :=
      (mono_iff_injective _).mp inferInstance
    let v : L _⦋0⦌ → ULift.{1} Bool :=
      Function.extend (i.app _)
        (fun x => (((prod.snd : 𝕋 ⨯ 𝕁 ⟶ 𝕁).app _ (a.app _ x).1).obj 0).as) (fun _ => ⟨false⟩)
    let c : L ⟶ 𝕁 :=
      { app n := ↾fun σ => Codiscrete.functor fun k => v (L.map (⦋0⦌.const n.unop k).op σ)
        naturality n m θ := by
          ext σ k
          change (v (L.map (⦋0⦌.const m.unop k).op (L.map θ σ))).down =
            (v (L.map (⦋0⦌.const n.unop (θ.unop.toOrderHom k)).op σ)).down
          rw [← Functor.map_comp_apply, ← SimplexCategory.const_comp]
          rfl }
    let l : L ⟶ Y := SSet.Subcomplex.lift (prod.lift b c) (by
      rintro n _ ⟨σ, rfl⟩ k hk
      rw [← NatTrans.comp_app_apply, prod.lift_fst_assoc] at hk
      rw [← NatTrans.comp_app_apply, prod.lift_snd]
      change v (L.map (⦋0⦌.const n.unop k).op σ) = ⟨false⟩
      by_cases hσ : ∃ y, i.app _ y = L.map (⦋0⦌.const n.unop k).op σ
      · obtain ⟨y, hy⟩ := hσ
        rw [← hy]
        change Function.extend (i.app _) _ _ (i.app _ y) = _
        rw [inj.extend_apply]
        apply (a.app _ y).2 0
        have e : ((a ≫ Y.ι ≫ prod.fst) ≫ pullback.snd _ _ ≫ ∂Δ[1].ι).app _ y =
            (b ≫ pullback.snd _ _ ≫ ∂Δ[1].ι).app _ (L.map (⦋0⦌.const n.unop k).op σ) := by
          rw [sq.w, ← hy]
          rfl
        rw [NatTrans.naturality_apply] at e
        change SSet.stdSimplex.asOrderHom
          (((a ≫ Y.ι ≫ prod.fst) ≫ pullback.snd _ _ ≫ ∂Δ[1].ι).app _ y) 0 = 1
        rw [e]
        exact hk
      · change Function.extend (i.app _) _ _ _ = _
        rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ => hσ ⟨y, hy⟩)])
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono Y.ι).mp
      rw [Category.assoc]
      change i ≫ prod.lift b c = a ≫ Y.ι
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.assoc]
        exact sq.w.symm
      · rw [Category.assoc, prod.lift_snd, Category.assoc]
        ext n σ k
        change (v (L.map (⦋0⦌.const n.unop k).op (i.app n σ))).down = _
        rw [← NatTrans.naturality_apply]
        change (Function.extend (i.app _) _ (fun _ => (⟨false⟩ : ULift.{1} Bool))
          (i.app _ _)).down = _
        rw [inj.extend_apply, NatTrans.naturality_apply a]
        change (((prod.snd : 𝕋 ⨯ 𝕁 ⟶ 𝕁).app _
          ((𝕋 ⨯ 𝕁).map (⦋0⦌.const n.unop k).op (a.app n σ).1)).obj 0).as.down = _
        rw [NatTrans.naturality_apply]
        rfl
    · rw [← Category.assoc]
      change prod.lift b c ≫ prod.fst = b
      exact prod.lift_fst _ _
  rw [← SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
    mem_trivialFibrations_iff] at hY
  obtain ⟨_, hf⟩ := hY
  -- The maps from `𝔻` and `𝕁` to the point are Kan fibrations with finite fibres.
  have h𝔻 : KanBelow Cardinal.univ.{0, 1} (terminal.from 𝔻) :=
    ⟨inferInstance, fun _ _ => (Cardinal.mk_subtype_le _).trans_lt
      ((Cardinal.lt_aleph0_of_finite (ULift.{1} Bool)).trans hκ.aleph0_lt)⟩
  have h𝕁 : KanBelow Cardinal.univ.{0, 1} (terminal.from 𝕁) := by
    refine ⟨inferInstance, fun n _ => ?_⟩
    have : Finite ((𝕁).obj n) := Finite.of_equiv _ (Codiscrete.equivFun (n := n.unop.len)).symm
    exact (Cardinal.mk_subtype_le _).trans_lt
      ((Cardinal.lt_aleph0_of_finite _).trans hκ.aleph0_lt)
  have hp : KanBelow Cardinal.univ.{0, 1} (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1]) :=
    KanBelow.baseChange (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit _)
      terminalIsTerminal) h𝔻
  have h := IsPullback.of_hasPullback (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1]) ∂Δ[1].ι
  have hT : IsPullback (prod.snd : 𝕋 ⨯ 𝕁 ⟶ 𝕁) prod.fst (terminal.from 𝕁) (terminal.from _) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit _) terminalIsTerminal).flip
  -- The fibres of the inclusion of `Y` have at most one element.
  have hs : Labelled.SmallMap Cardinal.univ.{0, 1} (Y.ι ≫ prod.fst) :=
    KanBelow.smallMap_comp hκ _ _ (fun _ _ => (Cardinal.le_one_iff_subsingleton.mpr
      ⟨fun y y' => Subtype.ext (Subtype.ext (y.2.trans y'.2.symm))⟩).trans_lt
        (Cardinal.one_lt_aleph0.trans hκ.aleph0_lt)) (KanBelow.baseChange hT h𝕁).2
  exact equivalenceExtension hκ h hp _ hf
    (KanBelow.comp hκ _ _ ⟨inferInstance, hs⟩ (KanBelow.baseChange h hp))

example :
    let Y := 𝕐
    ¬ ∃ (F : SSet.{1}) (e : (Y : SSet.{1}) ≅ 𝕋 ⨯ F), e.hom ≫ prod.fst = Y.ι ≫ prod.fst := by
  intro Y ⟨F, e, he⟩
  -- Vertices of `𝕋` over the vertices `0` and `1` of `Δ[1]`, and the two vertices of `𝕁`.
  obtain ⟨t₀, ht₀⟩ : ∃ t : Δ[0] ⟶ 𝕋, t ≫ pullback.snd _ _ ≫ ∂Δ[1].ι = SSet.stdSimplex.δ 1 :=
    ⟨pullback.lift (prod.lift (SSet.const ⟨false⟩) (SSet.stdSimplex.δ 1)) (SSet.boundary.ι 1)
      ((prod.lift_snd _ _).trans (SSet.boundary.ι_ι 1).symm),
      (pullback.lift_snd_assoc _ _ _ _).trans (SSet.boundary.ι_ι 1)⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t : Δ[0] ⟶ 𝕋, t ≫ pullback.snd _ _ ≫ ∂Δ[1].ι = SSet.stdSimplex.δ 0 :=
    ⟨pullback.lift (prod.lift (SSet.const ⟨false⟩) (SSet.stdSimplex.δ 0)) (SSet.boundary.ι 0)
      ((prod.lift_snd _ _).trans (SSet.boundary.ι_ι 0).symm),
      (pullback.lift_snd_assoc _ _ _ _).trans (SSet.boundary.ι_ι 0)⟩
  let x (b : Bool) : (𝕁) _⦋0⦌ := Codiscrete.equivFun.symm fun _ => ⟨b⟩
  -- Over `t₁`, `Y` has at most one vertex.
  have h₁ (ψ ψ' : Δ[0] ⟶ Y) (hψ : ψ ≫ Y.ι ≫ prod.fst = t₁) (hψ' : ψ' ≫ Y.ι ≫ prod.fst = t₁) :
      ψ = ψ' := by
    have h (ψ : Δ[0] ⟶ Y) (hψ : ψ ≫ Y.ι ≫ prod.fst = t₁) :
        ψ ≫ Y.ι ≫ prod.snd = SSet.const (x false) := by
      have hb (k : Fin 1) : SSet.stdSimplex.asOrderHom ((prod.fst ≫ pullback.snd _ _ ≫ ∂Δ[1].ι :
          𝕋 ⨯ 𝕁 ⟶ Δ[1]).app _ (SSet.yonedaEquiv ψ).1) k = 1 := by
        change SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv
          (ψ ≫ Y.ι ≫ prod.fst ≫ pullback.snd _ _ ≫ ∂Δ[1].ι)) k = 1
        rw [reassoc_of% hψ, ht₁, SSet.stdSimplex.δ_zero_eq_const]
        rfl
      apply SSet.yonedaEquiv.injective
      apply Codiscrete.equivFun.injective
      funext k
      exact (SSet.yonedaEquiv ψ).2 k (hb k)
    apply (cancel_mono Y.ι).mp
    apply prod.hom_ext
    · simp only [Category.assoc]
      rw [hψ, hψ']
    · simp only [Category.assoc]
      rw [h ψ hψ, h ψ' hψ']
  -- Over `t₀`, `Y` has the two vertices `(t₀, false)` and `(t₀, true)`.
  let φ (b : Bool) : Δ[0] ⟶ Y := SSet.Subcomplex.lift (prod.lift t₀ (SSet.const (x b))) (by
    rintro n _ ⟨σ, rfl⟩ k hk
    rw [← NatTrans.comp_app_apply, prod.lift_fst_assoc, ht₀,
      SSet.stdSimplex.δ_one_eq_const] at hk
    exact absurd hk (show (0 : Fin 2) ≠ 1 by decide))
  have hφ (b : Bool) : φ b ≫ Y.ι ≫ prod.fst = t₀ := by
    rw [← Category.assoc]
    exact prod.lift_fst _ _
  have hc (b : Bool) : φ b ≫ Y.ι ≫ prod.snd = SSet.const (x b) := by
    rw [← Category.assoc]
    exact prod.lift_snd _ _
  -- Through `e`, the components in `F` of `φ false` and `φ true` give two vertices of `Y` over
  -- `t₁`, which coincide; so the components agree, and then so do `φ false` and `φ true`.
  let u (b : Bool) : Δ[0] ⟶ F := φ b ≫ e.hom ≫ prod.snd
  have hψ (b : Bool) : (prod.lift t₁ (u b) ≫ e.inv) ≫ Y.ι ≫ prod.fst = t₁ := by
    rw [← he]
    simp
  have hu : u false = u true := by
    have := congrArg (· ≫ e.hom ≫ prod.snd) (h₁ _ _ (hψ false) (hψ true))
    simpa using this
  have hφ' : φ false = φ true := by
    apply (cancel_mono e.hom).mp
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, he, hφ, hφ]
    · exact hu
  have := (hc false).symm.trans ((congrArg (· ≫ Y.ι ≫ prod.snd) hφ').trans (hc true))
  exact Bool.false_ne_true
    (congrArg (fun f => (Codiscrete.equivFun (SSet.yonedaEquiv f) 0).down) this)

example :
    ∃ (G : SSet.{1}) (a : 𝕋 ⨯ 𝕁 ⟶ G) (g : G ⟶ 𝔻 ⨯ Δ[1]),
      IsPullback a prod.fst g (pullback.fst _ _) ∧
        KanBelow Cardinal.univ.{0, 1} (g ≫ prod.snd) ∧ WeakEquivalence g := by
  have hκ := Cardinal.IsInaccessible.univ.{0, 1}
  -- A map into `𝕁` extends along a monomorphism `i`: extend its values on vertices along `i`.
  have hJ : (MorphismProperty.monomorphisms SSet.{1}).rlp (terminal.from 𝕁) := by
    intro K L i (_ : Mono i)
    refine ⟨fun {a _} _ => ?_⟩
    have inj : Function.Injective (i.app (Opposite.op ⦋0⦌)) :=
      (mono_iff_injective _).mp inferInstance
    let v : L _⦋0⦌ → ULift.{1} Bool :=
      Function.extend (i.app _) (fun x => ((a.app _ x).obj 0).as) (fun _ => ⟨false⟩)
    let l : L ⟶ 𝕁 :=
      { app n := ↾fun σ => Codiscrete.functor fun k => v (L.map (⦋0⦌.const n.unop k).op σ)
        naturality n m θ := by
          ext σ k
          change (v (L.map (⦋0⦌.const m.unop k).op (L.map θ σ))).down =
            (v (L.map (⦋0⦌.const n.unop (θ.unop.toOrderHom k)).op σ)).down
          rw [← Functor.map_comp_apply, ← SimplexCategory.const_comp]
          rfl }
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := Subsingleton.elim _ _ }⟩⟩
    ext n σ k
    change (v (L.map (⦋0⦌.const n.unop k).op (i.app n σ))).down = _
    rw [← NatTrans.naturality_apply]
    dsimp only [v]
    rw [inj.extend_apply, NatTrans.naturality_apply]
    rfl
  -- The maps from `𝔻` and `𝕁` to the point are Kan fibrations with finite fibres.
  have h𝔻 : KanBelow Cardinal.univ.{0, 1} (terminal.from 𝔻) :=
    ⟨inferInstance, fun _ _ => (Cardinal.mk_subtype_le _).trans_lt
      ((Cardinal.lt_aleph0_of_finite (ULift.{1} Bool)).trans hκ.aleph0_lt)⟩
  have h𝕁 : KanBelow Cardinal.univ.{0, 1} (terminal.from 𝕁) := by
    refine ⟨inferInstance, fun n _ => ?_⟩
    have : Finite ((𝕁).obj n) := Finite.of_equiv _ (Codiscrete.equivFun (n := n.unop.len)).symm
    exact (Cardinal.mk_subtype_le _).trans_lt
      ((Cardinal.lt_aleph0_of_finite _).trans hκ.aleph0_lt)
  have hp : KanBelow Cardinal.univ.{0, 1} (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1]) :=
    KanBelow.baseChange (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit _)
      terminalIsTerminal) h𝔻
  have h := IsPullback.of_hasPullback (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1]) ∂Δ[1].ι
  -- The projection `𝕋 ⨯ 𝕁 ⟶ 𝕋` is a base change of the map from `𝕁` to the point.
  have hT : IsPullback (prod.snd : 𝕋 ⨯ 𝕁 ⟶ 𝕁) prod.fst (terminal.from 𝕁) (terminal.from _) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit _) terminalIsTerminal).flip
  have hf : WeakEquivalence (prod.fst : 𝕋 ⨯ 𝕁 ⟶ 𝕋) := by
    have := (MorphismProperty.monomorphisms SSet.{1}).rlp.of_isPullback hT hJ
    rw [← SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
      mem_trivialFibrations_iff] at this
    exact this.2
  exact equivalenceExtension hκ h hp prod.fst hf
    (KanBelow.comp hκ _ _ (KanBelow.baseChange hT h𝕁) (KanBelow.baseChange h hp))

example : ¬ IsIso (prod.fst : 𝕋 ⨯ 𝕁 ⟶ 𝕋) := by
  intro _
  -- A vertex of `𝕋`, and the two vertices of `𝕁`.
  let t : Δ[0] ⟶ 𝕋 :=
    pullback.lift (prod.lift (SSet.const ⟨false⟩) (SSet.stdSimplex.δ 0)) (SSet.boundary.ι 0)
      (by simp)
  let x (b : Bool) : (𝕁) _⦋0⦌ := Codiscrete.equivFun.symm fun _ => ⟨b⟩
  have h := congrArg (· ≫ prod.snd) ((cancel_mono prod.fst).mp
    ((prod.lift_fst t (SSet.const (x false))).trans (prod.lift_fst t (SSet.const (x true))).symm))
  simp only [prod.lift_snd] at h
  exact Bool.false_ne_true
    (congrArg (fun f => (Codiscrete.equivFun (SSet.yonedaEquiv f) 0).down) h)

/-! ## `Direct.universe_kan` at `κ = Cardinal.univ.{0, 1}`

With the Kan fibration of the universal family, the total space of that family is a Kan
complex too. -/

example :
    SSet.KanComplex (Labelled.universeSet Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType) :=
  Direct.universe_kan Cardinal.IsInaccessible.univ

example : SSet.KanComplex (Labelled.universal Cardinal.univ.{0, 1}).total := by
  have := Direct.universe_kan Cardinal.IsInaccessible.univ.{0, 1}
  have := Labelled.kan_projection Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType
  exact isFibrant_of_fibration (Labelled.universal Cardinal.univ.{0, 1}).proj

/-! ## `WitnessObject.pair_fibration`

First for the projection `𝔻 ⨯ Δ[1] ⟶ Δ[1]`, over a base that is not a Kan complex. Then for the
universal family at `κ = Cardinal.univ.{0, 1}`: its base is a Kan complex by
`Direct.universe_kan`, so the object of equivalences is a Kan complex. -/

example : Fibration (WitnessObject.ofDisplay (prod.snd : 𝔻 ⨯ Δ[1] ⟶ Δ[1])).pair :=
  WitnessObject.pair_fibration _

example :
    SSet.KanComplex (WitnessObject.ofDisplay (Labelled.universal Cardinal.univ.{0, 1}).proj).W := by
  have := Direct.universe_kan Cardinal.IsInaccessible.univ.{0, 1}
  have := Labelled.kan_projection Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType
  have := WitnessObject.pair_fibration (Labelled.universal Cardinal.univ.{0, 1}).proj
  have : IsFibrant (Labelled.universeSet Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType ⨯
      Labelled.universeSet Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType) :=
    isFibrant_of_fibration prod.snd
  exact isFibrant_of_fibration (WitnessObject.ofDisplay _).pair

/-! ## `WitnessObject.refl_weak` at `κ = Cardinal.univ.{0, 1}`

The witness object is the one built from the universal family. Together with
`WitnessObject.pair_fibration` it gives the witness semantics of that family. -/

example :
    WeakEquivalence (WitnessObject.ofDisplay (Labelled.universal Cardinal.univ.{0, 1}).proj).refl :=
  (WitnessObject.ofDisplay _).refl_weak Cardinal.IsInaccessible.univ

example : WitnessSemantics (Labelled.universal Cardinal.univ.{0, 1}).proj where
  toWitnessObject := WitnessObject.ofDisplay _
  fibration := by
    have := Labelled.kan_projection Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType
    exact WitnessObject.pair_fibration _
  weak := (WitnessObject.ofDisplay _).refl_weak Cardinal.IsInaccessible.univ

/-! ## `Bridge.univalence` for the direct classifier at `κ = Cardinal.univ.{0, 1}`

The bridge carries the witness semantics assembled from `WitnessObject.ofDisplay`,
`WitnessObject.pair_fibration` and `WitnessObject.refl_weak`. The left inverse of the resulting
bi-inverse lies over the pair of codes. -/

example :
    let M := (Direct.classifier Cardinal.univ.{0, 1} Cardinal.IsInaccessible.univ).ops
      Cardinal.IsInaccessible.univ
    let W : WitnessSemantics (Labelled.universal Cardinal.univ.{0, 1}).proj :=
      { toWitnessObject := WitnessObject.ofDisplay _
        fibration := by
          have := Labelled.kan_projection Cardinal.univ.{0, 1} Cardinal.univ.{0, 1}.ord.ToType
          exact WitnessObject.pair_fibration _
        weak := (WitnessObject.ofDisplay _).refl_weak Cardinal.IsInaccessible.univ }
    (Bridge.univalence (M := M) ⟨W⟩).leftInv ≫ M.codePaths.p = M.p M.interpretation.equivCode := by
  intro M W
  exact (Bridge.univalence (M := M) ⟨W⟩).leftInv_over

/-! ## `Direct.univalence` at `κ = Cardinal.univ.{0, 1}`

The path object of codes is good and the display of the type of equivalences is a pullback of
the Kan fibration of the classifier, so the bi-inverse makes the comparison a weak
equivalence. -/

example :
    WeakEquivalence ((Direct.classifier Cardinal.univ.{0, 1} Cardinal.IsInaccessible.univ).ops
      Cardinal.IsInaccessible.univ).comparison.hom := by
  let M := (Direct.classifier Cardinal.univ.{0, 1} Cardinal.IsInaccessible.univ).ops
    Cardinal.IsInaccessible.univ
  have : Fibration M.codePaths.p := M.codePaths_good.fibration_p
  have : Fibration (M.p M.interpretation.equivCode) :=
    (fibration_iff _).mpr (kan.baseChange (M.square _) ((fibration_iff _).mp M.D.fib))
  exact (Direct.univalence Cardinal.IsInaccessible.univ).weakEquivalence

/-! ## `Direct.univalenceAt` between the levels `0 < 1` and `0 < 2` of a variable `K : Cutoffs`

The univalence term decodes to the bi-inverse of the higher comparison. Between the levels
`0 < 2`, the embedding of universes is the composite of two successor embeddings. The two-level
form `Direct.univalenceTerm` decodes in the same way at the inaccessibles
`Cardinal.univ.{0, 2} < Cardinal.univ.{1, 2}`. -/

example (K : Cutoffs.{u}) :
    let D (k : ℕ) := Direct.classifier (K.κ k) (K.inaccessible k)
    let L := K.levels D (Nat.zero_lt_one : 0 < 1)
    let e := (K.tower D).hom 0 1 Nat.zero_lt_one
    let b := Direct.bridgeAt (K.inaccessible 0)
    L.readTotal (L.sourceCode e) (L.targetCode e)
        ⟨L.comparisonTerm e b, Direct.univalenceAt K Nat.zero_lt_one⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ := by
  intro D L e b
  exact Levels.univalenceTerm_decode _ _ _

example (K : Cutoffs.{u}) :
    let D (k : ℕ) := Direct.classifier (K.κ k) (K.inaccessible k)
    let L := K.levels D (Nat.zero_lt_two : 0 < 2)
    let e := (K.tower D).hom 0 2 Nat.zero_lt_two
    let b := Direct.bridgeAt (K.inaccessible 0)
    L.readTotal (L.sourceCode e) (L.targetCode e)
        ⟨L.comparisonTerm e b, Direct.univalenceAt K Nat.zero_lt_two⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ := by
  intro D L e b
  exact Levels.univalenceTerm_decode _ _ _

example :
    let lt : Cardinal.univ.{0, 2} < Cardinal.univ.{1, 2} := by
      simpa [Cardinal.lift_univ] using Cardinal.lift_lt_univ'.{1, 2} Cardinal.univ.{0, 1}
    let hκ := Cardinal.IsInaccessible.univ.{0, 2}
    let hμ := Cardinal.IsInaccessible.univ.{1, 2}
    let L := Direct.levels hκ hμ lt
    let e := Direct.successor hκ hμ lt
    let b := Direct.bridgeAt hκ
    L.readTotal (L.sourceCode e) (L.targetCode e)
        ⟨L.comparisonTerm e b, Direct.univalenceTerm hκ hμ lt⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ := by
  intro lt hκ hμ L e b
  exact Levels.univalenceTerm_decode _ _ _
