/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# The Kan Π-clan

Tests for the dependent product of simplicial sets along Kan fibrations and for the Π-clan of
Kan complexes and Kan fibrations: `ClanPresentation.ssetPiAdjunction`,
`ClanPresentation.ssetPi_fibration`, `ClanPresentation.ssetPi_map_fibration`,
`ClanPresentation.kan`, `ClanPresentation.PiClan.homEquiv` and `anodyne_pullback`.

All tests are at universe level `0`. The instances are built from two Kan complexes with two
vertices each: the discrete simplicial set `𝔻` on two points (`SSet.kanComplex_const`), which is
not connected, and the nerve `𝕁` of the codiscrete groupoid on two objects
(`CategoryTheory.nerve.kanComplex`), which is connected and not discrete. Product projections
whose fibre is a Kan complex are Kan fibrations by Mathlib's instance. The dependent products are
taken along the projection `𝕁 ⨯ 𝔻 ⟶ 𝕁`, whose base is not discrete: every map between discrete
simplicial sets is a Kan fibration, which would make the fibration tests trivial. The anodyne
extension is the horn inclusion `Λ[2, 1] ⟶ Δ[2]`, pulled back along `Δ[2] ⨯ 𝕁 ⟶ Δ[2]`.

Hypotheses left as variables, per theorem:
* `ssetPiAdjunction`: none (the statement has no hypothesis on the map).
* `ssetPi_fibration`: none.
* `ssetPi_map_fibration`: none.
* `kan`: none (the statement has no hypothesis).
* `PiClan.homEquiv`: none. The test quantifies over the map to which the bijection is
  applied; that map is the argument of the bijection, not a hypothesis.
* `anodyne_pullback`: none.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen Simplicial

noncomputable section

/-- The discrete simplicial set on two points, a Kan complex by `SSet.kanComplex_const`. -/
local macro "𝔻" : term => `(((Functor.const SimplexCategoryᵒᵖ).obj Bool : SSet.{0}))

/-- The nerve of the codiscrete groupoid on two objects, a Kan complex by
`CategoryTheory.nerve.kanComplex`. -/
local macro "𝕁" : term => `((nerve (Codiscrete Bool) : SSet.{0}))

/-! ## `ssetPiAdjunction` along the projection `𝕁 ⨯ 𝔻 ⟶ 𝕁`

The bijection transposes the map `(x, y) ↦ ((x, y), y)` over `𝕁 ⨯ 𝔻` into a section over `𝕁`
of the dependent product of `(𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻`. The adjunction needs no hypothesis on the
map: along the horn inclusion `Λ[2, 1] ⟶ Δ[2]`, the dependent product is a right adjoint, so it
preserves limits. -/

example :
    Over.mk (𝟙 𝕁) ⟶
      (ssetPi (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁)).obj (Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)) :=
  (ssetPiAdjunction _).homEquiv _ _
    (Over.homMk (prod.lift (pullback.snd _ _) (pullback.snd _ _ ≫ prod.snd)) (prod.lift_fst _ _))

example : PreservesLimits (ssetPi (Λ[2, 1].ι : (Λ[2, 1] : SSet.{0}) ⟶ Δ[2])) :=
  (ssetPiAdjunction _).rightAdjoint_preservesLimits

/-! ## `ssetPi_fibration` along `𝕁 ⨯ 𝔻 ⟶ 𝕁`, of `(𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻`

Since `𝕁` is a Kan complex, the domain of the dependent product is a Kan complex too. -/

example :
    Fibration ((ssetPi (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁)).obj
      (Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻))).hom :=
  ssetPi_fibration _ _ inferInstance
    (inferInstanceAs (Fibration (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)))

example :
    SSet.KanComplex ((ssetPi (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁)).obj
      (Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻))).left := by
  have := ssetPi_fibration (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁) (Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻))
    inferInstance (inferInstanceAs (Fibration (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)))
  exact isFibrant_of_fibration ((ssetPi _).obj _).hom

/-! ## `ssetPi_map_fibration` along `𝕁 ⨯ 𝔻 ⟶ 𝕁`

The map is the projection `((𝕁 ⨯ 𝔻) ⨯ 𝔻) ⨯ 𝔻 ⟶ (𝕁 ⨯ 𝔻) ⨯ 𝔻`, a Kan fibration between two
objects over `𝕁 ⨯ 𝔻`, neither of them terminal. -/

example :
    Fibration ((ssetPi (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁)).map
      (Over.homMk (prod.fst : ((𝕁 ⨯ 𝔻) ⨯ 𝔻) ⨯ 𝔻 ⟶ (𝕁 ⨯ 𝔻) ⨯ 𝔻) rfl :
        Over.mk (prod.fst ≫ prod.fst : ((𝕁 ⨯ 𝔻) ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻) ⟶
          Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻))).left :=
  ssetPi_map_fibration _ _ inferInstance
    (inferInstanceAs (Fibration (prod.fst : ((𝕁 ⨯ 𝔻) ⨯ 𝔻) ⨯ 𝔻 ⟶ (𝕁 ⨯ 𝔻) ⨯ 𝔻)))

/-! ## `kan` at universe level `0`

The terminal simplicial set is a context; the map from the context `𝕁` to it is a display; the
domain of the display `𝕁 ⨯ 𝔻 ⟶ 𝕁` over the context `𝕁` is a context; the unit context is
terminal; the products of the clan transpose the map of the first test. -/

example : SSet.KanComplex (⊤_ SSet.{0}) := kan.terminalObj

example : fibrations SSet.{0} (terminal.from 𝕁) :=
  kan.toTerminal (inferInstance : SSet.KanComplex 𝕁)

example : SSet.KanComplex (𝕁 ⨯ 𝔻) :=
  kan.domain (inferInstance : SSet.KanComplex 𝕁) (mem_fibrations (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁))

example : IsTerminal kan.{0}.unitContext := kan.isTerminal

example :
    Over.mk (𝟙 𝕁) ⟶ ((kan.products (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁) (mem_fibrations _)).push.obj
      ⟨Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻),
        mem_fibrations (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)⟩).obj :=
  (kan.products _ _).transpose (Over.mk (𝟙 𝕁)) _
    (Over.homMk (prod.lift (pullback.snd _ _) (pullback.snd _ _ ≫ prod.snd)) (prod.lift_fst _ _))

/-! ## `PiClan.homEquiv` for the clan `kan`

The context is `𝕁`, the display is `𝕁 ⨯ 𝔻 ⟶ 𝕁` and the display over `𝕁 ⨯ 𝔻` is
`(𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻`. The test object is first `𝕁` over itself, then the vertex
`⊤_ SSet ⟶ 𝕁` at `false`, a context over `𝕁` that is not a display: the third test shows that
this map is not a Kan fibration, as it has no lift against the horn inclusion `Λ[1, 0] ⟶ Δ[1]`.
On every map, the bijection is the transposition of `ssetPiAdjunction`. -/

example :
    let T : (PiClan.contextsOver (fun X : SSet.{0} => X.KanComplex) 𝕁).FullSubcategory :=
      ⟨Over.mk (𝟙 𝕁), inferInstanceAs (SSet.KanComplex 𝕁)⟩
    let Q : (displays (fibrations SSet.{0}) (𝕁 ⨯ 𝔻)).FullSubcategory :=
      ⟨Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻), mem_fibrations (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)⟩
    ∀ f, (kan.homEquiv inferInstance (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁) (mem_fibrations _) T Q f).hom =
      (ssetPiAdjunction _).homEquiv T.obj Q.obj f.hom := by
  intro T Q f
  rfl

example :
    let x : (𝕁) _⦋0⦌ := Codiscrete.equivFun.symm fun _ => false
    let T : (PiClan.contextsOver (fun X : SSet.{0} => X.KanComplex) 𝕁).FullSubcategory :=
      ⟨Over.mk (SSet.const x : ⊤_ SSet.{0} ⟶ 𝕁), kan.terminalObj⟩
    let Q : (displays (fibrations SSet.{0}) (𝕁 ⨯ 𝔻)).FullSubcategory :=
      ⟨Over.mk (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻), mem_fibrations (prod.fst : (𝕁 ⨯ 𝔻) ⨯ 𝔻 ⟶ 𝕁 ⨯ 𝔻)⟩
    ∀ f, (kan.homEquiv inferInstance (prod.fst : 𝕁 ⨯ 𝔻 ⟶ 𝕁) (mem_fibrations _) T Q f).hom =
      (ssetPiAdjunction _).homEquiv T.obj Q.obj f.hom := by
  intro x T Q f
  rfl

example :
    ¬ Fibration (SSet.const (Codiscrete.equivFun.symm fun _ => false) : ⊤_ SSet.{0} ⟶ 𝕁) := by
  intro _
  -- The edge of `𝕁` from the vertex `false` to the vertex `true`.
  let e : Δ[1] ⟶ 𝕁 := SSet.yonedaEquiv.symm (Codiscrete.equivFun.symm ![false, true])
  have sq : CommSq (terminal.from _) Λ[1, 0].ι
      (SSet.const (Codiscrete.equivFun.symm fun _ => false) : ⊤_ SSet.{0} ⟶ 𝕁) e := by
    refine ⟨SSet.horn.hom_ext' fun j hj => ?_⟩
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [SSet.horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    ext k
    fin_cases k
    rfl
  -- A lift would make the end `true` of the edge equal to `false`.
  exact Bool.false_ne_true (congrArg (fun f => (Codiscrete.equivFun (SSet.yonedaEquiv
    (SSet.stdSimplex.δ 0 ≫ f)) 0)) sq.fac_right)

/-! ## `anodyne_pullback` of the horn `Λ[2, 1] ⟶ Δ[2]` along `Δ[2] ⨯ 𝕁 ⟶ Δ[2]`

The base `Δ[2]` is not a Kan complex. The pulled back anodyne extension is a weak equivalence. -/

example :
    SSet.anodyneExtensions (pullback.snd Λ[2, 1].ι (prod.fst : (Δ[2] : SSet.{0}) ⨯ 𝕁 ⟶ Δ[2])) :=
  anodyne_pullback _ _ (SSet.anodyneExtensions.horn_ι 1)

example :
    WeakEquivalence (pullback.snd Λ[2, 1].ι (prod.fst : (Δ[2] : SSet.{0}) ⨯ 𝕁 ⟶ Δ[2])) :=
  (weakEquivalence_iff _).mpr (SSet.weakEquivalence_of_anodyneExtensions _
    (anodyne_pullback _ _ (SSet.anodyneExtensions.horn_ι 1)))
