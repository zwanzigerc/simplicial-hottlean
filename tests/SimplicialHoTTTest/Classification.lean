/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# Classification, realignment and the normal lift

Tests for seven headline theorems of the simplicial model. Each theorem is applied to concrete
simplicial sets in universe `0`, with every argument and hypothesis supplied by a term; one test
of `realign` also quantifies over the prescribed square, see below. Both directions of each
equivalence are used. The base `Δ[1]` is not a Kan complex. The Kan complex `𝕊`, written
`nerve (SingleObj (Multiplicative ℤ))` below, is the nerve of `ℤ` as a one-object groupoid, a
model of the circle.

* `SimplicialHoTT.Labelled.universal_iff`, at `κ = ℵ₀`. The direction `.mp` classifies the
  identity of `Δ[1]`, and the universal family with labels `ℕ` over its own base. The direction
  `.mpr` shows that the pullback of the universal family along its own projection is a Kan
  fibration with finite fibres.
* `SimplicialHoTT.Labelled.realign`, with labels `ℕ` and `k = ℵ₀`, the subobject
  `∂Δ[1] ⊆ Δ[1]` and the identity of `Δ[1]`. The square prescribed on the boundary is first a
  classifying square of its identity, chosen separately by `classification_iff`, then an
  arbitrary one.
* `SimplicialHoTT.Labelled.nonempty_biInverse_iff_weakEquivalence`: the identity of `Δ[1]` over
  `Δ[1]` in both directions. Then, over the same base, the evaluation at the start of the
  fibrewise path object of the bundle `𝕊 ⨯ Δ[1] ⟶ Δ[1]`, a weak equivalence that is not an
  isomorphism.
* `SimplicialHoTT.Labelled.NormalLift.start`, `.over`, `.uniform` and `.normal`, for the bundle
  `𝕊 ⨯ Δ[1] ⟶ Δ[1]`. The edge of `Δ[1]` from `0` to `1` is lifted from the base point of `𝕊`.
  The lifting problem is reindexed along the degeneracy `Δ[1] ⟶ Δ[0]`. The constant path at the
  vertex `0` tests normality.

## Hypotheses left as variables

None: for each of the seven theorems, some test discharges every hypothesis by a concrete term.
In addition, the second test of `realign` keeps the square prescribed on the boundary as a
variable on purpose, to state that every such square extends; the first test discharges it. None
of the theorems has a large-cardinal hypothesis. Classification and realignment hold for every
cardinal and are tested at `ℵ₀`; the other five theorems involve no cardinal.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory SSet SimplicialHoTT.Labelled
open scoped Simplicial SSet.modelCategoryQuillen Cardinal

/-! ### `universal_iff`

`κ = ℵ₀`. For `.mp`, the identity of `Δ[1]`, whose fibres have one element, and the universal
family with labels `ℕ`, a Kan fibration with finite fibres by `kan_projection` and
`small_projection`. For `.mpr`, the pullback square of the universal family along its own
projection, which is not an identity. -/

example : ∃ (χ : (Δ[1] : SSet.{0}) ⟶ universeSet ℵ₀ (ℵ₀ : Cardinal).ord.ToType)
    (t : Δ[1] ⟶ (universal ℵ₀).total), IsPullback t (𝟙 Δ[1]) (universal ℵ₀).proj χ :=
  (universal_iff ℵ₀ (𝟙 (Δ[1] : SSet.{0}))).mp ⟨inferInstance, fun _ _ ↦ by simp⟩

example : ∃ (χ : universeSet ℵ₀ ℕ ⟶ universeSet ℵ₀ (ℵ₀ : Cardinal).ord.ToType)
    (t : (El ℵ₀ ℕ).total ⟶ (universal ℵ₀).total),
      IsPullback t (El ℵ₀ ℕ).proj (universal ℵ₀).proj χ :=
  (universal_iff ℵ₀ (El ℵ₀ ℕ).proj).mp ⟨kan_projection ℵ₀ ℕ, small_projection ℵ₀ ℕ⟩

example : Fibration (pullback.snd (universal (ℵ₀ : Cardinal.{0})).proj (universal ℵ₀).proj) ∧
    SmallMap ℵ₀ (pullback.snd (universal (ℵ₀ : Cardinal.{0})).proj (universal ℵ₀).proj) :=
  (universal_iff ℵ₀ _).mpr
    ⟨(universal ℵ₀).proj, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩

/-! ### `realign`

Labels `ℕ` and `k = ℵ₀`, the subobject `∂Δ[1] ⊆ Δ[1]` and the identity of `Δ[1]`, whose
restriction to the boundary is the identity of `∂Δ[1]`; the fibres of an identity have one
element. In the first test the square prescribed on the boundary is a classifying square of that
identity given by `classification_iff`. The second test extends every such square: unlike the
conclusion of the first, its conclusion does not follow from classification alone. -/

example : ∃ (a : (∂Δ[1] : SSet.{0}) ⟶ universeSet ℵ₀ ℕ) (b : (∂Δ[1] : SSet) ⟶ (El ℵ₀ ℕ).total),
    IsPullback b (𝟙 _) (El ℵ₀ ℕ).proj a ∧
      ∃ (χ : Δ[1] ⟶ universeSet ℵ₀ ℕ) (t : Δ[1] ⟶ (El ℵ₀ ℕ).total),
        IsPullback t (𝟙 Δ[1]) (El ℵ₀ ℕ).proj χ ∧ ∂Δ[1].ι ≫ χ = a ∧ ∂Δ[1].ι ≫ t = b := by
  obtain ⟨a, b, g⟩ := (classification_iff (𝟙 (∂Δ[1] : SSet.{0})) Cardinal.mk_nat).mp
    ⟨inferInstance, fun _ _ ↦ by simp⟩
  exact ⟨a, b, g,
    realign Cardinal.mk_nat (IsPullback.id_vert ∂Δ[1].ι) inferInstance (fun _ _ ↦ by simp) g⟩

example (a : (∂Δ[1] : SSet.{0}) ⟶ universeSet ℵ₀ ℕ) (b : (∂Δ[1] : SSet) ⟶ (El ℵ₀ ℕ).total)
    (g : IsPullback b (𝟙 _) (El ℵ₀ ℕ).proj a) :
    ∃ (χ : Δ[1] ⟶ universeSet ℵ₀ ℕ) (t : Δ[1] ⟶ (El ℵ₀ ℕ).total),
      IsPullback t (𝟙 Δ[1]) (El ℵ₀ ℕ).proj χ ∧ ∂Δ[1].ι ≫ χ = a ∧ ∂Δ[1].ι ≫ t = b :=
  realign Cardinal.mk_nat (IsPullback.id_vert ∂Δ[1].ι) inferInstance (fun _ _ ↦ by simp) g

/-! ### `nonempty_biInverse_iff_weakEquivalence`

The identity of `Δ[1]` over `Δ[1]`; for `.mp` the bi-inverse data are identities with constant
homotopies. Then the fibrewise path object of the bundle `𝕊 ⨯ Δ[1] ⟶ Δ[1]` over `Δ[1]`: its
points are a point of the bundle and an edge from it that is constant over `Δ[1]`. Evaluation at
the start is a trivial fibration by `RelativePath.source_rlp`, but not an isomorphism, since `𝕊`
has a loop for each integer. -/

example : Nonempty (BiInverse (𝟙 (Δ[1] : SSet.{0})) (𝟙 Δ[1]) (𝟙 Δ[1])) :=
  (nonempty_biInverse_iff_weakEquivalence _ _ _ (Category.comp_id _)).mpr inferInstance

example : WeakEquivalence (𝟙 (Δ[1] : SSet.{0})) := by
  let H : SliceHomotopy (𝟙 (Δ[1] : SSet.{0})) (𝟙 Δ[1]) (𝟙 Δ[1] ≫ 𝟙 Δ[1]) (𝟙 Δ[1]) :=
    ⟨.mk' (fst _ _) (by simp) (by simp), rfl⟩
  exact (nonempty_biInverse_iff_weakEquivalence _ _ _ (Category.comp_id _)).mp
    ⟨⟨Category.comp_id _, 𝟙 _, Category.comp_id _, H, 𝟙 _, Category.comp_id _, H⟩⟩

example : Nonempty (BiInverse
    (RelativePath.source (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1]) (𝟙 _) ≫
      prod.snd)
    prod.snd (RelativePath.source prod.snd (𝟙 _))) := by
  have h := RelativePath.source_rlp
    (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1]) (𝟙 _)
  rw [← SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
    mem_trivialFibrations_iff] at h
  obtain ⟨_, hw⟩ := h
  exact (nonempty_biInverse_iff_weakEquivalence _ _ _ rfl).mpr hw

/-! ### `NormalLift.start`

The Kan fibration is the projection `𝕊 ⨯ Δ[1] ⟶ Δ[1]`, where `𝕊` is the nerve of `ℤ`. The path
`Δ[0] ⊗ Δ[1] ⟶ Δ[1]` is the edge from `0` to `1`. It is lifted from the point of the bundle over
`0` given by the base point of `𝕊`. -/

example :
    ι₀ ≫ NormalLift.pathLift (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1])
      (prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
        (ι₀ ≫ snd Δ[0] Δ[1]))
      (snd Δ[0] Δ[1]) (prod.lift_snd _ _).symm =
    prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
      (ι₀ ≫ snd Δ[0] Δ[1]) :=
  NormalLift.start _ _ _ _

/-! ### `NormalLift.over`

The lifting problem of the previous test. -/

example :
    NormalLift.pathLift (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1])
      (prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
        (ι₀ ≫ snd Δ[0] Δ[1]))
      (snd Δ[0] Δ[1]) (prod.lift_snd _ _).symm ≫ prod.snd = snd Δ[0] Δ[1] :=
  NormalLift.over _ _ _ _

/-! ### `NormalLift.uniform`

The lifting problem of the previous tests, reindexed along the degeneracy `σ 0 : Δ[1] ⟶ Δ[0]`. -/

example :
    NormalLift.pathLift (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1])
      (stdSimplex.σ 0 ≫
        prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
          (ι₀ ≫ snd Δ[0] Δ[1]))
      (stdSimplex.σ 0 ▷ Δ[1] ≫ snd Δ[0] Δ[1])
      (by rw [ι₀_comp_assoc, Category.assoc, prod.lift_snd]) =
    stdSimplex.σ 0 ▷ Δ[1] ≫
      NormalLift.pathLift (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1])
        (prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
          (ι₀ ≫ snd Δ[0] Δ[1]))
        (snd Δ[0] Δ[1]) (prod.lift_snd _ _).symm :=
  NormalLift.uniform _ _ _ _ _

/-! ### `NormalLift.normal`

The same Kan fibration, and the constant path at the vertex `0` of `Δ[1]`, the face
`δ 1 : Δ[0] ⟶ Δ[1]`, lifted from the base point of `𝕊`. -/

example :
    NormalLift.pathLift (prod.snd : nerve (SingleObj (Multiplicative ℤ)) ⨯ Δ[1] ⟶ Δ[1])
      (prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
        (stdSimplex.δ 1))
      (fst Δ[0] Δ[1] ≫ stdSimplex.δ 1) (by simp) =
    fst Δ[0] Δ[1] ≫
      prod.lift (const (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))
        (stdSimplex.δ 1) :=
  NormalLift.normal _ _ _ _ _ rfl
