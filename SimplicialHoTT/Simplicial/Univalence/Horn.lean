/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.Frobenius
import SimplicialHoTT.Simplicial.Clan.CardinalBounds

/-!
# Weak extension of a small Kan fibration over a horn

A Kan fibration over a horn `Λ[n + 1, i]` whose fibres have cardinality below `κ` admits a weak
equivalence over the horn to a constant family, the product of the horn with a Kan complex that
has fewer than `κ` simplices in each degree, and the constant family extends to the simplex
`Δ[n + 1]` with the same bound on its fibres. The vertex opposite the missing face includes into
the horn by an anodyne extension. Its pullback along a Kan fibration therefore includes the fibre
by an anodyne extension too. Extend the identity of the fibre to obtain a weak equivalence over
the horn to the constant family with that fibre.

In the proof of Theorem 2.2.1 of Kapulkin and Lumsdaine, a fibration over a horn is instead
factored through a minimal fibration, which is a product over the horn by their Lemma 2.2.3.
Here a weak equivalence to the product suffices, since `Direct.universe_kan` combines it with
the equivalence extension property.

## Main results

* `horn_weakEquivalence`: a Kan fibration over a horn with fibres of cardinality below `κ` admits
  a weak equivalence over the horn to a constant family on a Kan complex with fewer than `κ`
  simplices in each degree.
* `horn_weakExtension`: such a fibration admits a weak equivalence over the horn to the
  restriction of a Kan fibration over the simplex with fibres of cardinality below `κ`.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen Simplicial

namespace SimplicialHoTT
universe v

private theorem horn_vertex {n : ℕ} (i : Fin (n + 2)) :
    ∃ b : Δ[0] ⟶ (Λ[n + 1, i] : SSet.{v}), anodyneExtensions b := by
  let x : (Λ[n + 1, i] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj, fun ⟨_, e⟩ => hj e.symm⟩⟩
  let b := SSet.yonedaEquiv.symm x
  have : Mono b := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨b, ?_⟩
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions, mem_trivialCofibrations_iff]
  refine ⟨modelCategoryQuillen.cofibration_of_mono _,
    (HomotopicalAlgebra.weakEquivalence_iff _).mpr ?_⟩
  exact (weakEquivalences _).of_postcomp b Λ[n + 1, i].ι
    (weakEquivalence_of_anodyneExtensions _ (.horn_ι i))
    ((HomotopicalAlgebra.weakEquivalence_iff _).mp
      (modelCategoryQuillen.weakEquivalence_of_stdSimplex _))

private theorem product_over_terminal (F A : SSet.{v}) :
    IsPullback (fst F A) (snd F A) (terminal.from F) (terminal.from A) := by
  refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
  · intro T g g' h₁ h₂
    exact CartesianMonoidalCategory.hom_ext _ _ h₁ h₂
  · intro T g h _
    exact ⟨CartesianMonoidalCategory.lift g h, lift_fst _ _, lift_snd _ _⟩

private theorem fibration_snd (F A : SSet.{v}) [F.KanComplex] : Fibration (snd F A) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback (product_over_terminal F A)
    ((fibration_iff _).mp ((isFibrant_iff _).mp inferInstance)))

private theorem small_fibre {κ : Cardinal.{v}} {A Y : SSet.{v}} (b : Δ[0] ⟶ A)
    (q : Y ⟶ A) (hq : Labelled.SmallMap κ q) (m : SimplexCategoryᵒᵖ) :
    Cardinal.mk ((pullback b q).obj m) < κ := by
  have he (x y : (Δ[0] : SSet.{v}).obj m) : x = y := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    exact Subsingleton.elim (α := Fin 1) _ _
  let z : (Δ[0] : SSet.{v}).obj m := stdSimplex.const 0 0 _
  let c : (pullback b q).obj m → {y // q.app m y = b.app m z} := fun x =>
    ⟨(pullback.snd b q).app m x,
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsPullback.of_hasPullback b q).w.symm m) x).trans (congrArg (b.app m) (he _ _))⟩
  refine (Cardinal.mk_le_of_injective (f := c) ?_).trans_lt (hq m _)
  intro x y e
  exact Types.ext_of_isPullback ((IsPullback.of_hasPullback b q).app m) (he _ _)
    (congrArg Subtype.val e)

/-- Let `q` be a Kan fibration over the horn `Λ[n + 1, i]` whose fibres have cardinality below
`κ`. Over the horn, `q` admits a weak equivalence to a constant family `F ⊗ Λ[n + 1, i]`, where
`F` is a Kan complex with fewer than `κ` simplices in each degree. The proof takes for `F` the
fibre of `q` at the vertex opposite the missing face. -/
theorem horn_weakEquivalence {n : ℕ} (i : Fin (n + 2)) {Y : SSet.{v}}
    (q : Y ⟶ (Λ[n + 1, i] : SSet.{v})) [Fibration q] {κ : Cardinal.{v}}
    (hq : Labelled.SmallMap κ q) :
    ∃ (F : SSet.{v}) (f : Y ⟶ F ⊗ (Λ[n + 1, i] : SSet.{v})),
      F.KanComplex ∧ (∀ m, Cardinal.mk (F.obj m) < κ) ∧ WeakEquivalence f ∧ f ≫ snd _ _ = q := by
  obtain ⟨b, hb⟩ := horn_vertex.{v} i
  let F := pullback b q
  have : F.KanComplex :=
    (isFibrant_iff_of_isTerminal (pullback.fst b q) stdSimplex.isTerminalObj₀).mpr inferInstance
  let k := pullback.snd b q
  have hk : anodyneExtensions k := anodyne_pullback b q hb
  let A : SSet.{v} := Λ[n + 1, i]
  let t : F ⟶ F ⊗ A := (isoProdDeltaZero F).inv ≫ F ◁ b
  have ht : anodyneExtensions t :=
    anodyneExtensions.comp_mem _ _ (.of_isIso _) (hb.whiskerLeft F)
  have sq : CommSq t k (snd F A) q := by
    constructor
    dsimp only [t, k]
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ← pullback.condition]
    exact congrArg (fun z => z ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : HasLiftingProperty k (snd F A) := hk _ ((fibration_iff _).mp (fibration_snd _ _))
  refine ⟨F, sq.lift, inferInstance, small_fibre b q hq, ?_, sq.fac_right⟩
  apply (HomotopicalAlgebra.weakEquivalence_iff _).mpr
  exact (weakEquivalences _).of_precomp k sq.lift (weakEquivalence_of_anodyneExtensions _ hk)
    (by rw [sq.fac_left]; exact weakEquivalence_of_anodyneExtensions _ ht)

private theorem product_baseChange {A B : SSet.{v}} (F : SSet.{v}) (a : A ⟶ B) :
    IsPullback (F ◁ a) (snd F A) (snd F B) a := by
  refine IsPullback.of_right ?_ ?_ (product_over_terminal F B)
  · rw [whiskerLeft_fst, terminal.comp_from]
    exact product_over_terminal _ _
  · simp

/-- A weak extension across the horn inclusion, retaining the same strict fibre bound. Let `q` be
a Kan fibration over the horn `Λ[n + 1, i]` whose fibres have cardinality below `κ`. Then there
are a Kan fibration `p` over `Δ[n + 1]` with fibres of cardinality below `κ` and a weak
equivalence over the horn from `q` to the restriction of `p`. -/
theorem horn_weakExtension {n : ℕ} (i : Fin (n + 2)) {Y : SSet.{v}}
    (q : Y ⟶ (Λ[n + 1, i] : SSet.{v})) [Fibration q] {κ : Cardinal.{v}}
    (hq : Labelled.SmallMap κ q) :
    ∃ (X T : SSet.{v}) (p : X ⟶ Δ[n + 1]) (j : T ⟶ X)
      (r : T ⟶ (Λ[n + 1, i] : SSet.{v})) (f : Y ⟶ T),
      KanBelow κ p ∧ IsPullback j r p Λ[n + 1, i].ι ∧ WeakEquivalence f ∧ f ≫ r = q := by
  obtain ⟨F, f, hF, hs, hf, w⟩ := horn_weakEquivalence i q hq
  let A : SSet.{v} := Λ[n + 1, i]
  let B : SSet.{v} := Δ[n + 1]
  refine ⟨F ⊗ B, F ⊗ A, snd F B, F ◁ Λ[n + 1, i].ι, snd F A, f,
    ⟨fibration_snd F B, ?_⟩, ?_, hf, w⟩
  · intro m y
    let c : {x // (snd F B).app m x = y} → F.obj m := fun x => (fst F B).app m x.val
    refine (Cardinal.mk_le_of_injective (f := c) ?_).trans_lt (hs m)
    intro x z e
    exact Subtype.ext (Types.ext_of_isPullback ((product_over_terminal F B).app m) e
      (x.property.trans z.property.symm))
  · exact product_baseChange F Λ[n + 1, i].ι

end SimplicialHoTT
