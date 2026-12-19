/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Univalence.Glue
import SimplicialHoTT.Simplicial.Homotopy.Whitehead

/-!
# Deformation over a base after extension along a monomorphism

This module proves the equivalence extension property for Kan fibrations whose fibres have
cardinality below an inaccessible cardinal. Let `p : X ⟶ B` be such a fibration, `i : A ⟶ B` a
monomorphism, and `f` a weak equivalence into the restriction of `p` to `A` whose source is again
such a fibration over `A`. Then `f` is the restriction of a weak equivalence into `X` whose
source is such a fibration over `B`. The extension of `f` is its dependent product along the
inclusion of the restriction (`Glue`). Factor `f` as an anodyne extension followed by a trivial
fibration. The extension of the trivial fibration is a trivial fibration, and the extension of `f`
is a fibrewise deformation retract of it over `B`, so it is a fibration over `B` and a weak
equivalence.

For a cartesian square of monomorphisms, the pushout of the two subobjects embeds as their union.
A retraction on one subobject extends over the whole space by first constructing a vertical
homotopy on the union.

Kapulkin and Lumsdaine construct the corresponding extension in the proof of their
Theorem 3.4.1, also from a dependent product along the monomorphism; for a trivial cofibration
they too use a deformation over the base.

## Main results

* `equivalenceExtension`: the equivalence extension property for Kan fibrations with fibres of
  cardinality below an inaccessible cardinal.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

variable {A M G X B : SSet.{v}}

private theorem union_mono {i : A ⟶ M} {j : A ⟶ G} {m : M ⟶ X} {g : G ⟶ X}
    [Mono m] [Mono g] (h : IsPullback i j m g) :
    Mono (pushout.desc m g h.w) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  exact Types.mono_of_isPushout_of_isPullback ((IsPushout.of_hasPushout i j).app n) (h.app n)
    (NatTrans.congr_app (pushout.inl_desc m g h.w) n)
    (NatTrans.congr_app (pushout.inr_desc m g h.w) n)
    (fun _ _ _ _ e => (mono_iff_injective (g.app n)).mp inferInstance e)

private theorem start_square (k : A ⟶ X) :
    IsPullback k ι₀ ι₀ (k ▷ Δ[1]) := by
  refine IsPullback.of_forall_isPullback_app ?_
  intro n
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (ι₀_comp k).symm n,
    fun x y e => congrArg Prod.fst e.2, ?_⟩
  intro x y he
  have hs := congrArg Prod.snd he
  exact ⟨y.1, (congrArg Prod.fst he).symm, Prod.ext rfl hs⟩

private theorem extend_vertical (k : A ⟶ X) [Mono k] (p : X ⟶ B) [Fibration p] (g : A ⟶ X)
    (H : Labelled.SliceHomotopy (k ≫ p) p k g) :
    ∃ r : X ⟶ X, k ≫ r = g ∧ r ≫ p = p ∧ Nonempty (SSet.Homotopy (𝟙 X) r) := by
  let h := start_square k
  let l := pushout.desc _ _ h.w
  have : Mono (ι₀ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst X)
  have : Mono (k ▷ Δ[1]) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext (((mono_iff_injective (k.app n)).mp inferInstance) e₁) e₂
  have hm : Mono l := union_mono h
  have ha : anodyneExtensions (pushout.inl k (ι₀ : A ⟶ A ⊗ Δ[1])) :=
    anodyneExtensions.of_isPushout (IsPushout.of_hasPushout _ _) (anodyneExtensions_ι₀ A)
  have he : pushout.inl _ _ ≫ l = ι₀ := pushout.inl_desc _ _ _
  have hw : WeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) := by
    have := anodyneExtensions_ι₀ X
    rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
      mem_trivialCofibrations_iff] at this
    exact this.2
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff] at ha
  have := ha.2
  have hw' : WeakEquivalence l := weakEquivalence_of_precomp_of_fac he
  have hl : anodyneExtensions l := by
    rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
      mem_trivialCofibrations_iff]
    exact ⟨(modelCategoryQuillen.cofibration_iff _).mpr hm, hw'⟩
  have : HasLiftingProperty l p := hl _ (mem_fibrations p)
  let t := pushout.desc (𝟙 X) H.homotopy.h (by rw [Category.comp_id, H.homotopy.h₀])
  have sq : CommSq t l p (fst X Δ[1] ≫ p) := by
    constructor
    apply pushout.hom_ext
    · dsimp [t, l]
      rw [← Category.assoc, pushout.inl_desc, ← Category.assoc, pushout.inl_desc,
        ι₀_fst_assoc, Category.id_comp]
    · dsimp [t, l]
      rw [← Category.assoc, pushout.inr_desc, ← Category.assoc, pushout.inr_desc,
        H.over, whiskerRight_fst_assoc]
  have e₀ : ι₀ ≫ sq.lift = 𝟙 X := by
    rw [← he, Category.assoc, sq.fac_left]
    exact pushout.inl_desc _ _ _
  have ek : k ▷ Δ[1] ≫ sq.lift = H.homotopy.h := by
    rw [← show pushout.inr _ _ ≫ l = k ▷ Δ[1] from pushout.inr_desc _ _ _,
      Category.assoc, sq.fac_left]
    exact pushout.inr_desc _ _ _
  refine ⟨ι₁ ≫ sq.lift, ?_, ?_, ⟨.mk' sq.lift e₀ rfl⟩⟩
  · rw [← ι₁_comp_assoc, ek, H.homotopy.h₁]
  · rw [Category.assoc, sq.fac_right]
    simp

variable {Y H T : SSet.{v}}

/-- First prescribe the deformation on the union of the two subobjects.
Extend it across the ambient fibration, keeping the base fixed. -/
private theorem deform_union {l : Y ⟶ M} {a : Y ⟶ G} {m : M ⟶ H} {c : G ⟶ H}
    [Mono m] [Mono c] (h : IsPullback l a m c) (hl : anodyneExtensions l)
    (b : H ⟶ B) [Fibration b] (s : M ⟶ Y)
    (hs : l ≫ s = 𝟙 Y) (hsb : s ≫ a ≫ c ≫ b = m ≫ b) :
    ∃ E : H ⟶ H, c ≫ E = c ∧ m ≫ E = s ≫ a ≫ c ∧ E ≫ b = b ∧ WeakEquivalence E := by
  let k := pushout.desc m c h.w
  have : Mono k := union_mono h
  let g := pushout.desc (s ≫ a ≫ c) c (by rw [← Category.assoc, hs, Category.id_comp])
  have ha : anodyneExtensions (pushout.inr l a) :=
    anodyneExtensions.of_isPushout (IsPushout.of_hasPushout l a).flip hl
  have hw : k ≫ b = g ≫ b := by
    apply pushout.hom_ext
    · simp [k, g, pushout.inl_desc_assoc, hsb]
    · simp [k, g, pushout.inr_desc_assoc]
  obtain ⟨K⟩ := Labelled.sliceHomotopy_of_anodyne ha b k g (by simp [k, g, pushout.inr_desc]) hw
  rw [← hw] at K
  obtain ⟨E, e, eb, ⟨L⟩⟩ := extend_vertical k b g K
  refine ⟨E, ?_, ?_, eb, ?_⟩
  · have eq := congrArg (pushout.inr l a ≫ ·) e
    simpa [k, g, pushout.inr_desc, pushout.inr_desc_assoc] using eq
  · have eq := congrArg (pushout.inl l a ≫ ·) e
    simpa [k, g, pushout.inl_desc, pushout.inl_desc_assoc] using eq
  · have w : weakEquivalences SSet.{v} L.h :=
      (weakEquivalences _).of_precomp ι₀ L.h
        (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₀ H))
        (by rw [L.h₀]; exact (weakEquivalences _).id_mem _)
    apply (weakEquivalence_iff _).mpr
    rw [← L.h₁]
    exact (weakEquivalences _).comp_mem _ _
      (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₁ H)) w

/-- A map out of an extension is mono if it is mono on its restriction
and the projection factors through it. -/
private theorem mono_glue {j : T ⟶ X} [Mono j] (f : Y ⟶ T) (c : Glue.obj j f ⟶ H)
    (h : H ⟶ X) (w : c ≫ h = Glue.proj j f) [Mono (Glue.incl j f ≫ c)] : Mono c := by
  constructor
  intro Z u v eq
  let b := u ≫ Glue.proj j f
  have hu : u ≫ Glue.proj j f = b := rfl
  have hv : v ≫ Glue.proj j f = b := by
    rw [← hu, ← w, ← Category.assoc, ← Category.assoc, eq]
  let pb := IsPullback.of_hasPullback b j
  refine Glue.hom_ext j f pb hu hv ?_
  let sq := Glue.square j f
  let u' := sq.lift (pullback.fst b j ≫ u) (pullback.snd b j)
    (by rw [Category.assoc, hu]; exact pb.w)
  let v' := sq.lift (pullback.fst b j ≫ v) (pullback.snd b j)
    (by rw [Category.assoc, hv]; exact pb.w)
  have eu : u' ≫ Glue.incl j f = pullback.fst b j ≫ u := sq.lift_fst _ _ _
  have ev : v' ≫ Glue.incl j f = pullback.fst b j ≫ v := sq.lift_fst _ _ _
  have ee : u' = v' := by
    apply (cancel_mono (Glue.incl j f ≫ c)).mp
    rw [← Category.assoc, eu, ← Category.assoc, ev, Category.assoc, eq, Category.assoc]
  rw [← eu, ← ev, ee]

/-- The extension of a weak equivalence factors through the extension
of the trivial fibration in a factorization. The latter is a fibration,
and the former is its fibrewise deformation retract over the base. -/
private theorem glue_deform {i : A ⟶ B} {j : T ⟶ X} [Mono j] {r : T ⟶ A} {p : X ⟶ B}
    (h : IsPullback j r p i) [Fibration p] (f : Y ⟶ T) [Fibration (f ≫ r)]
    (l : Y ⟶ M) (d : M ⟶ T) (fac : l ≫ d = f) (hl : anodyneExtensions l)
    [Fibration d] [WeakEquivalence d] :
    Fibration (Glue.proj j f ≫ p) ∧ WeakEquivalence (Glue.proj j f) := by
  let a := Glue.incl j f
  let m := Glue.incl j d
  let g := Glue.proj j f
  let q := Glue.proj j d
  have ha : IsPullback a f g j := Glue.square j f
  have hm : IsPullback m d q j := Glue.square j d
  have : Mono m := hm.mono_fst_of_mono
  have : Mono l := (modelCategoryQuillen.cofibration_iff l).mp
    ((mem_trivialCofibrations_iff l).mp
      (by rw [modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]; exact hl)).1
  let c := Glue.lift j d ha l fac
  have hw : c ≫ q = g := Glue.lift_proj j d ha l fac
  have wa : a ≫ c = l ≫ m := Glue.lift_incl j d ha l fac
  have : Mono (Glue.incl j f ≫ c) := by change Mono (a ≫ c); rw [wa]; infer_instance
  have : Mono c := mono_glue f c q hw
  have hac : IsPullback l a m c := by
    refine IsPullback.of_right ?_ wa.symm hm.flip
    rw [fac, hw]
    exact ha.flip
  obtain ⟨hq, wq⟩ := Glue.trivial j d
  have : Fibration (q ≫ p) := by dsimp [q]; infer_instance
  have : HasLiftingProperty l (f ≫ r) := hl _ (mem_fibrations _)
  have sq : CommSq (𝟙 Y) l (f ≫ r) (d ≫ r) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, fac]⟩
  let s := sq.lift
  have hs : s ≫ f ≫ r = d ≫ r := sq.fac_right
  have hs' : s ≫ a ≫ c ≫ q ≫ p = m ≫ q ≫ p := by
    rw [← Category.assoc c, hw, ← Category.assoc a, ha.w, ← Category.assoc m,
      hm.w, Category.assoc, Category.assoc, h.w, ← Category.assoc f, ← Category.assoc s, hs,
      Category.assoc]
  obtain ⟨E, hcE, hmE, hb, wE⟩ := deform_union hac hl (q ≫ p) s sq.fac_left hs'
  have he : IsPullback m (s ≫ f) (E ≫ q) j := by
    refine IsPullback.of_bot ?_ ?_ h
    · rw [Category.assoc, hs, Category.assoc, hb]
      exact hm.paste_vert h
    · rw [← Category.assoc, hmE, Category.assoc, Category.assoc, hw, ha.w, Category.assoc]
  let t := Glue.lift j f he s rfl
  have ht : t ≫ g = E ≫ q := Glue.lift_proj j f he s rfl
  have hmt : m ≫ t = s ≫ a := Glue.lift_incl j f he s rfl
  have htc : t ≫ c = E := by
    apply Glue.hom_ext j d he _ rfl
    · rw [← Category.assoc, hmt, Category.assoc, hmE]
    · change (t ≫ c) ≫ q = E ≫ q
      rw [Category.assoc, hw, ht]
  have hct : c ≫ t = 𝟙 _ := by
    apply (cancel_mono c).mp
    rw [Category.assoc, htc, hcE, Category.id_comp]
  have rt : RetractArrow (g ≫ p) (q ≫ p) :=
    { i := Arrow.homMk c (𝟙 B) (by simp [← Category.assoc, hw])
      r := Arrow.homMk t (𝟙 B) (by
        change t ≫ g ≫ p = (q ≫ p) ≫ 𝟙 B
        rw [Category.comp_id, ← Category.assoc, ht, Category.assoc, hb])
      retract := by ext <;> simp [hct] }
  have rwc : RetractArrow c E :=
    { i := Arrow.homMk c (𝟙 _) (by simp [hcE])
      r := Arrow.homMk t (𝟙 _) (by simp [htc])
      retract := by ext <;> simp [hct] }
  have wc : WeakEquivalence c := (weakEquivalence_iff _).mpr
    ((weakEquivalences _).of_retract rwc (mem_weakEquivalences E))
  refine ⟨(fibration_iff _).mpr ((fibrations _).of_retract rt (mem_fibrations _)), ?_⟩
  change WeakEquivalence g
  rw [← hw]
  dsimp [q]
  infer_instance

/-- Equivalence extension for small Kan fibrations. Let `κ` be inaccessible, `p : X ⟶ B` a Kan
fibration with fibres of cardinality below `κ`, `i : A ⟶ B` a monomorphism along which `p`
restricts to `r : T ⟶ A`, with inclusion `j : T ⟶ X`, and `f : Y ⟶ T` a weak equivalence such
that `f ≫ r` is again a Kan fibration with fibres of cardinality below `κ`. Then some weak
equivalence `g : G ⟶ X` restricts to `f` along `j`, and `g ≫ p` is a Kan fibration with fibres
of cardinality below `κ`. The extension of the source is the dependent product along the
inclusion of the restricted target. The intermediate fibration, in the factorization of `f` used
by the proof, need not satisfy the cardinal bound. -/
theorem equivalenceExtension {κ : Cardinal.{v}} {i : A ⟶ B} [Mono i]
    {j : T ⟶ X} {r : T ⟶ A} {p : X ⟶ B} (hκ : κ.IsInaccessible)
    (h : IsPullback j r p i) (hp : KanBelow κ p) (f : Y ⟶ T) (hf : WeakEquivalence f)
    (hy : KanBelow κ (f ≫ r)) :
    ∃ (G : SSet.{v}) (a : Y ⟶ G) (g : G ⟶ X),
      IsPullback a f g j ∧ KanBelow κ (g ≫ p) ∧ WeakEquivalence g := by
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{v})
    (fibrations SSet.{v}) f
  have hi : anodyneExtensions d.i := by
    rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
    exact d.hi
  have : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).mp d.hi).2
  have : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  have : Fibration d.p := (fibration_iff _).mpr d.hp
  have : Mono j := h.mono_fst_of_mono
  have := hp.1
  have := hy.1
  obtain ⟨hg, wg⟩ := glue_deform h f d.i d.p d.fac hi
  exact ⟨Glue.obj j f, Glue.incl j f, Glue.proj j f, Glue.square j f,
    ⟨hg, Glue.small j f hκ h hp hy.2⟩, wg⟩

end SimplicialHoTT
