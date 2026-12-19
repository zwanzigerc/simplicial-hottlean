/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
module

public import SimplicialHoTT.Simplicial.Homotopy.Whitehead

/-!
# Extending a left inverse and its specified homotopy

Let `f : X ⟶ Y` be a weak equivalence over `B` between Kan fibrations `p` and `q`, and let
monomorphisms `x : X' ⟶ X` and `y : Y' ⟶ Y` form a pullback square with `f` and a weak
equivalence `f' : X' ⟶ Y'`. `extend_left` shows that a map `g : Y' ⟶ X` over `B`, given with a
homotopy over `B` from `f' ≫ g` to `x`, extends to a map `G : Y ⟶ X` over `B` with a homotopy
over `B` from `f ≫ G` to the identity of `X`. The extension restricts to `g` and to the given
homotopy as equalities of maps.

Write M(f) for the mapping cylinder, with the zero end attached to `Y` via `f`. A map `G` with
such a homotopy is a map from M(f) to `X` over `B` that is the identity on the free end `X`. The
desired map is an extension from the union of the free end `X` and M(f') inside M(f). This union
includes by a trivial cofibration, so the extension exists because `p` is a Kan fibration.

## Main results

* `extend_left`: a partial left inverse and its homotopy extend simultaneously, as described
  above.
-/

public section
universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled

/- A point off the attaching locus survives unchanged in a pushout of sets.
Use its characteristic function as a test map out of the pushout. -/
private lemma off_attachment {A C D E : Type u} {i : A ⟶ C} {j : A ⟶ D}
    {a : C ⟶ E} {b : D ⟶ E} (po : IsPushout i j a b)
    {z : C} (hz : z ∉ Set.range i) :
    (∀ w : C, a z = a w → z = w) ∧ (∀ v : D, a z ≠ b v) := by
  classical
  let test : C ⟶ Option C := ↾fun w => if z = w then some w else none
  let empty : D ⟶ Option C := ↾fun _ => none
  have cond : i ≫ test = j ≫ empty := by
    apply ConcreteCategory.hom_ext
    intro v
    have h : z ≠ i v := fun e => hz ⟨v, e.symm⟩
    change (if z = i v then some (i v) else none) = none
    simp [h]
  let d := po.desc test empty cond
  have left (w : C) : d (a w) = if z = w then some w else none :=
    ConcreteCategory.congr_hom (po.inl_desc _ _ _) w
  have right (v : D) : d (b v) = none :=
    ConcreteCategory.congr_hom (po.inr_desc _ _ _) v
  constructor
  · intro w e
    by_contra h
    have k := congrArg (fun u => d u) e
    rw [left, left] at k
    simp [h] at k
  · intro v e
    have k := congrArg (fun u => d u) e
    rw [left, right] at k
    simp at k

variable {B X Y X' Y' M M' U : SSet.{u}} {f : X ⟶ Y} {a : X ⊗ Δ[1] ⟶ M} {b : Y ⟶ M}
  {f' : X' ⟶ Y'} {a' : X' ⊗ Δ[1] ⟶ M'} {b' : Y' ⟶ M'}
  {x : X' ⟶ X} {y : Y' ⟶ Y} {m : M' ⟶ M}

private lemma ends_disjoint {n : SimplexCategoryᵒᵖ} (z : X.obj n) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app n z ∉ Set.range ((ι₀ : X ⟶ X ⊗ Δ[1]).app n) := by
  rintro ⟨w, e⟩
  exact (show (0 : Fin 2) ≠ 1 by decide)
    (congrArg (fun v : (X ⊗ Δ[1]).obj n => (stdSimplex.objEquiv v.2).toOrderHom 0) e)

private lemma free_mono (po : IsPushout ι₀ f a b) : Mono (ι₁ ≫ a) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro z w e
  exact congrArg Prod.fst ((off_attachment (po.app n) (ends_disjoint z)).1 (ι₁.app n w) e)

private lemma cylinder_mono [Mono x] [Mono y] [Mono b] (po : IsPushout ι₀ f a b)
    (po' : IsPushout ι₀ f' a' b') (ha : a' ≫ m = x ▷ Δ[1] ≫ a)
    (hb : b' ≫ m = y ≫ b) : Mono m := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have left (z : (X' ⊗ Δ[1]).obj n) :
      m.app n (a'.app n z) = a.app n ((x ▷ Δ[1]).app n z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ha n) z
  have right (v : Y'.obj n) : m.app n (b'.app n v) = b.app n (y.app n v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hb n) v
  have off (z : (X' ⊗ Δ[1]).obj n) (hz : z ∉ Set.range (ι₀.app n)) :
      (x ▷ Δ[1]).app n z ∉ Set.range (ι₀.app n) := by
    rintro ⟨w, e⟩
    have h := congrArg Prod.snd e
    exact hz ⟨z.1, Prod.ext rfl h⟩
  intro z w e
  obtain (⟨z, rfl⟩ | ⟨z, rfl, hz⟩) := Types.eq_or_eq_of_isPushout' (po'.flip.app n) z <;>
    obtain (⟨w, rfl⟩ | ⟨w, rfl, hw⟩) := Types.eq_or_eq_of_isPushout' (po'.flip.app n) w
  · rw [right, right] at e
    have ez := (mono_iff_injective ((y ≫ b).app n)).mp inferInstance (a₁ := z) (a₂ := w) e
    rw [ez]
  · rw [right, left] at e
    exact ((off_attachment (po.app n) (off w hw)).2 _ e.symm).elim
  · rw [left, right] at e
    exact ((off_attachment (po.app n) (off z hz)).2 _ e).elim
  · rw [left, left] at e
    have k := (off_attachment (po.app n) (off z hz)).1 _ e
    have h := congrArg Prod.snd k
    have ez : z = w := Prod.ext
      ((mono_iff_injective (x.app n)).mp inferInstance (congrArg Prod.fst k)) h
    rw [ez]

/- The smaller mapping cylinder meets the free end in exactly X'. -/
private lemma union_mono [Mono x] [Mono m] (po : IsPushout ι₀ f a b)
    (po' : IsPushout ι₀ f' a' b') (ha : a' ≫ m = x ▷ Δ[1] ≫ a)
    (hb : b' ≫ m = y ≫ b) {u : X ⟶ U} {v : M' ⟶ U} {j : U ⟶ M}
    (pu : IsPushout x (ι₁ ≫ a') u v) (hu : u ≫ j = ι₁ ≫ a) (hv : v ≫ j = m) :
    Mono j := by
  have hi := free_mono po
  rw [NatTrans.mono_iff_mono_app]
  intro n
  have pb : IsPullback (x.app n) ((ι₁ ≫ a').app n) ((ι₁ ≫ a).app n) (m.app n) := by
    rw [Types.isPullback_iff]
    refine ⟨NatTrans.congr_app (show x ≫ ι₁ ≫ a = (ι₁ ≫ a') ≫ m by
        rw [Category.assoc, ha, ι₁_comp_assoc]) n,
      fun z w e => (mono_iff_injective (x.app n)).mp inferInstance e.1, ?_⟩
    intro z w e
    have h := off_attachment (po.app n) (ends_disjoint z)
    obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := Types.eq_or_eq_of_isPushout (po'.app n) w
    · have k := e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app ha n) w)
      have d := h.1 ((x ▷ Δ[1]).app n w) k
      have ds := congrArg Prod.snd d
      have ew : (ι₁ : X' ⟶ X' ⊗ Δ[1]).app n w.1 = w := Prod.ext rfl ds
      exact ⟨w.1, (congrArg Prod.fst d).symm, congrArg (fun t => a'.app n t) ew⟩
    · have k := e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hb n) w)
      exact (h.2 (y.app n w) k).elim
  exact Types.mono_of_isPushout_of_isPullback (pu.app n) pb (NatTrans.congr_app hu n)
    (NatTrans.congr_app hv n) (fun _ _ _ _ e => (mono_iff_injective (m.app n)).mp inferInstance e)

private lemma attached_anodyne (po : IsPushout ι₀ f a b) : anodyneExtensions b :=
  anodyneExtensions.of_isPushout po.flip (anodyneExtensions_ι₀ X)

private lemma free_anodyne [WeakEquivalence f] (po : IsPushout ι₀ f a b) :
    anodyneExtensions (ι₁ ≫ a) := by
  have ht : trivialCofibrations SSet.{u} b := by
    rw [modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
    exact attached_anodyne po
  have wb := ((mem_trivialCofibrations_iff _).mp ht).2
  let r := po.desc (fst _ _ ≫ f) (𝟙 Y) (by simp)
  have br : b ≫ r = 𝟙 Y := po.inr_desc _ _ _
  have ar : a ≫ r = fst _ _ ≫ f := po.inl_desc _ _ _
  have wr := weakEquivalence_of_precomp_of_fac br
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff, modelCategoryQuillen.cofibration_iff]
  exact ⟨free_mono po, weakEquivalence_of_postcomp_of_fac
    (show (ι₁ ≫ a) ≫ r = f by rw [Category.assoc, ar, ι₁_fst_assoc])⟩

private lemma union_anodyne [Mono x] [Mono y] [WeakEquivalence f] [WeakEquivalence f']
    (po : IsPushout ι₀ f a b) (po' : IsPushout ι₀ f' a' b')
    (ha : a' ≫ m = x ▷ Δ[1] ≫ a) (hb : b' ≫ m = y ≫ b)
    {u : X ⟶ U} {v : M' ⟶ U} {j : U ⟶ M}
    (pu : IsPushout x (ι₁ ≫ a') u v) (hu : u ≫ j = ι₁ ≫ a) (hv : v ≫ j = m) :
    anodyneExtensions j := by
  have hb' : trivialCofibrations SSet.{u} b := by
    rw [modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
    exact attached_anodyne po
  have mb := (modelCategoryQuillen.cofibration_iff b).mp
    ((mem_trivialCofibrations_iff _).mp hb').1
  have mm := cylinder_mono po po' ha hb
  have wu : WeakEquivalence u := by
    have h := anodyneExtensions.of_isPushout pu (free_anodyne po')
    rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
      mem_trivialCofibrations_iff] at h
    exact h.2
  have hi := free_anodyne po
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff] at hi ⊢
  have wi := hi.2
  exact ⟨(modelCategoryQuillen.cofibration_iff _).mpr (union_mono po po' ha hb pu hu hv),
    weakEquivalence_of_precomp_of_fac hu⟩

/-- Extend the inverse on the left, together with the specified homotopy,
over any commutative square of weak equivalences with monic vertical maps. -/
private theorem extend_left_aux (p : X ⟶ B) (q : Y ⟶ B) (over : f ≫ q = p)
    [Fibration p] [WeakEquivalence f] [Mono x] [Mono y] [WeakEquivalence f']
    (comm : x ≫ f = f' ≫ y) (g : Y' ⟶ X) (hg : g ≫ p = y ≫ q)
    (H : SliceHomotopy (x ≫ p) p (f' ≫ g) x)
    (po : IsPushout ι₀ f a b) (po' : IsPushout ι₀ f' a' b')
    {u : X ⟶ U} {v : M' ⟶ U} (pu : IsPushout x (ι₁ ≫ a') u v) :
    ∃ (G : Y ⟶ X) (_ : G ≫ p = q) (K : SliceHomotopy p p (f ≫ G) (𝟙 X)),
      y ≫ G = g ∧ (x ▷ Δ[1]) ≫ K.homotopy.h = H.homotopy.h := by
  let m := po'.desc (x ▷ Δ[1] ≫ a) (y ≫ b) (by
    rw [ι₀_comp_assoc, po.w, ← Category.assoc, comm, Category.assoc])
  have ha : a' ≫ m = x ▷ Δ[1] ≫ a := po'.inl_desc _ _ _
  have hb : b' ≫ m = y ≫ b := po'.inr_desc _ _ _
  let j := pu.desc (ι₁ ≫ a) m (by rw [Category.assoc, ha, ι₁_comp_assoc])
  have hu : u ≫ j = ι₁ ≫ a := pu.inl_desc _ _ _
  have hv : v ≫ j = m := pu.inr_desc _ _ _
  have hj := union_anodyne po po' ha hb pu hu hv
  have : HasLiftingProperty j p := hj _ (mem_fibrations p)
  let r := po.desc (fst _ _ ≫ p) q (by rw [ι₀_fst_assoc, over])
  have ar : a ≫ r = fst _ _ ≫ p := po.inl_desc _ _ _
  have br : b ≫ r = q := po.inr_desc _ _ _
  let h := po'.desc H.homotopy.h g H.homotopy.h₀
  have ah : a' ≫ h = H.homotopy.h := po'.inl_desc _ _ _
  have bh : b' ≫ h = g := po'.inr_desc _ _ _
  let t := pu.desc (𝟙 X) h (by rw [Category.assoc, ah, H.homotopy.h₁, Category.comp_id])
  have ut : u ≫ t = 𝟙 X := pu.inl_desc _ _ _
  have vt : v ≫ t = h := pu.inr_desc _ _ _
  have sq : CommSq t j p r := by
    refine ⟨pu.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, ut, Category.id_comp, ← Category.assoc, hu,
        Category.assoc, ar, ι₁_fst_assoc]
    · rw [← Category.assoc, vt, ← Category.assoc, hv]
      apply po'.hom_ext
      · rw [← Category.assoc, ah, H.over, ← Category.assoc a' m, ha, Category.assoc,
          ar, whiskerRight_fst_assoc]
      · rw [← Category.assoc, bh, hg, ← Category.assoc, hb, Category.assoc, br]
  have ml : m ≫ sq.lift = h := by rw [← hv, Category.assoc, sq.fac_left, vt]
  refine ⟨b ≫ sq.lift, by rw [Category.assoc, sq.fac_right, br],
    ⟨.mk' (a ≫ sq.lift) ?_ ?_, ?_⟩, ?_, ?_⟩
  · rw [← Category.assoc, po.w, Category.assoc]
  · rw [← Category.assoc, ← hu, Category.assoc, sq.fac_left, ut]
  · rw [Homotopy.mk'_h, Category.assoc, sq.fac_right, ar]
  · rw [← Category.assoc, ← hb, Category.assoc, ml, bh]
  · rw [Homotopy.mk'_h, ← Category.assoc, ← ha, Category.assoc, ml, ah]

/-- A partial left inverse and its homotopy extend simultaneously. Let `f` be a weak equivalence
over the base between Kan fibrations, and let monomorphisms `x` and `y` form a pullback square
with `f` and a weak equivalence `f'`. A map `g : Y' ⟶ X` over the base with a homotopy over the
base from `f' ≫ g` to `x` extends to a map `G : Y ⟶ X` over the base with a homotopy over the
base from `f ≫ G` to the identity: `y ≫ G = g`, and the homotopy restricts to the given one. The
proof uses only the commutativity of the pullback square once both monos are given. -/
theorem extend_left {B X Y X' Y' : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    (over : f ≫ q = p) [Fibration p] [Fibration q] [WeakEquivalence f]
    (x : X' ⟶ X) (y : Y' ⟶ Y) (f' : X' ⟶ Y') [Mono x] [Mono y] [WeakEquivalence f']
    (pb : IsPullback x f' f y) (g : Y' ⟶ X) (hg : g ≫ p = y ≫ q)
    (H : SliceHomotopy (x ≫ p) p (f' ≫ g) x) :
    ∃ (G : Y ⟶ X) (_ : G ≫ p = q) (K : SliceHomotopy p p (f ≫ G) (𝟙 X)),
      y ≫ G = g ∧ (x ▷ Δ[1]) ≫ K.homotopy.h = H.homotopy.h :=
  extend_left_aux p q over pb.w g hg H (IsPushout.of_hasPushout ι₀ f)
    (IsPushout.of_hasPushout ι₀ f') (IsPushout.of_hasPushout _ _)

end SimplicialHoTT.Labelled
