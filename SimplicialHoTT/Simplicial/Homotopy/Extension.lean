/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.InverseData
import SimplicialHoTT.Simplicial.Homotopy.LeftExtension
import SimplicialHoTT.Simplicial.Homotopy.RightExtension

/-!
# Extending bi-inverse data along a monomorphism of parameters

Let `f : X ⟶ Y` be a map over `B` between Kan fibrations `p` and `q`, let `a : T ⟶ B` be a
parameter and `i : S ⟶ T` a monomorphism. `InverseData.extend` shows that inverse data over
`i ≫ a` extend to inverse data over `a` whose restriction along `i` is exactly the given data,
provided that the maps of test families induced by `f` over `a` and over `i ≫ a` are weak
equivalences.

Lift each partial inverse and each specified interval map into the family over the larger
parameter. Then `extend_left` (`SimplicialHoTT.Simplicial.Homotopy.LeftExtension`) and
`extend_right` (`SimplicialHoTT.Simplicial.Homotopy.RightExtension`) extend the two halves of
the data; the two extension lemmas apply independently. Projection to the original families
recovers all four maps on restriction.

## Main results

* `InverseData.extend`: inverse data extend along a monomorphism of parameters, with the given
  restriction, under the hypotheses above.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled.InverseData
open TestFamily

universe u
variable {B X Y T S : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

private lemma lift_inverse (a : T ⟶ B) (i : S ⟶ T)
    (g : obj q (i ≫ a) ⟶ X) (hg : g ≫ p = orig q (i ≫ a) ≫ q) :
    ∃ g' : obj q (i ≫ a) ⟶ obj p a,
      g' ≫ proj p a = restrict q a i ≫ proj q a ∧ g' ≫ orig p a = g := by
  have h : g ≫ p = (restrict q a i ≫ proj q a) ≫ a := by
    rw [hg, (square q _).w, restrict_proj, Category.assoc]
  exact ⟨(square p a).lift _ _ h, (square p a).lift_snd _ _ _, (square p a).lift_fst _ _ _⟩

private lemma lift_homotopy (a : T ⟶ B) (i : S ⟶ T) {g : obj p (i ≫ a) ⟶ X}
    (H : SliceHomotopy (orig p (i ≫ a) ≫ p) p g (orig p (i ≫ a)))
    (z : obj p (i ≫ a) ⟶ obj p a) (hz : z ≫ proj p a = restrict p a i ≫ proj p a)
    (hz' : z ≫ orig p a = g) :
    ∃ H' : SliceHomotopy (restrict p a i ≫ proj p a) (proj p a) z (restrict p a i),
      H'.homotopy.h ≫ orig p a = H.homotopy.h := by
  let r := restrict p a i ≫ proj p a
  have h : H.homotopy.h ≫ p = (fst _ _ ≫ r) ≫ a := by
    unfold r
    rw [H.over, (square p _).w, restrict_proj, Category.assoc, Category.assoc]
  let k := (square p a).lift _ _ h
  have hk : k ≫ orig p a = H.homotopy.h := (square p a).lift_fst _ _ _
  have hr : k ≫ proj p a = fst _ _ ≫ r := (square p a).lift_snd _ _ _
  refine ⟨⟨.mk' k ?_ ?_, hr⟩, hk⟩
  · apply (square p a).hom_ext
    · rw [Category.assoc, hk, H.homotopy.h₀, hz']
    · rw [Category.assoc, hr, ι₀_fst_assoc, hz]
  · apply (square p a).hom_ext
    · rw [Category.assoc, hk, H.homotopy.h₁, restrict_orig]
    · rw [Category.assoc, hr, ι₁_fst_assoc]

private lemma project_inverse (a : T ⟶ B) {g : obj q a ⟶ obj p a}
    (hg : g ≫ proj p a = proj q a) : (g ≫ orig p a) ≫ p = orig q a ≫ q := by
  rw [Category.assoc, (square p _).w, ← Category.assoc, hg, (square q _).w]

private lemma project_homotopy (a : T ⟶ B) {z : obj p a ⟶ obj p a}
    (H : SliceHomotopy (proj p a) (proj p a) z (𝟙 _)) :
    (H.homotopy.h ≫ orig p a) ≫ p = fst _ _ ≫ orig p a ≫ p := by
  rw [Category.assoc, (square p _).w, ← Category.assoc, H.over, Category.assoc]

/-- Both partial inverses and both prescribed homotopies extend, provided the map on each of the
two test families is a weak equivalence: for Kan fibrations `p` and `q`, a monomorphism
`i : S ⟶ T`, and weak equivalences `TestFamily.map w a` and `TestFamily.map w (i ≫ a)`, inverse
data over `i ≫ a` extend to inverse data over `a` whose restriction along `i` is the given data. -/
theorem extend {w : f ≫ q = p} [Fibration p] [Fibration q]
    (a : T ⟶ B) (i : S ⟶ T) [Mono i] (d : InverseData w S) (hd : d.base = i ≫ a)
    (h1 : WeakEquivalence (TestFamily.map w a))
    (h2 : WeakEquivalence (TestFamily.map w (i ≫ a))) :
    ∃ e : InverseData w T, e.base = a ∧ e.pull i = d := by
  rcases d with ⟨b, l, r, hl, hr, H, K⟩
  change b = i ≫ a at hd
  subst b
  obtain ⟨l', hl', el⟩ := lift_inverse a i l hl
  obtain ⟨r', hr', er⟩ := lift_inverse a i r hr
  obtain ⟨H', eH⟩ := lift_homotopy a i H (TestFamily.map w (i ≫ a) ≫ l')
    (by rw [Category.assoc, hl', restrict_proj, restrict_proj, map_proj_assoc])
    (by rw [Category.assoc, el])
  obtain ⟨K', eK⟩ := lift_homotopy a i K (r' ≫ TestFamily.map w a)
    (by rw [Category.assoc, map_proj, hr'])
    (by rw [Category.assoc, map_orig, ← Category.assoc, er])
  obtain ⟨L, hL, A, tL, tA⟩ := extend_left (proj p a) (proj q a) (TestFamily.map w a)
    (map_proj w a) (restrict p a i) (restrict q a i) (TestFamily.map w (i ≫ a))
    (restrict_map_square w a i) l' hl' H'
  obtain ⟨R, hR, C, tR, tC⟩ := extend_right (proj p a) (proj q a) (TestFamily.map w a)
    (map_proj w a) (restrict q a i) r' hr' K'
  have tL' : restrict q a i ≫ L ≫ orig p a = l := by rw [← Category.assoc, tL, el]
  have tR' : restrict q a i ≫ R ≫ orig p a = r := by rw [← Category.assoc, tR, er]
  have tA' : restrict p a i ▷ Δ[1] ≫ A.homotopy.h ≫ orig p a = H.homotopy.h := by
    rw [← Category.assoc, tA, eH]
  have tC' : restrict q a i ▷ Δ[1] ≫ C.homotopy.h ≫ orig q a = K.homotopy.h := by
    rw [← Category.assoc, tC, eK]
  refine ⟨⟨a, L ≫ orig p a, R ≫ orig p a, project_inverse a hL, project_inverse a hR,
    ⟨.mk' (A.homotopy.h ≫ orig p a) ?_ ?_, project_homotopy a A⟩,
    ⟨.mk' (C.homotopy.h ≫ orig q a) ?_ ?_, project_homotopy a C⟩⟩, rfl, ?_⟩
  · rw [← Category.assoc, A.homotopy.h₀, Category.assoc]
  · rw [← Category.assoc, A.homotopy.h₁, Category.id_comp]
  · rw [← Category.assoc, C.homotopy.h₀, Category.assoc, map_orig, Category.assoc]
  · rw [← Category.assoc, C.homotopy.h₁, Category.id_comp]
  · apply InverseData.ext
    · rfl
    · intro n t x _ h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app tL' n) ⟨(t, x), h⟩
    · intro n t x _ h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app tR' n) ⟨(t, x), h⟩
    · intro n t x _ h s
      let z : (obj p (i ≫ a) ⊗ Δ[1]).obj n := (⟨(t, x), h⟩, s)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app tA' n) z
    · intro n t x _ h s
      let z : (obj q (i ≫ a) ⊗ Δ[1]).obj n := (⟨(t, x), h⟩, s)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app tC' n) z

end SimplicialHoTT.Labelled.InverseData
