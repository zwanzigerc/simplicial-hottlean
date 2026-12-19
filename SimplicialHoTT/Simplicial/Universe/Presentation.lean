/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.Basic

/-!
# Presenting a small Kan fibration by labels

A Kan fibration whose fibres have cardinality below `κ` is isomorphic over its base to the
projection of a labelled family whose supports have cardinality below `κ`, with labels in any
type of cardinality `κ`. Choose an injection of each fibre into the same set of labels. On the
support the simplicial operators are transported along these injections. Outside the support
they fix every label.

## Main results

* `presentation_with_labels`: a labelling that is injective on each fibre presents the fibration
  as a labelled family in which every simplex carries its prescribed label.
* `exists_presentation`: if the label type has cardinality `κ`, such a labelling exists, so the
  fibration is isomorphic over its base to the projection of a small labelled family.
-/

open CategoryTheory HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u

variable {X B : SSet.{u}}

/-- Present a fibration using the prescribed fibrewise injective labelling. For a Kan fibration
`p` whose fibres have cardinality below `κ`, there is a labelled family whose supports have
cardinality below `κ` and whose projection is a Kan fibration isomorphic to `p` over the base, by
an isomorphism under which each simplex of the domain of `p` carries its prescribed label. -/
theorem presentation_with_labels (p : X ⟶ B) {L : Type u} (κ : Cardinal.{u})
    (hs : SmallMap κ p) [Fibration p] (label : ∀ n, X.obj n → L)
    (inj : ∀ n (x y : X.obj n), p.app n x = p.app n y → label n x = label n y → x = y) :
    ∃ (F : Family B L) (e : F.total ≅ X),
      e.hom ≫ p = F.proj ∧ F.Small κ ∧ Fibration F.proj ∧
      ∀ n (x : X.obj n), (e.inv.app n x).val.2 = label n x := by
  classical
  let supp (n : SimplexCategoryᵒᵖ) (b : B.obj n) : Set L :=
    {l | ∃ x : X.obj n, p.app n x = b ∧ label n x = l}
  let act {n m : SimplexCategoryᵒᵖ} (i : n ⟶ m) (b : B.obj n) (l : L) :=
    if h : l ∈ supp n b then label m (X.map i h.choose) else l
  have act_label {n m} (i : n ⟶ m) (x : X.obj n) :
      act i (p.app n x) (label n x) = label m (X.map i x) := by
    have h : label n x ∈ supp n (p.app n x) := ⟨x, rfl, rfl⟩
    unfold act
    rw [dite_eq_left h, inj n h.choose x h.choose_spec.1 h.choose_spec.2]
  let F : Family B L := {
    supp := supp
    act := act
    mem := by
      rintro n m i _ _ ⟨x, rfl, rfl⟩
      exact ⟨X.map i x, p.naturality_apply i x, (act_label i x).symm⟩
    off := fun _ _ _ h ↦ dite_eq_right h
    id := by
      rintro n _ _ ⟨x, rfl, rfl⟩
      rw [act_label, X.map_id]
      rfl
    comp := by
      rintro n m k i f _ _ ⟨x, rfl, rfl⟩
      rw [act_label, act_label, ← p.naturality_apply i x, act_label, X.map_comp]
      rfl }
  let e (n) : X.obj n ≃ F.total.obj n := {
    toFun := fun x ↦ ⟨(p.app n x, label n x), x, rfl, rfl⟩
    invFun := fun z ↦ z.2.choose
    left_inv := fun x ↦ by
      have h : label n x ∈ supp n (p.app n x) := ⟨x, rfl, rfl⟩
      exact inj n _ x h.choose_spec.1 h.choose_spec.2
    right_inv := fun z ↦ Subtype.ext (Prod.ext z.2.choose_spec.1 z.2.choose_spec.2) }
  let iso : X ≅ F.total := NatIso.ofComponents (fun n ↦ (e n).toIso) (by
    intro n m i
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact p.naturality_apply i x
    · exact (act_label i x).symm)
  have over : iso.inv ≫ p = F.proj := by
    apply (cancel_epi iso.hom).mp
    rw [Iso.hom_inv_id_assoc]
    rfl
  refine ⟨F, iso.symm, over, ?_, ?_, fun _ _ => rfl⟩
  · intro n b
    let read (l : supp n b) : {x : X.obj n // p.app n x = b} :=
      ⟨l.2.choose, l.2.choose_spec.1⟩
    have hi : Function.Injective read := by
      intro l l' h
      exact Subtype.ext (l.2.choose_spec.2.symm.trans
        ((congrArg (fun x ↦ label n x.val) h).trans l'.2.choose_spec.2))
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hi) (hs n b)
  · rw [← over]
    infer_instance

/-- A degreewise `κ`-small Kan fibration is isomorphic over its base to the projection of a
`κ`-small labelled family with the prescribed label set `L`, provided `L` has cardinality `κ`. -/
theorem exists_presentation (p : X ⟶ B) (L : Type u) (κ : Cardinal.{u})
    (hL : Cardinal.mk L = κ) (hs : SmallMap κ p) [Fibration p] :
    ∃ (F : Family B L) (e : F.total ≅ X),
      e.hom ≫ p = F.proj ∧ F.Small κ ∧ Fibration F.proj := by
  classical
  let j (n : SimplexCategoryᵒᵖ) (b : B.obj n) :
      {x : X.obj n // p.app n x = b} ↪ L :=
    (show Nonempty ({x : X.obj n // p.app n x = b} ↪ L) from
      (hs n b).le.trans_eq hL.symm).some
  let label (n : SimplexCategoryᵒᵖ) (x : X.obj n) := j n (p.app n x) ⟨x, rfl⟩
  have label_eq (n) (x : X.obj n) (b : B.obj n) (h : p.app n x = b) :
      label n x = j n b ⟨x, h⟩ := by subst b; rfl
  have inj (n) (x y : X.obj n) (hb : p.app n x = p.app n y) (hl : label n x = label n y) :
      x = y := by
    rw [label_eq n x _ hb] at hl
    exact congrArg Subtype.val ((j n (p.app n y)).injective hl)
  obtain ⟨F, e, he, h, hf, _⟩ := presentation_with_labels p κ hs label inj
  exact ⟨F, e, he, h, hf⟩

end SimplicialHoTT.Labelled
