/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Universe.Universe
import SimplicialHoTT.Simplicial.Universe.Presentation

/-!
# The universal Kan fibration and ordinary classification

The projection of the universal labelled family `El κ L` is a Kan fibration whose fibres have
cardinality below `κ` in every degree. Conversely, if the label type `L` has cardinality `κ`,
every Kan fibration whose fibres have cardinality below `κ` is a pullback of that projection:
label its fibres, present it as a labelled family, and take the classifying map of that family.
No chosen fibre labels, inaccessible cardinal or fibrancy of the base is required. With the
canonical labels, the elements of the initial ordinal of `κ`, this characterizes the Kan
fibrations with fibres of cardinality below `κ` as the pullbacks of the projection of the
universal family `universal κ`.

These are the analogues of Lemma 2.1.10 (the universal map is a fibration) and Corollary 2.1.12
(weak universality for small fibrations) of Kapulkin and Lumsdaine, together with the converse.

## Main definitions

* `universal`: the universal family with labels `κ.ord.ToType`.

## Main results

* `kan_projection`: the projection of `El κ L` is a Kan fibration.
* `small_projection`: its fibres have cardinality below `κ` in every degree.
* `classify_ordinary`: if `L` has cardinality `κ`, every Kan fibration with fibres of cardinality
  below `κ` is a pullback of the projection of `El κ L`.
* `classification_iff`: for such `L`, a map is a Kan fibration with fibres of cardinality below
  `κ` if and only if it is a pullback of the projection of `El κ L`.
* `universal_iff`: the same characterization for `universal κ`, for every cardinal `κ`.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

variable {X B : SSet.{u}} {κ : Cardinal.{u}} {L : Type u}

/-- The family on each simplex is the family stored in its code. -/
theorem decode_simplex {n : SimplexCategory} (s : SSet.stdSimplex.obj n ⟶ universeSet κ L) :
    (El κ L).reindex s = (SSet.yonedaEquiv s : Code κ L (op n)).1 := by
  have e := classify_code (κ := κ) (L := L) (n := n) (SSet.yonedaEquiv s)
  rw [Equiv.symm_apply_apply] at e
  exact (congrArg (El κ L).reindex e.symm).trans (decode_classify _ _ _)

/-- The fibres of the universal family have cardinality below `κ` in every degree. -/
theorem small_projection (κ : Cardinal.{u}) (L : Type u) :
    SmallMap κ (El κ L).proj :=
  (El κ L).smallMap (fun n c => c.2.1 n (vertex n))

/-- The projection of the universal family is a Kan fibration. Pull the lifting problem back
along its bottom simplex, solve it in the family stored there, and compose its solution with the
comparison map. -/
theorem kan_projection (κ : Cardinal.{u}) (L : Type u) : Fibration (El κ L).proj := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).mpr
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {a s} sq => ?_⟩
  let i := (SSet.horn (n + 1) j).ι
  have h : Fibration ((El κ L).reindex s).proj := by
    rw [decode_simplex]
    exact (SSet.yonedaEquiv s : Code κ L _).2.2
  have pb := (El κ L).isPullback s
  have t : CommSq (pb.lift a i sq.w) i ((El κ L).reindex s).proj (𝟙 _) :=
    ⟨by rw [pb.lift_snd, Category.comp_id]⟩
  exact ⟨⟨⟨t.lift ≫ (El κ L).comparison s,
    by rw [← Category.assoc, t.fac_left, pb.lift_fst],
    by rw [Category.assoc, pb.w, ← Category.assoc, t.fac_right, Category.id_comp]⟩⟩⟩

/-- If the supports of a labelled family `F` have cardinality below `κ` and its projection is a
Kan fibration, then that projection is a pullback of the projection of `El κ L` along the
classifying map of `F`. -/
theorem classify_labelled (F : Family B L) (hs : F.Small κ) (hf : Fibration F.proj) :
    ∃ t : F.total ⟶ (El κ L).total, IsPullback t F.proj (El κ L).proj (classify F hs hf) := by
  have h : ∃ t : ((El κ L).reindex (classify F hs hf)).total ⟶ (El κ L).total,
      IsPullback t ((El κ L).reindex (classify F hs hf)).proj (El κ L).proj
        (classify F hs hf) := ⟨_, (El κ L).isPullback _⟩
  rwa [decode_classify] at h

/-- If the label type has cardinality `κ`, every Kan fibration whose fibres have cardinality
below `κ` in every degree is a pullback of the projection of the universal family `El κ L`. No
chosen fibre labels, inaccessible cardinal or fibrancy of `B` is required. -/
theorem classify_ordinary (p : X ⟶ B) (hs : SmallMap κ p) [Fibration p]
    (hL : Cardinal.mk L = κ) :
    ∃ (χ : B ⟶ universeSet κ L) (t : X ⟶ (El κ L).total),
      IsPullback t p (El κ L).proj χ := by
  obtain ⟨F, e, he, h, hf⟩ := exists_presentation p L κ hL hs
  obtain ⟨t, ht⟩ := classify_labelled F h hf
  have a : IsPullback e.inv p F.proj (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by rw [← he, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  have b := a.paste_horiz ht
  rw [Category.id_comp] at b
  exact ⟨_, _, b⟩

/-- Exact classification with a label type of size `κ`: a map is a Kan fibration whose fibres
have cardinality below `κ` in every degree if and only if it is a pullback of the projection of
`El κ L`. -/
theorem classification_iff (p : X ⟶ B) (hL : Cardinal.mk L = κ) :
    Fibration p ∧ SmallMap κ p ↔
      ∃ (χ : B ⟶ universeSet κ L) (t : X ⟶ (El κ L).total),
        IsPullback t p (El κ L).proj χ := by
  constructor
  · rintro ⟨hf, hs⟩
    exact classify_ordinary p hs hL
  · rintro ⟨χ, t, h⟩
    refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).mpr
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback h
        ((SSet.modelCategoryQuillen.fibration_iff _).mp (kan_projection κ L))), ?_⟩
    intro n b
    let j (x : {x : X.obj n // p.app n x = b}) :
        {y : (El κ L).total.obj n // (El κ L).proj.app n y = χ.app n b} :=
      ⟨t.app n x.val, (congrArg (fun g : X ⟶ universeSet κ L => g.app n x.val) h.w).trans
        (congrArg (fun z => χ.app n z) x.property)⟩
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := j) ?_)
      (small_projection κ L n _)
    intro x y e
    exact Subtype.ext (Types.ext_of_isPullback (h.app n) (congrArg Subtype.val e)
      (x.property.trans y.property.symm))

/-- The universal family with canonical labels. Canonical labels are the elements of the initial
ordinal of the cutoff `κ`, a type of cardinality `κ`. -/
abbrev universal (κ : Cardinal.{u}) := El κ κ.ord.ToType

/-- Classification of small Kan fibrations: for every cardinal `κ`, a map is a Kan fibration
whose fibres have cardinality below `κ` in every degree if and only if it is a pullback of the
projection of the universal family `universal κ`. -/
theorem universal_iff (κ : Cardinal.{u}) (p : X ⟶ B) :
    Fibration p ∧ SmallMap κ p ↔
      ∃ (χ : B ⟶ universeSet κ κ.ord.ToType) (t : X ⟶ (universal κ).total),
        IsPullback t p (universal κ).proj χ :=
  classification_iff p (Cardinal.mk_ord_toType κ)

end SimplicialHoTT.Labelled
