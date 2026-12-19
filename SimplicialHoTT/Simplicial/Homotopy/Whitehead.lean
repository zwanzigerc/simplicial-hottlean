/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
module

public import SimplicialHoTT.Simplicial.Homotopy.Frames

/-!
# Whitehead's theorem over an arbitrary simplicial base

Let `p : X ⟶ B` and `q : Y ⟶ B` be Kan fibrations and `f : X ⟶ Y` a map over `B`. If `f` is a
weak equivalence, it has a homotopy inverse over `B`, with both homotopies over `B`
(`nonempty_frameWitness_of_weakEquivalence`). Together with `BiInverse.weakEquivalence` this
shows that `f` has bi-inverse data over `B` if and only if it is a weak equivalence
(`nonempty_biInverse_iff_weakEquivalence`). The base itself need not be a Kan complex.

Factor a weak equivalence over the base as an anodyne extension followed by a trivial
fibration. A retraction of the first factor and a section of the second compose to give an
inverse over the base. The two homotopies come from lifting cylinders; the second uses
`sliceHomotopy_of_anodyne`, for two maps over the base that agree on an anodyne subobject.

## Main results

* `sliceHomotopy_of_anodyne`: maps over `B` into a Kan fibration that agree on an anodyne
  subobject are homotopic over `B`.
* `nonempty_frameWitness_of_weakEquivalence`: a weak equivalence between Kan fibrations over `B`
  is a homotopy equivalence over `B`.
* `nonempty_biInverse_iff_weakEquivalence`: Whitehead's theorem for bi-inverse data: a map over
  `B` between Kan fibrations has bi-inverse data over `B` if and only if it is a weak
  equivalence.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled

variable {X Y Z B : SSet.{u}}

private abbrev vertexFace (e : Fin 2) : (Δ[1] : SSet.{u}).Subcomplex :=
  stdSimplex.face {e}

private abbrev ends : (Δ[1] : SSet.{u}).Subcomplex := vertexFace 0 ⊔ vertexFace 1
private abbrev start : (vertexFace 0 : SSet.{u}) ⟶ ends := Subcomplex.homOfLE le_sup_left
private abbrev finish : (vertexFace 1 : SSet.{u}) ⟶ ends := Subcomplex.homOfLE le_sup_right

private lemma endsPushout (K : SSet.{u}) :
    IsPushout (K ◁ Subcomplex.homOfLE (bot_le : ⊥ ≤ vertexFace 0))
      (K ◁ Subcomplex.homOfLE (bot_le : ⊥ ≤ vertexFace 1))
      (K ◁ start) (K ◁ finish) := by
  have h : Subcomplex.BicartSq.{u} ⊥ (vertexFace 0) (vertexFace 1) ends :=
    ⟨rfl, by simp [vertexFace, stdSimplex.face_inter_face]⟩
  exact h.isPushout.map (tensorLeft K)

private lemma ends_ext {a b : Z ⊗ ends ⟶ Y} (h : Z ◁ start ≫ a = Z ◁ start ≫ b)
    (k : Z ◁ finish ≫ a = Z ◁ finish ≫ b) : a = b :=
  (endsPushout Z).hom_ext h k

/-- Two maps over the same base that agree on an anodyne subobject are homotopic over that base,
by the pushout product with the two endpoints. Here `q` is a Kan fibration, `f` and `g` have the
same composite with `q`, and the homotopy runs from `f` to `g`. -/
theorem sliceHomotopy_of_anodyne {i : X ⟶ Z} (hi : anodyneExtensions i)
    (q : Y ⟶ B) [Fibration q] (f g : Z ⟶ Y) (eq : i ≫ f = i ≫ g) (over : f ≫ q = g ≫ q) :
    Nonempty (SliceHomotopy (g ≫ q) q f g) := by
  let ψ := (endsPushout Z).desc (fst _ _ ≫ f) (fst _ _ ≫ g)
    (by ext _ ⟨_, x⟩; exact False.elim x.property)
  have ψ₀ : Z ◁ start ≫ ψ = fst _ _ ≫ f := (endsPushout Z).inl_desc _ _ _
  have ψ₁ : Z ◁ finish ≫ ψ = fst _ _ ≫ g := (endsPushout Z).inr_desc _ _ _
  have ψq : ψ ≫ q = fst Z ends ≫ g ≫ q := by
    apply ends_ext
    · rw [← Category.assoc, ψ₀, Category.assoc, over, whiskerLeft_fst_assoc]
    · rw [← Category.assoc, ψ₁, Category.assoc, whiskerLeft_fst_assoc]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ends.ι
  have hP := anodyneExtensions_pushoutObjObjι' P hi
  have : HasLiftingProperty P.ι q := hP _ (mem_fibrations q)
  let φ : P.pt ⟶ Y := P.isPushout.desc ψ (fst X Δ[1] ≫ i ≫ g) (by
    change i ▷ (ends : SSet.{u}) ≫ ψ = X ◁ ends.ι ≫ fst _ _ ≫ i ≫ g
    rw [whiskerLeft_fst_assoc]
    apply ends_ext
    · rw [whisker_exchange_assoc, ψ₀, whiskerRight_fst_assoc, eq, whiskerLeft_fst_assoc]
    · rw [whisker_exchange_assoc, ψ₁, whiskerRight_fst_assoc, whiskerLeft_fst_assoc])
  have hl : P.inl ≫ φ = ψ := P.isPushout.inl_desc _ _ _
  have hr : P.inr ≫ φ = fst _ _ ≫ i ≫ g := P.isPushout.inr_desc _ _ _
  have sq : CommSq φ P.ι q (fst Z Δ[1] ≫ g ≫ q) := by
    refine ⟨P.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hl, ψq, P.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [← Category.assoc, hr, Category.assoc, Category.assoc, P.inr_ι_assoc]
      exact (whiskerRight_fst_assoc _ _ _).symm
  have ends_lift : Z ◁ ends.ι ≫ sq.lift = ψ := by
    rw [show Z ◁ ends.ι = P.inl ≫ P.ι from P.inl_ι.symm, Category.assoc, sq.fac_left, hl]
  refine ⟨⟨.mk' sq.lift ?_ ?_, sq.fac_right⟩⟩
  · rw [ι₀_eq_isoProdDeltaZero_inv_δ₁, ← stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ,
      show (vertexFace 0).ι = start ≫ ends.ι from rfl,
      Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ends_lift, ψ₀,
      whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom, Iso.inv_hom_id_assoc]
  · rw [ι₁_eq_isoProdDeltaZero_inv_δ₀, ← stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ,
      show (vertexFace 1).ι = finish ≫ ends.ι from rfl,
      Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ends_lift, ψ₁,
      whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom, Iso.inv_hom_id_assoc]

/-- A weak equivalence of Kan fibrations over `B` has a simplicial homotopy inverse over `B`, with
both homotopies over `B`. No fibrancy of `B` is required. -/
theorem nonempty_frameWitness_of_weakEquivalence (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    [Fibration p] [Fibration q] (over : f ≫ q = p) (hw : WeakEquivalence f) :
    Nonempty (FrameWitness p q f) := by
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) f
  have hi : anodyneExtensions d.i := by
    rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
    exact d.hi
  have wi : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).mp d.hi).2
  have wp : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp d.p := by
    rw [← modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
      mem_trivialFibrations_iff]
    exact ⟨(HomotopicalAlgebra.fibration_iff _).mpr d.hp, wp⟩
  -- Retract the anodyne factor over B and split the trivial fibration.
  have : HasLiftingProperty d.i p := hi p (mem_fibrations p)
  have sq : CommSq (𝟙 X) d.i p (d.p ≫ q) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, d.fac, over]⟩
  have := isSplitEpi_of_rlp_monomorphisms hp
  let s := section_ d.p
  have hs : s ≫ d.p = 𝟙 Y := IsSplitEpi.id d.p
  have sg : (s ≫ sq.lift) ≫ p = q := by
    rw [Category.assoc, sq.fac_right, ← Category.assoc, hs, Category.id_comp]
  -- The maps f ≫ s and d.i agree after projection to Y.
  have w : (f ≫ s) ≫ d.p = d.i ≫ d.p := by rw [Category.assoc, hs, Category.comp_id, d.fac]
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms hp (f ≫ s) d.i w
  have h : SliceHomotopy p (d.p ≫ q) (f ≫ s) d.i := by
    refine ⟨H, ?_⟩
    rw [← Category.assoc, hH, w, d.fac, Category.assoc, over]
  have left := h.postcomp sq.lift sq.fac_right
  rw [sq.fac_left, Category.assoc] at left
  -- The maps sq.lift ≫ f and d.p agree on the anodyne subobject.
  obtain ⟨K⟩ := sliceHomotopy_of_anodyne hi q (sq.lift ≫ f) d.p
    (by rw [← Category.assoc, sq.fac_left, Category.id_comp, d.fac])
    (by rw [Category.assoc, over, sq.fac_right])
  have right := K.precomp s (show s ≫ d.p ≫ q = q by rw [← Category.assoc, hs, Category.id_comp])
  rw [hs, ← Category.assoc s sq.lift] at right
  exact ⟨⟨over, s ≫ sq.lift, sg, left, right⟩⟩

/-- Whitehead's theorem for the two-inverse formulation of equivalence: a map `f` over `B` between
Kan fibrations `p` and `q` has bi-inverse data over `B` if and only if it is a weak equivalence.
No fibrancy of `B` is required. -/
theorem nonempty_biInverse_iff_weakEquivalence (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    [Fibration p] [Fibration q] (over : f ≫ q = p) :
    Nonempty (BiInverse p q f) ↔ WeakEquivalence f :=
  ⟨fun ⟨w⟩ ↦ w.weakEquivalence, fun hw ↦
    (nonempty_frameWitness_of_weakEquivalence p q f over hw).map FrameWitness.toBiInverse⟩

end SimplicialHoTT.Labelled
