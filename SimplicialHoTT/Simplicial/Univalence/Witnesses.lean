/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Univalence.Maps
import SimplicialHoTT.Simplicial.Homotopy.WitnessSemantics
import SimplicialHoTT.Simplicial.Homotopy.WitnessSpace

/-!
# Representing equivalence witnesses

Every map `p : E ⟶ U` has a witness object `WitnessObject.ofDisplay p`: a simplicial set over
`U ⨯ U` whose maps from `B` over `(a, b)` correspond, naturally in `B`, to maps between the
pullbacks of `p` along `a` and `b` together with bi-inverse data over `B`, namely a left and a
right inverse and their two specified homotopies. It is built from a `MapObject` for `p` as the
simplicial set of inverse data for the universal map between the two families over the map
object. Over the universal map, the simplicial set of inverse data remembers both choices of
inverse and their specified paths. Compare its test families with arbitrary pullback
presentations of the two codes. Reflexivity picks out the identity map, with identity inverses
and constant homotopies.

Kapulkin and Lumsdaine (Definition 3.2.5) take instead the subobject of the internal hom
consisting of the weak equivalences; a witness object keeps the bi-inverse data.

## Main definitions

* `MapObject.witnessObject`: the witness object built from a `MapObject` for `p`.
* `WitnessObject.ofDisplay`: the witness object of an arbitrary map `p`.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open SimplicialHoTT.Labelled (InverseData BiInverse)
open SimplicialHoTT.Labelled.TestFamily
open scoped Simplicial

namespace SimplicialHoTT
universe u
namespace MapObject

variable {E U F P Q B X Y B' X' Y' : SSet.{u}} {p : E ⟶ U}
  {a : B ⟶ U} {r : X ⟶ B} {t : X ⟶ E}
  {a' : B' ⟶ U} {r' : X' ⟶ B'} {t' : X' ⟶ E}
  {A : F ⟶ U} {T : P ⟶ E} {R : P ⟶ F} {S : Q ⟶ F} {f : P ⟶ Q}

/-- A test family over a parameter is a pullback of the original display. -/
private theorem testSquare (h : IsPullback T R p A) {g : B ⟶ F} (e : g ≫ A = a) :
    IsPullback (orig R g ≫ T) (proj R g) p a := by
  rw [← e]
  exact (square R g).paste_horiz h

private def testIso (h : IsPullback T R p A) {g : B ⟶ F} (e : g ≫ A = a)
    (hx : IsPullback t r p a) : obj R g ≅ X :=
  (testSquare h e).isoIsPullback _ _ hx

section
variable (h : IsPullback T R p A) {g : B ⟶ F} (e : g ≫ A = a)
    (hx : IsPullback t r p a)

@[reassoc (attr := simp)] private theorem testIso_top :
    (testIso h e hx).hom ≫ t = orig R g ≫ T :=
  (testSquare h e).isoIsPullback_hom_fst _ _ hx

@[reassoc (attr := simp)] private theorem testIso_base :
    (testIso h e hx).hom ≫ r = proj R g :=
  (testSquare h e).isoIsPullback_hom_snd _ _ hx

end

private theorem testIso_natural (h : IsPullback T R p A) (g : B' ⟶ F) (σ : B ⟶ B')
    (e : (σ ≫ g) ≫ A = a) (e' : g ≫ A = a') (hx : IsPullback t r p a)
    (hx' : IsPullback t' r' p a') (i : X ⟶ X') (it : i ≫ t' = t) (ir : i ≫ r' = r ≫ σ) :
    (testIso h e hx).hom ≫ i = restrict R g σ ≫ (testIso h e' hx').hom := by
  apply hx'.hom_ext <;> simp only [Category.assoc, it, ir, testIso_top, testIso_base,
    testIso_base_assoc, restrict_orig_assoc, restrict_proj]

/-- Conjugate a commuting square by a pair of arbitrary isomorphisms. -/
private theorem transfer {i : X ⟶ X'} {j : Y ⟶ Y'} {α : P ≅ X} {β : Q ≅ Y}
    {P' Q' : SSet.{u}} {α' : P' ≅ X'} {β' : Q' ≅ Y'} {l : P ⟶ P'} {k : Q ⟶ Q'}
    (hi : α.hom ≫ i = l ≫ α'.hom) (hj : β.hom ≫ j = k ≫ β'.hom)
    {v : P ⟶ Q} {v' : P' ⟶ Q'} (hv : v ≫ k = l ≫ v') :
    (α.inv ≫ v ≫ β.hom) ≫ j = i ≫ α'.inv ≫ v' ≫ β'.hom := by
  rw [← cancel_epi α.hom, ← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, hj,
    ← Category.assoc, hv, ← Category.assoc α.hom, hi]
  simp

/-- The version of the same square for the selected homotopies. -/
private theorem transferPath {i : X ⟶ X'} {α : P ≅ X}
    {P' : SSet.{u}} {α' : P' ≅ X'} {l : P ⟶ P'}
    (hi : α.hom ≫ i = l ≫ α'.hom)
    {v : P ⊗ Δ[1] ⟶ P} {v' : P' ⊗ Δ[1] ⟶ P'} (hv : v ≫ l = l ▷ Δ[1] ≫ v') :
    (α.inv ▷ Δ[1] ≫ v ≫ α.hom) ≫ i = i ▷ Δ[1] ≫ α'.inv ▷ Δ[1] ≫ v' ≫ α'.hom := by
  have inv : α.inv ≫ l = i ≫ α'.inv := by
    rw [← cancel_epi α.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hi]
    simp
  rw [Category.assoc, Category.assoc, hi, ← Category.assoc v, hv, Category.assoc (l ▷ Δ[1]),
    ← comp_whiskerRight_assoc, inv, comp_whiskerRight_assoc]

/-- Restriction of the parameter preserves both inverse maps and both paths. -/
private theorem data_natural {w : f ≫ S = R} (d : InverseData w B') (σ : B ⟶ B') :
    let b := (d.pull σ).toBiInverse
    let b' := d.toBiInverse
    let i := restrict R d.base σ
    let j := restrict S d.base σ
    b.leftInv ≫ i = j ≫ b'.leftInv ∧
    b.rightInv ≫ i = j ≫ b'.rightInv ∧
    b.left.homotopy.h ≫ i = i ▷ Δ[1] ≫ b'.left.homotopy.h ∧
    b.right.homotopy.h ≫ j = j ▷ Δ[1] ≫ b'.right.homotopy.h :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {b : B ⟶ U} {q : Y ⟶ B} {s : Y ⟶ E}
  {b' : B' ⟶ U} {q' : Y' ⟶ B'} {s' : Y' ⟶ E} (M : MapObject p)

private abbrev sourcePB := IsPullback.of_hasPullback p (M.pair ≫ prod.fst)
private abbrev targetPB := IsPullback.of_hasPullback p (M.pair ≫ prod.snd)
private abbrev generic := M.decode M.sourcePB M.targetPB ⟨𝟙 M.F, by apply prod.hom_ext <;> simp⟩
private abbrev parameters (a b : B ⟶ U) :=
  {g : B ⟶ M.F // g ≫ M.pair = prod.lift a b}

private lemma firstCode (g : M.parameters a b) : g.val ≫ M.pair ≫ prod.fst = a := by
  rw [← Category.assoc, g.property, prod.lift_fst]

private lemma secondCode (g : M.parameters a b) : g.val ≫ M.pair ≫ prod.snd = b := by
  rw [← Category.assoc, g.property, prod.lift_snd]

private lemma mapOverTest (g : M.parameters a b) :
    (M.decode (testSquare M.sourcePB (M.firstCode g))
        (testSquare M.targetPB (M.secondCode g)) g).val =
      Labelled.TestFamily.map M.generic.property g.val := by
  apply (square _ _).hom_ext
  · rw [map_orig]
    exact M.natural _ _ M.sourcePB M.targetPB g ⟨𝟙 M.F, by apply prod.hom_ext <;> simp⟩ g.val
      (orig _ _) (orig _ _) rfl (square _ _).w rfl (square _ _).w (Category.comp_id _)
  · exact (M.decode _ _ g).property.trans (map_proj _ _).symm

private lemma mapOverIso (hx : IsPullback t r p a) (hy : IsPullback s q p b)
    (g : M.parameters a b) :
    (testIso M.sourcePB (M.firstCode g) hx).hom ≫ (M.decode hx hy g).val =
      Labelled.TestFamily.map M.generic.property g.val ≫
          (testIso M.targetPB (M.secondCode g) hy).hom := by
  rw [← M.mapOverTest g]
  exact (M.natural _ _ hx hy g g (𝟙 B) _ _ (testIso_top _ _ _)
    (by rw [testIso_base, Category.comp_id]) (testIso_top _ _ _)
    (by rw [testIso_base, Category.comp_id]) (Category.id_comp _)).symm

private abbrev space := InverseData.space M.generic.property
private abbrev project := InverseData.forget M.generic.property
private abbrev witnesses (a b : B ⟶ U) :=
  {e : B ⟶ M.space // e ≫ M.project ≫ M.pair = prod.lift a b}

private def split (a b : B ⟶ U) :
    M.witnesses a b ≃ Σ g : M.parameters a b, {e : B ⟶ M.space // e ≫ M.project = g.val} where
  toFun e := ⟨⟨e.val ≫ M.project, by rw [Category.assoc, e.property]⟩, ⟨e.val, rfl⟩⟩
  invFun z := ⟨z.2.val, by rw [← Category.assoc, z.2.property, z.1.property]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨g, hg⟩, ⟨e, he⟩⟩
    change e ≫ M.project = g at he
    subst g
    rfl

private def fibre (hx : IsPullback t r p a) (hy : IsPullback s q p b) (g : M.parameters a b) :
    {e : B ⟶ M.space // e ≫ M.project = g.val} ≃ BiInverse r q (M.decode hx hy g).val :=
  (InverseData.sectionsOver M.generic.property g.val).trans
    ((InverseData.fibreEquiv M.generic.property g.val).trans
      (biInverseCongr _ _ (testIso_base _ _ _) (testIso_base _ _ _) (M.mapOverIso hx hy g)))

private def assemble (r : X ⟶ B) (q : Y ⟶ B) :
    (Σ f : {f : X ⟶ Y // f ≫ q = r}, BiInverse r q f.val) ≃ Σ f : X ⟶ Y, BiInverse r q f where
  toFun z := ⟨z.1.val, z.2⟩
  invFun z := ⟨⟨z.1, z.2.over⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def decodeWitness (hx : IsPullback t r p a) (hy : IsPullback s q p b) :
    M.witnesses a b ≃ Σ f : X ⟶ Y, BiInverse r q f :=
  (M.split a b).trans ((Equiv.sigmaCongr (M.decode hx hy) (M.fibre hx hy)).trans (assemble r q))

private theorem witness_natural (hx : IsPullback t r p a) (hy : IsPullback s q p b)
    (hx' : IsPullback t' r' p a') (hy' : IsPullback s' q' p b')
    (e : M.witnesses a b) (e' : M.witnesses a' b')
    (σ : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y')
    (it : i ≫ t' = t) (ir : i ≫ r' = r ≫ σ) (js : j ≫ s' = s) (jq : j ≫ q' = q ≫ σ)
    (he : σ ≫ e'.val = e.val) :
    let z := M.decodeWitness hx hy e
    let z' := M.decodeWitness hx' hy' e'
    z.1 ≫ j = i ≫ z'.1 ∧
    z.2.leftInv ≫ i = j ≫ z'.2.leftInv ∧
    z.2.rightInv ≫ i = j ≫ z'.2.rightInv ∧
    z.2.left.homotopy.h ≫ i = i ▷ Δ[1] ≫ z'.2.left.homotopy.h ∧
    z.2.right.homotopy.h ≫ j = j ▷ Δ[1] ≫ z'.2.right.homotopy.h := by
  obtain ⟨e, h⟩ := e
  change σ ≫ e'.val = e at he
  subst e
  let g := (M.split a b ⟨σ ≫ e'.val, h⟩).1
  let g' := (M.split a' b' e').1
  have x := testIso_natural M.sourcePB g'.val σ (M.firstCode g) (M.firstCode g') hx hx' i it ir
  have y := testIso_natural M.targetPB g'.val σ (M.secondCode g) (M.secondCode g') hy hy' j js jq
  have d := data_natural (InverseData.decode e'.val) σ
  exact ⟨M.natural hx hy hx' hy' g g' σ i j it ir js jq rfl,
    transfer y x d.1, transfer y x d.2.1, transferPath x d.2.2.1, transferPath y d.2.2.2⟩

private def identitySection : M.witnesses (𝟙 U) (𝟙 U) :=
  (M.decodeWitness (IsPullback.id_horiz p) (IsPullback.id_horiz p)).symm
    ⟨𝟙 E, identityData p (𝟙 E) rfl⟩

private theorem identity_natural (hx : IsPullback t r p a) :
    M.decodeWitness hx hx ⟨a ≫ M.identitySection.val, by
      rw [Category.assoc, M.identitySection.property]; simp⟩ =
        ⟨𝟙 X, identityData r (𝟙 X) rfl⟩ := by
  let h := IsPullback.id_horiz p
  let e : M.witnesses a a := ⟨a ≫ M.identitySection.val, by
    rw [Category.assoc, M.identitySection.property]; simp⟩
  have w := M.witness_natural hx hx h h e M.identitySection a t t
    (Category.comp_id _) hx.w (Category.comp_id _) hx.w rfl
  have id : M.decodeWitness h h M.identitySection =
      ⟨𝟙 E, identityData p (𝟙 E) rfl⟩ := Equiv.apply_symm_apply _ _
  rw [id] at w
  change M.decodeWitness hx hx e = _
  generalize M.decodeWitness hx hx e = z at w ⊢
  obtain ⟨f, d⟩ := z
  have hf : f = 𝟙 X := hx.hom_ext (w.1.trans (by simp)) (d.over.trans (Category.id_comp _).symm)
  subst f
  apply congrArg (Sigma.mk (𝟙 X))
  apply BiInverse.ext
  · exact hx.hom_ext (w.2.1.trans (by simp [identityData]))
      (d.leftInv_over.trans (Category.id_comp _).symm)
  · exact hx.hom_ext (w.2.2.1.trans (by simp [identityData]))
      (d.rightInv_over.trans (Category.id_comp _).symm)
  · exact hx.hom_ext (w.2.2.2.1.trans (by simp [identityData])) d.left.over
  · exact hx.hom_ext (w.2.2.2.2.trans (by simp [identityData])) d.right.over

/-- Adjoin the full bi-inverse data to the universal map: the witness object whose simplices are
inverse data for the universal map between the two families over `M.F`. -/
def witnessObject : WitnessObject p where
  W := M.space
  pair := M.project ≫ M.pair
  refl := M.identitySection.val
  refl_pair := M.identitySection.property
  decode := M.decodeWitness
  decode_refl := M.identity_natural
  natural := M.witness_natural

end MapObject

/-- The representing simplicial set exists for every display, with no fibrancy or size
hypotheses: the witness object built from `MapObject.ofDisplay p`. -/
def WitnessObject.ofDisplay {E U : SSet.{u}} (p : E ⟶ U) : WitnessObject p :=
  (MapObject.ofDisplay p).witnessObject

end SimplicialHoTT
