/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.WitnessSemantics
import SimplicialHoTT.Univalence.SimplicialFunctions

/-!
# Comparing interpreted equivalence types with the witness classifier

The section isomorphism compares the two interpretations through all
five pieces of bi-inverse data. Its naturality identifies the representing
maps over each Kan context.

An `Interpretation` of a type of equivalences decodes its terms over every Kan context `Γ` as maps
of context extensions `Γ.A ⟶ Γ.B` with bi-inverse data over `Γ` (the map, two inverses and two
homotopies), naturally in `Γ`. A witness object `W` (`WitnessObject`) represents the same data by
maps into `W` over the pairs of codes. The section isomorphism `Interpretation.compare'` matches
the two. Applied to the variable, it gives the classifying map `toWitness'` from the context
extension by the interpreted type to `W`. If the map from `W` to the pairs of codes is a Kan
fibration, the resulting square is a pullback of simplicial sets, and over the context of pairs of
codes this gives an isomorphism `genericIso'` of the context extension with `W`.

`compare`, `toWitness` and `genericIso` are these constructions for the witness object of a
`WitnessSemantics`. For it, the context extension is identified with the pullback of `W` naturally
in the context, and the interpreted code classifies `W`.

## Main definitions

* `Interpretation`: a type of equivalences with a natural decoding of its terms.
* `Interpretation.compare'`: terms of the interpreted type correspond to maps into a witness
  object `W` over the pair of types.
* `Interpretation.toWitness'`: the classifying map from the context extension to `W`.
* `Interpretation.genericIso'`: if the map from `W` to the pairs of codes is a Kan fibration, then
  over the pairs of codes, the context extension is isomorphic to `W`.
* `Interpretation.compare`, `Interpretation.toWitness`, `Interpretation.genericIso`: the same
  constructions for the witness object of a `WitnessSemantics`.
* `Interpretation.totalIso`: the context extension is the pullback of `W` along the pair of types.

## Main results

* `Interpretation.compare'_natural`, `Interpretation.compare_natural`: the comparison commutes
  with substitution.
* `Interpretation.compare'_refl`, `Interpretation.compare_refl`: identity data correspond to the
  reflexivity of `W`.
* `Interpretation.toWitness'_isPullback`, `Interpretation.toWitness_isPullback`: the context
  extension is a pullback of `W`.
* `Interpretation.totalIso_natural`: the identification with the pullback is natural in the
  context.
* `Interpretation.classify_witness`: `W` is the pullback of the display along the interpreted code
  over the pairs of codes.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory Model Model.UnstructuredUniverse
open SimplicialHoTT.ClanPresentation
open HomotopicalAlgebra
open SimplicialHoTT.Labelled (BiInverse)
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- An interpreted type with a substitution-stable description of its terms: a type of
equivalences between two types, whose terms decode, naturally in the context, to maps of context
extensions with bi-inverse data. -/
structure Interpretation (M : Operations.{v}) where
  /-- The code of the type, for two types `A` and `B` over `Γ`. -/
  code : ∀ {Γ : Kan.{v}}, M.Ty Γ → M.Ty Γ → M.Ty Γ
  /-- The code commutes with substitution. -/
  subst : ∀ {Γ Δ : Kan.{v}} (A B : M.Ty Γ) (σ : Δ ⟶ Γ),
    code (σ ≫ A) (σ ≫ B) = σ ≫ code A B
  /-- Terms of `code A B` correspond to maps `Γ.A ⟶ Γ.B` with bi-inverse data over `Γ`. -/
  decode : ∀ {Γ : Kan.{v}} (A B : M.Ty Γ),
    M.Tm (code A B) ≃ Σ f : M.X A ⟶ M.X B, BiInverse (M.p A) (M.p B) f
  /-- Decoding commutes with substitution in all five components: the map, both inverses and both
  homotopies commute with the weakenings of the substitution. -/
  natural : ∀ {Γ Δ : Kan.{v}} (A B : M.Ty Γ) (σ : Δ ⟶ Γ) (t : M.Tm (code A B))
    (t' : M.Tm (code (σ ≫ A) (σ ≫ B))), t'.val = σ ≫ t.val →
    let z := decode (σ ≫ A) (σ ≫ B) t'
    let z' := decode A B t
    z.1 ≫ M.wk B σ = M.wk A σ ≫ z'.1 ∧
    z.2.leftInv ≫ M.wk A σ = M.wk B σ ≫ z'.2.leftInv ∧
    z.2.rightInv ≫ M.wk A σ = M.wk B σ ≫ z'.2.rightInv ∧
    z.2.left.homotopy.h ≫ M.wk A σ = M.wk A σ ▷ Δ[1] ≫ z'.2.left.homotopy.h ∧
    z.2.right.homotopy.h ≫ M.wk B σ = M.wk B σ ▷ Δ[1] ≫ z'.2.right.homotopy.h

namespace Interpretation

variable {M : Operations.{v}} (I : Interpretation M)

section WitnessObject

/-! ### Witness objects -/

variable (W : WitnessObject M.D.ambient.tp) {Γ Δ : Kan.{v}} (A B : M.Ty Γ)

/-- Terms of the interpreted type correspond to maps `Γ ⟶ W` over the pair of types `(A, B)`:
both decode to the same bi-inverse data. -/
def compare' : M.Tm (I.code A B) ≃
    {e : Γ.obj ⟶ W.W // e ≫ W.pair = prod.lift A.hom B.hom} :=
  (I.decode A B).trans (W.decode (M.square A) (M.square B)).symm

theorem compare'_decode (t : M.Tm (I.code A B)) :
    W.decode (M.square A) (M.square B) (I.compare' W A B t) = I.decode A B t :=
  Equiv.apply_symm_apply _ _

/-- A term that decodes to the identity data corresponds to the reflexivity of `W`: the comparison
sends it to `A.hom ≫ W.refl`. -/
theorem compare'_refl (t : M.Tm (I.code A A))
    (ht : I.decode A A t = ⟨𝟙 _, identityData (M.p A) (𝟙 _) rfl⟩) :
    (I.compare' W A A t).val = A.hom ≫ W.refl := by
  have h := (W.decode (M.square A) (M.square A)).injective
    (((I.compare'_decode W A A t).trans ht).trans (W.decode_refl (M.square A)).symm)
  exact congrArg Subtype.val h

/-- A map into a substituted family is determined by its base component
and its image in the original family. -/
private theorem wk_ext (σ : Δ ⟶ Γ) {T : SSet.{v}} {a b : T ⟶ M.X (σ ≫ A)}
    (h : a ≫ M.wk A σ = b ≫ M.wk A σ)
    (e : a ≫ M.p (σ ≫ A) = b ≫ M.p (σ ≫ A)) : a = b := by
  apply (M.square (σ ≫ A)).hom_ext _ e
  rw [← M.wk_x A σ, ← Category.assoc, h, Category.assoc]

private theorem data_ext (σ : Δ ⟶ Γ)
    {z z' : Σ f : M.X (σ ≫ A) ⟶ M.X (σ ≫ B), BiInverse (M.p (σ ≫ A)) (M.p (σ ≫ B)) f}
    (hf : z.1 ≫ M.wk B σ = z'.1 ≫ M.wk B σ)
    (hl : z.2.leftInv ≫ M.wk A σ = z'.2.leftInv ≫ M.wk A σ)
    (hr : z.2.rightInv ≫ M.wk A σ = z'.2.rightInv ≫ M.wk A σ)
    (hH : z.2.left.homotopy.h ≫ M.wk A σ = z'.2.left.homotopy.h ≫ M.wk A σ)
    (hK : z.2.right.homotopy.h ≫ M.wk B σ = z'.2.right.homotopy.h ≫ M.wk B σ) :
    z = z' := by
  rcases z with ⟨f, d⟩
  rcases z' with ⟨g, e⟩
  have h : f = g := wk_ext B σ hf (d.over.trans e.over.symm)
  subst g
  apply congrArg (Sigma.mk f)
  exact BiInverse.ext
    (wk_ext A σ hl (d.leftInv_over.trans e.leftInv_over.symm))
    (wk_ext A σ hr (d.rightInv_over.trans e.rightInv_over.symm))
    (wk_ext A σ hH (d.left.over.trans e.left.over.symm))
    (wk_ext B σ hK (d.right.over.trans e.right.over.symm))

/-- The representing section for a substituted term is literally the
composite of the original section with the substitution. -/
theorem compare'_natural (σ : Δ ⟶ Γ) (t : M.Tm (I.code A B))
    (t' : M.Tm (I.code (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (I.compare' W (σ ≫ A) (σ ≫ B) t').val = σ.hom ≫ (I.compare' W A B t).val := by
  let e := I.compare' W A B t
  let e' : {f : Δ.obj ⟶ W.W // f ≫ W.pair = prod.lift (σ ≫ A).hom (σ ≫ B).hom} :=
    ⟨σ.hom ≫ e.val, by
      rw [Category.assoc, e.property]
      exact (prod.comp_lift σ.hom A.hom B.hom).trans rfl⟩
  have h := W.natural (M.square (σ ≫ A)) (M.square (σ ≫ B)) (M.square A) (M.square B)
    e' e σ.hom (M.wk A σ) (M.wk B σ) (M.wk_x A σ) (M.wk_p A σ)
    (M.wk_x B σ) (M.wk_p B σ) rfl
  have H := I.natural A B σ t t' ht
  dsimp only [e] at h
  rw [I.compare'_decode] at h
  refine congrArg Subtype.val ((W.decode (M.square (σ ≫ A)) (M.square (σ ≫ B))).injective
    (a₂ := e') ?_)
  rw [I.compare'_decode]
  exact data_ext A B σ (H.1.trans h.1.symm) (H.2.1.trans h.2.1.symm)
    (H.2.2.1.trans h.2.2.1.symm) (H.2.2.2.1.trans h.2.2.2.1.symm)
    (H.2.2.2.2.trans h.2.2.2.2.symm)

section Total

/-- The variable in the context representing terms of the equivalence type. -/
def generic : M.Tm (I.code (M.U.disp (I.code A B) ≫ A) (M.U.disp (I.code A B) ≫ B)) :=
  ⟨M.U.var _, (M.U.var_tp _).trans (I.subst A B _).symm⟩

/-- The classifying map obtained by applying the comparison to the variable. -/
def toWitness' : M.X (I.code A B) ⟶ W.W :=
  (I.compare' W _ _ (I.generic A B)).val

-- Under this option `@[reassoc]` states `toWitness'_over_assoc` in the same form as
-- `toWitness_over_assoc` below.
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem toWitness'_over :
    I.toWitness' W A B ≫ W.pair = M.p (I.code A B) ≫ prod.lift A.hom B.hom :=
  (I.compare' W _ _ (I.generic A B)).property.trans (prod.comp_lift _ _ _).symm

private theorem compare'_congr {A' B' : M.Ty Γ} (ha : A = A') (hb : B = B')
    (t : M.Tm (I.code A B)) (u : M.Tm (I.code A' B')) (e : t.val = u.val) :
    (I.compare' W A B t).val = (I.compare' W A' B' u).val := by
  subst A' B'
  rw [Subtype.ext e]

/-- Every generalized element of the context extension is evaluated
by the original term comparison. -/
theorem toWitness'_apply (r : Δ ⟶ M.U.ext (I.code A B)) (σ : Δ ⟶ Γ)
    (hr : r ≫ M.U.disp (I.code A B) = σ)
    (t : M.Tm (I.code (σ ≫ A) (σ ≫ B))) (ht : r ≫ M.U.var (I.code A B) = t.val) :
    r.hom ≫ I.toWitness' W A B = (I.compare' W _ _ t).val := by
  let d := M.U.disp (I.code A B)
  let s : M.Tm (I.code (r ≫ d ≫ A) (r ≫ d ≫ B)) :=
    ⟨r ≫ (I.generic A B).val, by rw
        [Category.assoc, (I.generic A B).property, I.subst (d ≫ A) (d ≫ B) r]⟩
  exact (I.compare'_natural W _ _ r (I.generic A B) s rfl).symm.trans
    (I.compare'_congr W _ _ ((Category.assoc r d A).symm.trans (congrArg (· ≫ A) hr))
      ((Category.assoc r d B).symm.trans (congrArg (· ≫ B) hr)) s t ht)

private theorem witness_ext' {r s : Δ ⟶ M.U.ext (I.code A B)}
    (hw : r.hom ≫ I.toWitness' W A B = s.hom ≫ I.toWitness' W A B)
    (hp : r ≫ M.U.disp (I.code A B) = s ≫ M.U.disp (I.code A B)) : r = s := by
  let σ := s ≫ M.U.disp (I.code A B)
  let t : M.Tm (I.code (σ ≫ A) (σ ≫ B)) := ⟨r ≫ M.U.var (I.code A B), by
    rw [Category.assoc, M.U.var_tp, ← Category.assoc, hp, I.subst]⟩
  let u : M.Tm (I.code (σ ≫ A) (σ ≫ B)) := ⟨s ≫ M.U.var (I.code A B), by
    rw [Category.assoc, M.U.var_tp, ← Category.assoc, I.subst]⟩
  rw [I.toWitness'_apply W A B r σ hp t rfl, I.toWitness'_apply W A B s σ rfl u rfl] at hw
  have h : t = u := (I.compare' W _ _).injective (Subtype.ext hw)
  exact (M.U.disp_pullback _).hom_ext (congrArg Subtype.val h) hp

/-- The comparison is a pullback square in ordinary simplicial sets.
A priori the comparison is tested only on Kan contexts. Its proposed
pullback is itself Kan, so the inverse exists on that very context. -/
theorem toWitness'_isPullback [Fibration W.pair] :
    IsPullback (I.toWitness' W A B) (M.p (I.code A B)) W.pair (prod.lift A.hom B.hom) := by
  let a := prod.lift A.hom B.hom
  let Z : Kan.{v} := ⟨pullback W.pair a, kan.domain Γ.property
    (kan.baseChange (IsPullback.of_hasPullback W.pair a)
      ((fibration_iff _).mp ‹Fibration W.pair›))⟩
  let σ : Z ⟶ Γ := ObjectProperty.homMk (pullback.snd W.pair a)
  let e : {e : Z.obj ⟶ W.W // e ≫ W.pair = prod.lift (σ ≫ A).hom (σ ≫ B).hom} :=
    ⟨pullback.fst W.pair a, (pullback.condition (f := W.pair) (g := a)).trans
      (prod.comp_lift σ.hom A.hom B.hom)⟩
  let t := (I.compare' W (σ ≫ A) (σ ≫ B)).symm e
  let g : Z ⟶ M.U.ext (I.code A B) :=
    M.U.substCons σ _ t.val (t.property.trans (I.subst A B σ))
  have gp : g ≫ M.U.disp (I.code A B) = σ := M.U.substCons_disp ..
  have gp' : g.hom ≫ M.p (I.code A B) = pullback.snd W.pair a := congrArg (fun f => f.hom) gp
  have gw : g.hom ≫ I.toWitness' W A B = pullback.fst W.pair a :=
    (I.toWitness'_apply W A B g σ gp t (M.U.substCons_var ..)).trans
      (congrArg Subtype.val ((I.compare' W _ _).apply_symm_apply e))
  let d : M.U.ext (I.code A B) ⟶ Z :=
    ObjectProperty.homMk (pullback.lift _ _ (I.toWitness'_over W A B))
  have dw : d.hom ≫ pullback.fst W.pair a = I.toWitness' W A B := pullback.lift_fst ..
  have dp : d.hom ≫ pullback.snd W.pair a = M.p (I.code A B) := pullback.lift_snd ..
  have dg : d ≫ g = 𝟙 _ := by
    apply I.witness_ext' W A B
    · change (d.hom ≫ g.hom) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, gw, dw, Category.id_comp]
    · rw [Category.assoc, gp, Category.id_comp]
      exact ObjectProperty.hom_ext _ dp
  have gd : g.hom ≫ d.hom = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, dw, gw, Category.id_comp]
    · rw [Category.assoc, dp, gp', Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨I.toWitness'_over W A B⟩
    ⟨d.hom, g.hom, congrArg (fun f => f.hom) dg, gd⟩ dw dp

end Total

section GenericPair

/-- The Kan context representing two types. -/
abbrev codePairs (M : Operations.{v}) : Kan.{v} :=
  ⟨M.D.ambient.Ty ⨯ M.D.ambient.Ty, by
    have : IsFibrant M.D.ambient.Ty := M.D.closed.types
    change IsFibrant _
    exact isFibrant_of_fibration (prod.snd : _ ⟶ M.D.ambient.Ty)⟩

/-- The first code of a pair, as a type over the context of pairs of codes. -/
abbrev first (M : Operations.{v}) : M.Ty (codePairs M) :=
  ObjectProperty.homMk prod.fst

/-- The second code of a pair, as a type over the context of pairs of codes. -/
abbrev second (M : Operations.{v}) : M.Ty (codePairs M) :=
  ObjectProperty.homMk prod.snd

/-- The actual code for the family of equivalences over pairs of codes. -/
abbrev equivCode := I.code (first M) (second M)

variable [Fibration W.pair]

private theorem generic_square' :
    IsPullback (I.toWitness' W (first M) (second M)) (M.p I.equivCode)
      W.pair (𝟙 (M.D.ambient.Ty ⨯ M.D.ambient.Ty)) := by
  have h := I.toWitness'_isPullback W (first M) (second M)
  have e : prod.lift (first M).hom (second M).hom = 𝟙 (M.D.ambient.Ty ⨯ M.D.ambient.Ty) := by
    apply prod.hom_ext <;> simp [first, second] <;> rfl
  erw [e] at h
  exact h

/-- At the generic pair the comparison identifies the two total spaces. -/
def genericIso' : M.X I.equivCode ≅ W.W := by
  have := (I.generic_square' W).isIso_fst_of_isIso
  exact asIso (I.toWitness' W (first M) (second M))

end GenericPair

end WitnessObject

section WitnessSemantics

/-! ### Witness semantics -/

variable (W : WitnessSemantics M.D.ambient.tp) {Γ Δ : Kan.{v}} (A B : M.Ty Γ)

/-- Terms of the interpreted type correspond to maps `Γ ⟶ W` over the pair of types `(A, B)`:
`compare'` for the witness object of `W`. -/
def compare : M.Tm (I.code A B) ≃
    {e : Γ.obj ⟶ W.W // e ≫ W.pair = prod.lift A.hom B.hom} :=
  I.compare' W.toWitnessObject A B

theorem compare_decode (t : M.Tm (I.code A B)) :
    W.decode (M.square A) (M.square B) (I.compare W A B t) = I.decode A B t :=
  I.compare'_decode W.toWitnessObject A B t

theorem compare_refl (t : M.Tm (I.code A A))
    (ht : I.decode A A t = ⟨𝟙 _, identityData (M.p A) (𝟙 _) rfl⟩) :
    (I.compare W A A t).val = A.hom ≫ W.refl :=
  I.compare'_refl W.toWitnessObject A t ht

/-- The representing section for a substituted term is literally the
composite of the original section with the substitution. -/
theorem compare_natural (σ : Δ ⟶ Γ) (t : M.Tm (I.code A B))
    (t' : M.Tm (I.code (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (I.compare W (σ ≫ A) (σ ≫ B) t').val = σ.hom ≫ (I.compare W A B t).val :=
  I.compare'_natural W.toWitnessObject A B σ t t' ht

section Total

/-- The classifying map obtained by applying the comparison to the variable: `toWitness'` for the
witness object of `W`. -/
def toWitness : M.X (I.code A B) ⟶ W.W :=
  I.toWitness' W.toWitnessObject A B

-- `@[reassoc]` generates the statement of `toWitness_over_assoc` under this option, which
-- determines how its implicit arguments are unified.
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem toWitness_over :
    I.toWitness W A B ≫ W.pair = M.p (I.code A B) ≫ prod.lift A.hom B.hom :=
  I.toWitness'_over W.toWitnessObject A B

private theorem compare_congr {A' B' : M.Ty Γ} (ha : A = A') (hb : B = B')
    (t : M.Tm (I.code A B)) (u : M.Tm (I.code A' B')) (e : t.val = u.val) :
    (I.compare W A B t).val = (I.compare W A' B' u).val :=
  I.compare'_congr W.toWitnessObject A B ha hb t u e

/-- Every generalized element of the context extension is evaluated
by the original term comparison. -/
theorem toWitness_apply (r : Δ ⟶ M.U.ext (I.code A B)) (σ : Δ ⟶ Γ)
    (hr : r ≫ M.U.disp (I.code A B) = σ)
    (t : M.Tm (I.code (σ ≫ A) (σ ≫ B))) (ht : r ≫ M.U.var (I.code A B) = t.val) :
    r.hom ≫ I.toWitness W A B = (I.compare W _ _ t).val :=
  I.toWitness'_apply W.toWitnessObject A B r σ hr t ht

/-- In particular the generic map is stable under substitution of both codes. -/
@[reassoc]
theorem toWitness_natural (σ : Δ ⟶ Γ) :
    (M.U.substWk σ (I.code A B) _ (I.subst A B σ).symm).hom ≫ I.toWitness W A B =
      I.toWitness W (σ ≫ A) (σ ≫ B) := by
  let d := M.U.disp (I.code (σ ≫ A) (σ ≫ B))
  let s := I.generic (σ ≫ A) (σ ≫ B)
  let t : M.Tm (I.code ((d ≫ σ) ≫ A) ((d ≫ σ) ≫ B)) :=
    ⟨s.val, by rw [Category.assoc, Category.assoc]; exact s.property⟩
  exact (I.toWitness_apply W A B _ (d ≫ σ) (M.U.substWk_disp ..) t
    (M.U.substWk_var ..)).trans
    (I.compare_congr W _ _ (Category.assoc _ _ _) (Category.assoc _ _ _) t s rfl)

private theorem witness_ext {r s : Δ ⟶ M.U.ext (I.code A B)}
    (hw : r.hom ≫ I.toWitness W A B = s.hom ≫ I.toWitness W A B)
    (hp : r ≫ M.U.disp (I.code A B) = s ≫ M.U.disp (I.code A B)) : r = s :=
  I.witness_ext' W.toWitnessObject A B hw hp

/-- The comparison is a pullback square in ordinary simplicial sets.
A priori the comparison is tested only on Kan contexts. Its proposed
pullback is itself Kan, so the inverse exists on that very context. -/
theorem toWitness_isPullback :
    IsPullback (I.toWitness W A B) (M.p (I.code A B)) W.pair (prod.lift A.hom B.hom) :=
  haveI := W.fibration
  I.toWitness'_isPullback W.toWitnessObject A B

/-- The total space of the interpreted type represents the entire
pullback of the witness family. -/
def totalIso : M.X (I.code A B) ≅ pullback W.pair (prod.lift A.hom B.hom) :=
  (I.toWitness_isPullback W A B).isoPullback

@[reassoc (attr := simp)]
theorem totalIso_fst :
    (I.totalIso W A B).hom ≫ pullback.fst _ _ = I.toWitness W A B :=
  (I.toWitness_isPullback W A B).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem totalIso_snd :
    (I.totalIso W A B).hom ≫ pullback.snd _ _ = M.p (I.code A B) :=
  (I.toWitness_isPullback W A B).isoPullback_hom_snd

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
/-- Reindex the witness family along the maps between the contexts. -/
def witnessRestriction (σ : Δ ⟶ Γ) :
    pullback W.pair (prod.lift (σ ≫ A).hom (σ ≫ B).hom) ⟶
      pullback W.pair (prod.lift A.hom B.hom) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ σ.hom) (by
    rw [pullback.condition, Category.assoc, prod.comp_lift σ.hom]
    rfl)

theorem totalIso_natural (σ : Δ ⟶ Γ) :
    (M.U.substWk σ (I.code A B) _ (I.subst A B σ).symm).hom ≫ (I.totalIso W A B).hom =
      (I.totalIso W (σ ≫ A) (σ ≫ B)).hom ≫ witnessRestriction W A B σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, totalIso_fst, toWitness_natural, Category.assoc, witnessRestriction,
      pullback.lift_fst, totalIso_fst]
  · rw [Category.assoc, totalIso_snd, Category.assoc, witnessRestriction, pullback.lift_snd,
      ← Category.assoc, totalIso_snd]
    exact congrArg (fun f => f.hom) (M.U.substWk_disp σ (I.code A B) _ (I.subst A B σ).symm)

end Total

section GenericPair

private theorem generic_square :
    IsPullback (I.toWitness W (first M) (second M)) (M.p I.equivCode)
      W.pair (𝟙 (M.D.ambient.Ty ⨯ M.D.ambient.Ty)) :=
  haveI := W.fibration
  I.generic_square' W.toWitnessObject

/-- At the generic pair the comparison identifies the two total spaces: `genericIso'` for the
witness object of `W`. -/
def genericIso : M.X I.equivCode ≅ W.W :=
  haveI := W.fibration
  I.genericIso' W.toWitnessObject

@[reassoc (attr := simp)]
theorem genericIso_over : (I.genericIso W).hom ≫ W.pair = M.p I.equivCode :=
  (I.generic_square W).w.trans (Category.comp_id _)

@[reassoc (attr := simp)]
theorem genericIso_inv_over : (I.genericIso W).inv ≫ M.p I.equivCode = W.pair := by
  rw [← I.genericIso_over W, Iso.inv_hom_id_assoc]

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
/-- The interpreted code classifies the original witness object. -/
theorem classify_witness :
    IsPullback ((I.genericIso W).inv ≫ M.x I.equivCode) W.pair M.D.ambient.tp I.equivCode.hom := by
  have h : IsPullback (I.genericIso W).inv W.pair (M.p I.equivCode)
      (𝟙 (M.D.ambient.Ty ⨯ M.D.ambient.Ty)) :=
    IsPullback.of_horiz_isIso ⟨(I.genericIso_inv_over W).trans (Category.comp_id _).symm⟩
  have d := h.paste_horiz (M.square I.equivCode)
  rw [Category.id_comp] at d
  exact d

end GenericPair

end WitnessSemantics

end Interpretation
end SimplicialHoTT
