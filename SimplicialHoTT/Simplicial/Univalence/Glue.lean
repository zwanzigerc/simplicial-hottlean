/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SimplicialPi
import SimplicialHoTT.Simplicial.Clan.CardinalBounds
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Extension along a monomorphism

The dependent product along a mono extends a map on the subobject: for a monomorphism
`j : T ⟶ X` and a map `f : Y ⟶ T`, the dependent product of `f` along `j` is a map
`Glue.proj j f : Glue.obj j f ⟶ X`. Its restriction recovers the original map by full
faithfulness of the outer functors of the slice adjunctions: the counit of the adjunction between
pullback and dependent product is an isomorphism, so the restriction of `Glue.proj j f` along `j`
is `f`. A map into the extension over a map `g : Z ⟶ X` is the same as a map over `T` into `Y`
from the pullback of `j` along `g`. If `f` is a trivial fibration, so is its extension, and the
extension preserves fibres of cardinality below an inaccessible cardinal.

Kapulkin and Lumsdaine prove the corresponding properties of exponentiation along a cofibration
in Lemmas 2.2.4 and 2.2.5, after Joyal.

## Main definitions

* `Glue.obj`, `Glue.proj`: the dependent product of `f` along `j`, a simplicial set over `X`.
* `Glue.incl`: the inclusion of `Y` into the extension, over `j`.
* `Glue.lift`: the extension of a map given on the restriction.

## Main results

* `Glue.square`: the restriction of the extension along `j` is `f`.
* `Glue.hom_ext`: two maps into the extension over the same map to `X` are equal if they agree on
  the restriction.
* `Glue.trivial`: the extension of a trivial fibration is a trivial fibration.
* `Glue.small_proj`, `Glue.small`: the extension preserves fibres of cardinality below an
  inaccessible cardinal.

## Implementation notes

The proofs of `Glue.hom_ext` and `Glue.lift_incl` unify implicit arguments at default
transparency, hence the option `backward.isDefEq.respectTransparency false` on both.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Glue
universe v

variable {T X Y Z W : SSet.{v}} (j : T ⟶ X) [Mono j] (f : Y ⟶ T)

/-- The total space of the dependent product of `f : Y ⟶ T` along `j : T ⟶ X`. When `j` is a
monomorphism, its projection to `X` extends `f` from `T` to `X`. -/
def obj : SSet.{v} := ((ssetPi j).obj (Over.mk f)).left

/-- The projection to `X` of the dependent product of `f` along `j`. -/
def proj : obj j f ⟶ X := ((ssetPi j).obj (Over.mk f)).hom

/-- The left adjoint to restriction is fully faithful because the inclusion
is mono. The same holds for the right adjoint. -/
private theorem counit_isIso : IsIso (ssetPiAdjunction j).counit := by
  let t : Adjunction.Triple (Over.map j) (Over.pullback j) (ssetPi j) :=
    ⟨Over.mapPullbackAdj j, ssetPiAdjunction j⟩
  let : (Over.map j).Faithful := ⟨fun {_ _} _ _ h =>
    Over.OverMorphism.ext (congrArg (fun r => r.left) h)⟩
  let : (Over.map j).Full := ⟨fun {A B} g => by
    have e : g.left ≫ B.hom = A.hom := by
      apply (cancel_mono j).mp
      rw [Category.assoc]
      exact Over.w g
    exact ⟨Over.homMk g.left e, Over.OverMorphism.ext rfl⟩⟩
  exact t.isIso_unit_iff_isIso_counit.mp (inferInstanceAs (IsIso (Over.mapPullbackAdj j).unit))

private def evaluation : pullback (proj j f) j ≅ Y := by
  have := counit_isIso j
  exact (Over.forget T).mapIso (asIso ((ssetPiAdjunction j).counit.app (Over.mk f)))

/-- For a monomorphism `j`, the inclusion of `Y` into the extension, lying over `j`: the inverse
of the counit at `f`, followed by the projection from the pullback of `proj j f` along `j`. -/
def incl : Y ⟶ obj j f := (evaluation j f).inv ≫ pullback.fst (proj j f) j

/-- For a monomorphism `j`, the restriction of the extension along `j` is `f`. -/
theorem square : IsPullback (incl j f) f (proj j f) j := by
  refine (IsPullback.of_hasPullback (proj j f) j).of_iso (evaluation j f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [incl]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Over.w ((ssetPiAdjunction j).counit.app (Over.mk f))).symm

variable {k : W ⟶ Z} {r : W ⟶ T} {g : Z ⟶ X} (s : IsPullback k r g j)

include s in
-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- For a monomorphism `j`, two maps into the extension over the same map `g : Z ⟶ X` are equal
if they agree on the pullback `W` of `j` along `g`. -/
theorem hom_ext {a b : Z ⟶ obj j f}
    (ha : a ≫ proj j f = g) (hb : b ≫ proj j f = g) (hk : k ≫ a = k ≫ b) : a = b := by
  let a' : Over.mk g ⟶ (ssetPi j).obj (Over.mk f) := Over.homMk a ha
  let b' : Over.mk g ⟶ (ssetPi j).obj (Over.mk f) := Over.homMk b hb
  have eq : a' = b' := by
    apply ((ssetPiAdjunction j).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
    congr 1
    apply Over.OverMorphism.ext
    apply (cancel_mono (pullback.fst (proj j f) j)).mp
    have e (u : Over.mk g ⟶ (ssetPi j).obj (Over.mk f)) :
        ((Over.pullback j).map u).left ≫ pullback.fst (proj j f) j =
          pullback.fst g j ≫ u.left := pullback.lift_fst _ _ _
    rw [e, e, ← s.isoPullback_inv_fst, Category.assoc, Category.assoc]
    exact congrArg (s.isoPullback.inv ≫ ·) hk
  exact congrArg (fun u => u.left) eq

variable (u : W ⟶ Y) (e : u ≫ f = r)

private def transpose : (Over.pullback j).obj (Over.mk g) ⟶ Over.mk f :=
  Over.homMk (s.isoPullback.inv ≫ u) (by
    change (s.isoPullback.inv ≫ u) ≫ f = pullback.snd g j
    rw [Category.assoc, e]
    exact s.isoPullback_inv_snd)

/-- A map on the restriction determines the unique extension over the base. -/
def lift : Z ⟶ obj j f :=
  ((ssetPiAdjunction j).homEquiv (Over.mk g) (Over.mk f) (transpose j f s u e)).left

omit [Mono j] in
/-- The map `lift j f s u e` lies over `g`. -/
@[reassoc] theorem lift_proj : lift j f s u e ≫ proj j f = g :=
  Over.w ((ssetPiAdjunction j).homEquiv (Over.mk g) (Over.mk f) (transpose j f s u e))

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- For a monomorphism `j`, the map `lift j f s u e` restricts on the pullback `W` of `j` along
`g` to `u`, followed by the inclusion of `Y` into the extension. -/
@[reassoc] theorem lift_incl : k ≫ lift j f s u e = u ≫ incl j f := by
  let h := (ssetPiAdjunction j).homEquiv (Over.mk g) (Over.mk f)
  let a := h (transpose j f s u e)
  have he : ((Over.pullback j).map a).left ≫ (evaluation j f).hom =
      s.isoPullback.inv ≫ u := by
    have eq := h.symm_apply_apply (transpose j f s u e)
    rw [show h.symm a = _ from (ssetPiAdjunction j).homEquiv_symm_apply _ _ a] at eq
    exact congrArg (fun v => v.left) eq
  have hw : ((Over.pullback j).map a).left ≫ pullback.fst (proj j f) j =
      pullback.fst g j ≫ lift j f s u e := pullback.lift_fst _ _ _
  apply (cancel_epi s.isoPullback.inv).mp
  rw [← Category.assoc, s.isoPullback_inv_fst, ← hw, ← Category.assoc, ← he]
  simp [incl]

/-- The extension of a trivial fibration along a monomorphism is a trivial fibration. Right
lifting against monomorphisms is stable under extension. -/
theorem trivial [Fibration f] [WeakEquivalence f] :
    Fibration (proj j f) ∧ WeakEquivalence (proj j f) := by
  rw [← mem_trivialFibrations_iff, SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let c := i ≫ b
  let d := pullback.lift (pullback.fst c j ≫ i) (pullback.snd c j)
    (show (pullback.fst c j ≫ i) ≫ b = _ from by
      rw [Category.assoc]
      exact pullback.condition)
  have hd : d ≫ pullback.fst b j = pullback.fst c j ≫ i := pullback.lift_fst _ _ _
  have : Mono d := mono_of_mono_fac hd
  let x := (square j f).lift (pullback.fst c j ≫ a) (pullback.snd c j)
    (by rw [Category.assoc, sq.w]; exact pullback.condition)
  have hx : x ≫ f = pullback.snd c j := IsPullback.lift_snd _ _ _ _
  have hu : x ≫ incl j f = pullback.fst c j ≫ a := IsPullback.lift_fst _ _ _ _
  have sd : CommSq x d f (pullback.snd b j) := ⟨hx.trans (pullback.lift_snd _ _ _).symm⟩
  have : HasLiftingProperty d f :=
    SSet.modelCategoryQuillen.rlp_monomorphisms_of_fibration_weakEquivalence f d
      (show Mono d from inferInstance)
  let pb := IsPullback.of_hasPullback b j
  refine ⟨⟨{
    l := lift j f pb sd.lift sd.fac_right
    fac_right := lift_proj j f pb sd.lift sd.fac_right
    fac_left := ?_
  }⟩⟩
  refine hom_ext j f (IsPullback.of_hasPullback c j) ?_ sq.w ?_
  · rw [Category.assoc, lift_proj]
  · rw [← Category.assoc, ← hd, Category.assoc, lift_incl, ← Category.assoc, sd.fac_left, hu]

variable {κ : Cardinal.{v}} {A B : SSet.{v}} {p : X ⟶ B} {q : T ⟶ A} {i : A ⟶ B}

/-- Let `j` be a monomorphism and `κ` inaccessible. If `f ≫ q` has fibres of cardinality below
`κ` for some `q : T ⟶ A`, then so does the extension `proj j f`. Over a simplex, restriction
along a mono has degreewise small source. The smallness of the composed map already bounds the
possible sections. -/
theorem small_proj (hκ : κ.IsInaccessible) (hf : Labelled.SmallMap κ (f ≫ q)) :
    Labelled.SmallMap κ (proj j f) := by
  intro n x
  let a := (SSet.yonedaEquiv (X := X) (n := n.unop)).symm x
  let D := (Over.pullback j).obj (Over.mk a)
  have hD (m) : HasCardinalLT (D.left.obj m) κ :=
    (KanBelow.simplex hκ n.unop m).of_injective ((pullback.fst a j).app m)
      ((mono_iff_injective _).mp inferInstance)
  have hs : HasCardinalLT (D ⟶ Over.mk f) κ := by
    have hu := KanBelow.over hκ (T := Over.mk (D.hom ≫ q)) (Q := Over.mk (f ≫ q)) hD hf
    exact hu.of_injective (fun t => (Over.map q).map t)
      (fun _ _ h => Over.OverMorphism.ext (congrArg (fun r => r.left) h))
  have ht := (hasCardinalLT_iff_of_equiv
    ((ssetPiAdjunction j).homEquiv (Over.mk a) (Over.mk f)) κ).mp hs
  let ev := (SSet.yonedaEquiv (X := obj j f) (n := n.unop)).symm
  let c : {z // (proj j f).app n z = x} → (Over.mk a ⟶ (ssetPi j).obj (Over.mk f)) :=
    fun z => Over.homMk (ev z.val) (by
      change ev z.val ≫ proj j f = a
      dsimp only [ev, a]
      rw [SSet.yonedaEquiv_symm_comp, z.property])
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (ht.of_injective c ?_)
  intro z w h
  exact Subtype.ext (ev.injective (congrArg (fun r => r.left) h))

/-- The extension is small over the original base as well. Let `j` be a monomorphism, `κ`
inaccessible, `p` a Kan fibration with fibres of cardinality below `κ`, and `q` the pullback of
`p` along `i` (the square `_h`, which the proof does not use). If `f ≫ q` has fibres of
cardinality below `κ`, then so does `proj j f ≫ p`. -/
theorem small (hκ : κ.IsInaccessible) (_h : IsPullback j q p i) (hp : KanBelow κ p)
    (hf : Labelled.SmallMap κ (f ≫ q)) : Labelled.SmallMap κ (proj j f ≫ p) := by
  intro n b
  let F := {x // p.app n x = b}
  let G (x : F) := {z // (proj j f).app n z = x.val}
  have : Fact κ.IsRegular := ⟨hκ.isRegular⟩
  have hs : HasCardinalLT (Σ x : F, G x) κ :=
    hasCardinalLT_sigma G κ
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hp.2 n b))
      (fun x => (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (small_proj j f hκ hf n x.val))
  let c : {z // (proj j f ≫ p).app n z = b} → Σ x : F, G x :=
    fun z => ⟨⟨(proj j f).app n z.val, z.property⟩, z.val, rfl⟩
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (hs.of_injective c ?_)
  intro z w h
  exact Subtype.ext (congrArg (fun t => t.snd.val) h)

end SimplicialHoTT.Glue
