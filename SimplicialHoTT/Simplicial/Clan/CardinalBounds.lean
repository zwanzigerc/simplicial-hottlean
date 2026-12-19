/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Small Kan fibrations at a cardinal cutoff

`KanBelow κ p` says that `p` is a Kan fibration whose fibres over the simplices of its base all
have cardinality less than `κ`. Fibres are measured in the ambient universe, the universe of the
simplicial sets themselves, so the same dependent product and composition theorems apply at every
inaccessible cutoff. The class is stable under pullback; for inaccessible `κ` it contains the
isomorphisms, is closed under composition, and every right adjoint to pullback along one of its
maps preserves the fibre bound, on objects and on maps of the slice.
`SimplicialHoTT.Simplicial.Clan.CardinalPi` combines these bounds with the preservation of Kan
fibrations by the simplicial dependent product.

## Main definitions

* `KanBelow κ p`: `p` is a Kan fibration with fibres of cardinality less than `κ`.

## Main results

* `KanBelow.baseChange`: pullback along any map preserves `KanBelow κ`.
* `KanBelow.comp`, `KanBelow.iso`: for inaccessible `κ`, `KanBelow κ` is closed under composition
  and contains the isomorphisms.
* `KanBelow.bounded_pi`, `KanBelow.bounded_pi_map`: for inaccessible `κ`, a right adjoint to
  pullback along a map in `KanBelow κ` takes objects and maps of the slice whose fibres have
  cardinality less than `κ` to objects and maps with the same bound.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- The map `p` is a Kan fibration whose fibre over each simplex of the base has cardinality less
than `κ`, measured in the universe of the simplicial sets. -/
def KanBelow (κ : Cardinal.{v}) {X Y : SSet.{v}} (p : X ⟶ Y) : Prop :=
  Fibration p ∧ Labelled.SmallMap κ p

namespace KanBelow
variable {κ : Cardinal.{v}} {X Y Z : SSet.{v}}

/-- Reindexing along an arbitrary map preserves the fibre bound, and Kan fibrations are stable
under pullback, so `KanBelow κ` is stable under pullback. -/
theorem baseChange {P : SSet.{v}} {p : X ⟶ Y} {a : Z ⟶ Y} {t : P ⟶ X} {r : P ⟶ Z}
    (h : IsPullback t r p a) (hp : KanBelow κ p) : KanBelow κ r := by
  refine ⟨(fibration_iff _).mpr
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback h ((fibration_iff _).mp hp.1)), ?_⟩
  intro n y
  let c : {z // r.app n z = y} → {x // p.app n x = a.app n y} := fun z =>
    ⟨t.app n z.val, (congrArg (fun f : P ⟶ Y => f.app n z.val) h.w).trans
      (congrArg (a.app n) z.property)⟩
  refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := c) ?_) (hp.2 n _)
  intro x z e
  exact Subtype.ext (Types.ext_of_isPullback (h.app n) (congrArg Subtype.val e)
    (x.property.trans z.property.symm))

/-- For inaccessible `κ`, maps whose fibres have cardinality less than `κ` are closed under
composition: a composite fibre is bounded by the sum of the inner fibres over the outer fibre. -/
theorem smallMap_comp (hκ : κ.IsInaccessible) (q : Z ⟶ X) (p : X ⟶ Y)
    (hq : Labelled.SmallMap κ q) (hp : Labelled.SmallMap κ p) :
    Labelled.SmallMap κ (q ≫ p) := by
  intro n y
  let F := {x // p.app n x = y}
  let G (x : F) := {z // q.app n z = x.val}
  have : Fact κ.IsRegular := ⟨hκ.isRegular⟩
  have hs : HasCardinalLT (Σ x : F, G x) κ :=
    hasCardinalLT_sigma G κ
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hp n y))
      (fun x => (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hq n x.val))
  let c : {z // (q ≫ p).app n z = y} → Σ x : F, G x :=
    fun z => ⟨⟨q.app n z.val, z.property⟩, z.val, rfl⟩
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (hs.of_injective c ?_)
  intro z w e
  exact Subtype.ext (congrArg (fun t => t.snd.val) e)

/-- For inaccessible `κ`, `KanBelow κ` is closed under composition. -/
theorem comp (hκ : κ.IsInaccessible) (q : Z ⟶ X) (p : X ⟶ Y)
    (hq : KanBelow κ q) (hp : KanBelow κ p) : KanBelow κ (q ≫ p) := by
  have := hq.1
  have := hp.1
  exact ⟨by infer_instance, smallMap_comp hκ q p hq.2 hp.2⟩

/-- For inaccessible `κ`, a standard simplex has fewer than `κ` simplices in each degree. -/
theorem simplex (hκ : κ.IsInaccessible) (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT ((SSet.stdSimplex.{v}.obj n).obj m) κ :=
  hasCardinalLT_of_finite _ _ hκ.aleph0_lt.le

/-- For inaccessible `κ`, the simplex category has fewer than `κ` objects. -/
theorem indices (hκ : κ.IsInaccessible) : HasCardinalLT (ULift.{v} SimplexCategoryᵒᵖ) κ := by
  have hn : HasCardinalLT (ULift.{v} ℕ) κ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.aleph0_lt
  refine hn.of_surjective
    (fun n => ⟨Opposite.op (SimplexCategory.mk n.down)⟩) ?_
  rintro ⟨n⟩
  exact ⟨⟨n.unop.len⟩, rfl⟩

/-- A section is determined by its graph in the total space. Regularity bounds
the total space and the strong limit property bounds its power set. -/
private theorem sections (hκ : κ.IsInaccessible) {I : Type v} {F : I → Type v}
    (hI : HasCardinalLT I κ) (hF : ∀ i, HasCardinalLT (F i) κ) :
    HasCardinalLT (∀ i, F i) κ := by
  have : Fact κ.IsRegular := ⟨hκ.isRegular⟩
  have hs := hasCardinalLT_sigma F κ hI hF
  let graph (f : ∀ i, F i) := {z : Σ i, F i | f z.1 = z.2}
  have hg : Function.Injective graph := by
    intro f g h
    funext i
    exact (Set.ext_iff.mp h ⟨i, g i⟩).mpr rfl
  rw [hasCardinalLT_iff_cardinal_mk_lt] at hs ⊢
  refine (Cardinal.mk_le_of_injective hg).trans_lt ?_
  rw [Cardinal.mk_set]
  exact hκ.isStrongPrelimit hs

/-- For inaccessible `κ`, there are fewer than `κ` maps `T ⟶ Q` over `X` when `T` has fewer than
`κ` simplices in each degree and the fibres of `Q.hom` have cardinality less than `κ`. A map over
`X` selects a point in a prescribed fibre for each simplex of `T`. Only the source and the fibres
of the target map need to be small. -/
theorem over (hκ : κ.IsInaccessible) {T Q : Over X}
    (hT : ∀ n, HasCardinalLT (T.left.obj n) κ) (hQ : Labelled.SmallMap κ Q.hom) :
    HasCardinalLT (T ⟶ Q) κ := by
  let F (n : ULift.{v} SimplexCategoryᵒᵖ) (x : T.left.obj n.down) :=
    {z : Q.left.obj n.down // Q.hom.app n.down z = T.hom.app n.down x}
  have hs : HasCardinalLT (∀ n, ∀ x, F n x) κ :=
    sections hκ (indices hκ) fun n =>
      sections hκ (hT n.down) fun x =>
        (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hQ n.down _)
  let c : (T ⟶ Q) → (∀ n, ∀ x, F n x) := fun f n x =>
    ⟨f.left.app n.down x, ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n.down) x⟩
  refine hs.of_injective c ?_
  intro f g e
  apply Over.OverMorphism.ext
  apply SSet.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ fun x => congrArg Subtype.val (congrFun (congrFun e ⟨n⟩) x)

/-- For inaccessible `κ`, pulling a map in `KanBelow κ` back to a simplex gives a domain with fewer
than `κ` simplices in each degree. -/
theorem pullback_simplex (hκ : κ.IsInaccessible) {p : X ⟶ Y} (hp : KanBelow κ p)
    {n : SimplexCategory} (a : SSet.stdSimplex.obj n ⟶ Y) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT ((pullback a p).obj m) κ := by
  have hs := (baseChange (IsPullback.of_hasPullback a p).flip hp).2 m
  rw [hasCardinalLT_iff_of_equiv
    (Equiv.sigmaFiberEquiv (fun x => (pullback.fst a p).app m x)).symm κ]
  have : Fact κ.IsRegular := ⟨hκ.isRegular⟩
  exact hasCardinalLT_sigma _ κ (simplex hκ n m)
    fun y => (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hs y)

variable {U V : Over X}

/-- For inaccessible `κ`, there are fewer than `κ` maps `f : T ⟶ U` over `X` with `f ≫ g = k`
when `T` has fewer than `κ` simplices in each degree and the fibres of `g.left` have cardinality
less than `κ`. Regard lifting maps in the slice over `X` as maps in the slice over `V.left`. -/
theorem lifts (hκ : κ.IsInaccessible) {T : Over X} (g : U ⟶ V) (k : T ⟶ V)
    (hT : ∀ n, HasCardinalLT (T.left.obj n) κ) (hg : Labelled.SmallMap κ g.left) :
    HasCardinalLT {f : T ⟶ U // f ≫ g = k} κ := by
  let c : {f : T ⟶ U // f ≫ g = k} → (Over.mk k.left ⟶ Over.mk g.left) :=
    fun f => Over.homMk f.val.left (congrArg (fun a => a.left) f.property)
  refine (over hκ (T := Over.mk k.left) (Q := Over.mk g.left) hT hg).of_injective c ?_
  intro f h e
  exact Subtype.ext (Over.OverMorphism.ext (congrArg (fun a => a.left) e))

/-- For inaccessible `κ`, a right adjoint `P` to pullback along a map in `KanBelow κ` takes a map
`g` of the slice whose underlying map has fibres of cardinality less than `κ` to a map `P.map g`
whose underlying map has the same bound. Test the adjunction on the pullback of a simplex, with one
prescribed target map. No bound on either ambient slice base is needed. -/
theorem bounded_pi_map (hκ : κ.IsInaccessible) (p : X ⟶ Y)
    (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P)
    (g : U ⟶ V) (hp : KanBelow κ p) (hg : Labelled.SmallMap κ g.left) :
    Labelled.SmallMap κ (P.map g).left := by
  intro n y
  let b := (SSet.yonedaEquiv (X := (P.obj V).left) (n := n.unop)).symm y
  let a := b ≫ (P.obj V).hom
  let j : Over.mk a ⟶ P.obj V := Over.homMk b rfl
  let T := (Over.pullback p).obj (Over.mk a)
  let k : T ⟶ V := (adj.homEquiv (Over.mk a) V).symm j
  have hs := lifts hκ g k (pullback_simplex hκ hp a) hg
  let ev := (SSet.yonedaEquiv (X := (P.obj U).left) (n := n.unop)).symm
  have ev_over (x : {x // (P.map g).left.app n x = y}) :
      ev x.val ≫ (P.map g).left = b := by
    rw [show ev x.val ≫ (P.map g).left = _ from SSet.yonedaEquiv_symm_comp _ _, x.property]
  let φ : {x // (P.map g).left.app n x = y} → (Over.mk a ⟶ P.obj U) :=
    fun x => Over.homMk (ev x.val) (by
      dsimp only [Over.mk_hom, a]
      rw [← Over.w (P.map g), ← Category.assoc, ev_over x])
  have w : ∀ x, φ x ≫ P.map g = j := by
    intro x
    apply Over.OverMorphism.ext
    exact ev_over x
  let c : {x // (P.map g).left.app n x = y} → {f : T ⟶ U // f ≫ g = k} :=
    fun x => ⟨(adj.homEquiv (Over.mk a) U).symm (φ x), by
      rw [← adj.homEquiv_naturality_right_symm, w]⟩
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (hs.of_injective c ?_)
  intro x z e
  have h : φ x = φ z :=
    (adj.homEquiv (Over.mk a) U).symm.injective (congrArg Subtype.val e)
  exact Subtype.ext (ev.injective (congrArg (fun t => t.left) h))

/-- For inaccessible `κ`, a right adjoint `P` to pullback along a map in `KanBelow κ` takes an
object `Q` of the slice whose structure map has fibres of cardinality less than `κ` to an object
`P.obj Q` whose structure map has the same bound. The same size estimate on objects only needs the
slice adjunction. -/
theorem bounded_pi (hκ : κ.IsInaccessible) (p : X ⟶ Y)
    (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P) (Q : Over X)
    (hp : KanBelow κ p) (hQ : Labelled.SmallMap κ Q.hom) : Labelled.SmallMap κ (P.obj Q).hom := by
  intro n y
  let a := (SSet.yonedaEquiv (X := Y) (n := n.unop)).symm y
  let T := (Over.pullback p).obj (Over.mk a)
  have hs := over hκ (T := T) (Q := Q) (pullback_simplex hκ hp a) hQ
  have ht := (hasCardinalLT_iff_of_equiv (adj.homEquiv (Over.mk a) Q) κ).mp hs
  let ev := (SSet.yonedaEquiv (X := (P.obj Q).left) (n := n.unop)).symm
  let c : {x // (P.obj Q).hom.app n x = y} → (Over.mk a ⟶ P.obj Q) :=
    fun x => Over.homMk (ev x.val) (by
      dsimp only [ev, Over.mk_hom]
      rw [SSet.yonedaEquiv_symm_comp, x.property])
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (ht.of_injective c ?_)
  intro x z e
  exact Subtype.ext (ev.injective (congrArg (fun t => t.left) e))

/-- For inaccessible `κ`, every isomorphism satisfies `KanBelow κ`. -/
theorem iso (hκ : κ.IsInaccessible) (p : X ⟶ Y) [IsIso p] : KanBelow κ p := by
  refine ⟨(fibration_iff _).mpr ((fibrations _).of_isIso p), ?_⟩
  intro n y
  have : Subsingleton {x // p.app n x = y} :=
    ⟨fun x z => Subtype.ext (((mono_iff_injective (p.app n)).mp inferInstance)
      (x.property.trans z.property.symm))⟩
  exact (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
    ((hasCardinalLT_of_finite Unit κ hκ.aleph0_lt.le).of_injective (fun _ => ())
      (fun _ _ _ => Subsingleton.elim _ _))

end KanBelow
end SimplicialHoTT
