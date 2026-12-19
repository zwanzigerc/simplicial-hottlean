/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.Kan

/-!
# Closure of the principal class under dependent products and sums

At the concrete cutoff, small means small in the preceding Lean universe: the principal class
`SmallKan` consists of the Kan fibrations in `SSet.{v + 1}` whose fibres are `v`-small (`Bounded`).
Work in ordinary simplicial sets, with arbitrary bases. The class contains the isomorphisms and is
closed under pullback, composition (dependent sums) and the dependent product `ssetPi` along its
maps, so it is the class of displays of a `PiPreclan` (`smallPreclan`), a π-preclan in the sense of
Hua–Xu (Definition 3.3). The size proof for the dependent product only uses its adjunction and the
degreewise smallness of the two input maps.

## Main definitions

* `ClanPresentation.Bounded`: maps of simplicial sets whose fibres are `v`-small.
* `ClanPresentation.SmallKan`: the Kan fibrations whose fibres are `v`-small.
* `ClanPresentation.smallPreclan`: the small Kan fibrations as a `PiPreclan`.

## Main results

* `ClanPresentation.smallKan_baseChange`: small Kan fibrations are stable under pullback.
* `ClanPresentation.smallKan_comp`: small Kan fibrations are closed under composition.
* `ClanPresentation.bounded_pi`: a right adjoint to pullback along a small Kan fibration takes
  objects of the slice with `v`-small fibres to objects with `v`-small fibres.
* `ClanPresentation.smallKan_pi`: the dependent product along a small Kan fibration preserves small
  Kan fibrations.

## References

* J. Hua, Y. Xu, *Polynomial functors in π-clans for the semantics of type theory*,
  arXiv:2602.05689.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.ClanPresentation
universe v
variable {X Y Z : SSet.{v + 1}}

/-- A map of simplicial sets in `SSet.{v + 1}` is bounded when its fibre over each simplex of the
base is `v`-small, that is, equivalent to a type in `Type v`. -/
def Bounded (p : X ⟶ Y) : Prop :=
  ∀ n (y : Y.obj n), Small.{v} {x : X.obj n // p.app n x = y}

/-- The small Kan fibrations: Kan fibrations in `SSet.{v + 1}` whose fibres are `v`-small. This is
the principal class of displays at the cutoff given by the universe level `v`. -/
def SmallKan : MorphismProperty SSet.{v + 1} :=
  fun _ _ p => Fibration p ∧ Bounded p

/-- The maps `T ⟶ Q` over `X` form a `v`-small type when `T` is degreewise `v`-small and `Q.hom`
is bounded. -/
theorem bounded_over {T Q : Over X} (hT : ∀ n, Small.{v} (T.left.obj n))
    (hQ : Bounded Q.hom) : Small.{v} (T ⟶ Q) := by
  let F (n : SimplexCategoryᵒᵖ) (x : T.left.obj n) :=
    {z : Q.left.obj n // Q.hom.app n z = T.hom.app n x}
  have : ∀ n x, Small.{v} (F n x) := fun n x => hQ n _
  let c : (T ⟶ Q) → (∀ n, ∀ x, F n x) := fun f n x =>
    ⟨f.left.app n x, ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n) x⟩
  refine small_of_injective (f := c) ?_
  intro f g e
  apply Over.OverMorphism.ext
  apply SSet.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ fun x => congrArg Subtype.val (congrFun (congrFun e n) x)

/-- Small Kan fibrations are stable under pullback along any map. -/
theorem smallKan_baseChange {P : SSet.{v + 1}} {p : X ⟶ Y} {a : Z ⟶ Y}
    {t : P ⟶ X} {r : P ⟶ Z} (h : IsPullback t r p a) (hp : SmallKan p) :
    SmallKan r := by
  refine ⟨(fibration_iff _).mpr (kan.baseChange h ((fibration_iff _).mp hp.1)), ?_⟩
  intro n z
  let j : {x // r.app n x = z} → {x // p.app n x = a.app n z} := fun x =>
    ⟨t.app n x.val, (ConcreteCategory.congr_hom (NatTrans.congr_app h.w n) x.val).trans
      (congrArg (fun y => a.app n y) x.property)⟩
  have := hp.2 n (a.app n z)
  exact small_of_injective (f := j) fun x y e => Subtype.ext
    (Types.ext_of_isPullback (h.app n) (congrArg Subtype.val e)
      (x.property.trans y.property.symm))

/-- A right adjoint `P` to pullback along a small Kan fibration `p` takes an object `Q` of the slice
with `Q.hom` bounded to an object with `(P.obj Q).hom` bounded. On each simplex, test the
adjunction with the corresponding object of the base slice. Only its pullback along `p` must be
degreewise small. -/
theorem bounded_pi (p : X ⟶ Y) (P : Over X ⥤ Over Y) (adj : Over.pullback p ⊣ P)
    (hp : SmallKan p) (Q : Over X) (hQ : Bounded Q.hom) :
    Bounded (P.obj Q).hom := by
  intro n y
  let a := (SSet.yonedaEquiv (X := Y) (n := n.unop)).symm y
  let T := (Over.pullback p).obj (Over.mk a)
  have ht : ∀ m, Small.{v} (T.left.obj m) := by
    intro m
    have : Small.{v} ((SSet.stdSimplex.{v + 1}.obj n.unop).obj m) :=
      small_map SSet.stdSimplex.objEquiv
    have hs := (smallKan_baseChange (IsPullback.of_hasPullback a p).flip hp).2 m
    exact small_map (Equiv.sigmaFiberEquiv (fun x => (pullback.fst a p).app m x)).symm
  have hs : Small.{v} (T ⟶ Q) := bounded_over ht hQ
  have : Small.{v} (Over.mk a ⟶ P.obj Q) :=
    small_map (adj.homEquiv (Over.mk a) Q).symm
  let ev := (SSet.yonedaEquiv (X := (P.obj Q).left) (n := n.unop)).symm
  let c : {x // (P.obj Q).hom.app n x = y} → (Over.mk a ⟶ P.obj Q) :=
    fun x => Over.homMk (ev x.val) (by
      dsimp only [ev, Over.mk_hom]
      rw [SSet.yonedaEquiv_symm_comp, x.property])
  refine small_of_injective (f := c) ?_
  intro x z e
  exact Subtype.ext (ev.injective (congrArg (fun t => t.left) e))

/-- The dependent product along a small Kan fibration of a small Kan fibration is a small Kan
fibration. -/
theorem smallKan_pi (p : X ⟶ Y) (Q : Over X) (hp : SmallKan p) (hQ : SmallKan Q.hom) :
    SmallKan ((ssetPi p).obj Q).hom :=
  ⟨ssetPi_fibration p Q hp.1 hQ.1, bounded_pi p _ (ssetPiAdjunction p) hp Q hQ.2⟩

/-- Small Kan fibrations are closed under composition. -/
theorem smallKan_comp (q : Z ⟶ X) (p : X ⟶ Y) (hq : SmallKan q) (hp : SmallKan p) :
    SmallKan (q ≫ p) := by
  have h := hq.1
  have h' := hp.1
  refine ⟨by infer_instance, ?_⟩
  intro n y
  let F := {x // p.app n x = y}
  have : Small.{v} F := hp.2 n y
  have : ∀ x : F, Small.{v} {z // q.app n z = x.val} := fun x => hq.2 n x.val
  let c : {z // (q ≫ p).app n z = y} → Σ x : F, {z // q.app n z = x.val} :=
    fun z => ⟨⟨q.app n z.val, z.property⟩, z.val, rfl⟩
  refine small_of_injective (f := c) ?_
  intro z w e
  exact Subtype.ext (congrArg (fun t => t.snd.val) e)

/-- Every isomorphism is a small Kan fibration. -/
theorem smallKan_iso (p : X ⟶ Y) [IsIso p] : SmallKan p := by
  refine ⟨(fibration_iff _).mpr ((fibrations _).of_isIso p), ?_⟩
  intro n y
  have : Subsingleton {x // p.app n x = y} :=
    ⟨fun x z => Subtype.ext (((mono_iff_injective (p.app n)).mp inferInstance)
      (x.property.trans z.property.symm))⟩
  exact small_of_injective (f := fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)

/-- The small Kan fibrations as a `PiPreclan` on `SSet.{v + 1}`: they contain the isomorphisms and
are closed under composition and pullback, and Π along a small Kan fibration is the simplicial
dependent product `ssetPi`. -/
def smallPreclan : PiPreclan SmallKan.{v} where
  iso f _ := smallKan_iso f
  comp := smallKan_comp
  baseChange := smallKan_baseChange
  products p hp := ofAdjunction _ p (ssetPi p) (ssetPiAdjunction p)
    (fun Q h => smallKan_pi p Q hp h)

end SimplicialHoTT.ClanPresentation
