/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CardinalClassifier

/-!
# Identity types and mixed-level J at cardinal cutoffs

For a classifier `D` at an inaccessible cutoff κ, the endpoint map of the vertical paths of the
classifying map `p` is again a κ-small Kan fibration (`Classifier.small_endpoints`), so `D`
classifies it. The classifying square gives HoTTLean's path type for the ambient universe of `D`
(`Classifier.pathType`), whose identity types restrict to Kan contexts (`Classifier.idIntro`).
HoTTLean's construction of J from a path type and Hurewicz cleavages of the displays that are
uniform (stable under reindexing of the context) and normal, applied to the cleavages
`Classifier.liftTp` of the classifying maps, gives J on all simplicial sets
(`Classifier.ambientElim`). Its restriction to Kan contexts is the identity eliminator
`Classifier.idElim`, whose motives lie in a classifier `F` at any cutoff, smaller or larger than
κ. The classifier with its endpoint square is a `KanLevel` (`Classifier.toKanLevel`), and these are
the path type, identity types and J of that level.

The size bound `Vertical.endpoints_lt` does not use fibrancy. A simplex of the endpoint fibre
gives a map from a simplex times the interval to `E` over the base. The source endpoint is fixed,
so that map already determines the original simplex.

## Main definitions

* `Classifier.toKanLevel`: a classifier at an inaccessible cutoff as a level.
* `Classifier.pathType`: the path type of the ambient universe of `D`.
* `Classifier.liftTp`: a uniform and normal Hurewicz cleavage of the classifying map.
* `Classifier.idIntro`: identity types and reflexivity on Kan contexts.
* `Classifier.ambientElim`, `Classifier.idElim`: J for the identity types of `D` with motives in
  `F`, on all simplicial sets and on Kan contexts.

## Main results

* `Vertical.endpoints_lt`: for κ inaccessible, if `p` has fewer than κ simplices over each simplex
  of its base, so does the endpoint map of its vertical paths.
* `Classifier.small_endpoints`: the endpoint map of the vertical paths of the classifying map is a
  κ-small Kan fibration.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet SimplicialHoTT.Labelled.RelativePath SimplicialHoTT.ClanPresentation
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Vertical

universe v
variable {κ : Cardinal.{v}} {E B : SSet.{v}} (p : E ⟶ B)

/-- The size bound for the two-endpoint map does not require fibrancy. -/
theorem endpoints_lt (hκ : κ.IsInaccessible) (hp : Labelled.SmallMap κ p) :
    Labelled.SmallMap κ (endpoints p) := by
  intro n y
  let b := (SSet.yonedaEquiv (X := pullback p p) (n := n.unop)).symm y
  let a := b ≫ pullback.fst p p
  let T := Over.mk (fst (SSet.stdSimplex.obj n.unop) Δ[1] ≫ a ≫ p)
  have ht : ∀ m, HasCardinalLT (T.left.obj m) κ := by
    intro m
    change HasCardinalLT ((SSet.stdSimplex.{v}.obj n.unop).obj m × (Δ[1] : SSet.{v}).obj m) κ
    exact hasCardinalLT_of_finite _ _ hκ.aleph0_lt.le
  have h := KanBelow.over hκ (T := T) (Q := Over.mk p) ht hp
  let ev := (SSet.yonedaEquiv (X := paths p) (n := n.unop)).symm
  have hs (x : {x // (endpoints p).app n x = y}) :
      ev x.val ≫ source p (𝟙 E) = a := by
    rw [← endpoints_fst, ← Category.assoc,
      show ev x.val ≫ endpoints p = _ from SSet.yonedaEquiv_symm_comp _ _, x.property]
  let c : {x // (endpoints p).app n x = y} → (T ⟶ Over.mk p) :=
    fun x => Over.homMk (ev x.val ▷ Δ[1] ≫ trace p (𝟙 E)) (by
      dsimp only [T, Over.mk_hom]
      rw [Category.assoc _ (trace p (𝟙 E)) p, trace_over, whiskerRight_fst_assoc, Category.id_comp,
        ← Category.assoc (ev x.val), hs x])
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (h.of_injective c ?_)
  intro x z e
  apply Subtype.ext
  apply ev.injective
  apply Labelled.RelativePath.ext ((hs x).trans (hs z).symm)
  exact congrArg (fun g => g.left) e

end SimplicialHoTT.Vertical

open Model Model.UnstructuredUniverse

namespace SimplicialHoTT.Classifier

variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)

theorem small_endpoints (hκ : κ.IsInaccessible) : KanBelow κ (Vertical.endpoints D.p) := by
  have := D.small.1
  exact ⟨Vertical.endpoints_fibration D.p, Vertical.endpoints_lt D.p hκ D.small.2⟩

/-- A classifier at an inaccessible cutoff as a level: it classifies the endpoint map of the
vertical paths of its display (`small_endpoints`). -/
abbrev toKanLevel (hκ : κ.IsInaccessible) : KanLevel.{v} where
  toFibrantDisplay := D.toFibrantDisplay
  endpoints_square := (D.classify _).mp (D.small_endpoints hκ)

/-- HoTTLean's path type for the universe `ambient` of `D`, for κ inaccessible: the vertical paths
of `p` are classified once over the object of endpoint pairs (`small_endpoints`). -/
def pathType (hκ : κ.IsInaccessible) : PathType cylinder D.ambient :=
  (D.toKanLevel hκ).pathType

/-- The cleavage `cleavage` of the Kan fibration `p` for the simplicial cylinder: chosen lifts of
homotopies into the base with a given lift at time 0. Its instances of
`Cylinder.Hurewicz.IsUniform` and `Cylinder.Hurewicz.IsNormal` say that the lifts are stable under
reindexing of the context and that constant homotopies lift to constant ones. -/
def liftTp : cylinder.Hurewicz D.ambient.tp :=
  D.toFibrantDisplay.liftTp

instance instIsUniformSSetLiftTp : D.liftTp.IsUniform :=
  D.toFibrantDisplay.instIsUniformSSetLiftTp

instance instIsNormalSSetLiftTp : D.liftTp.IsNormal :=
  D.toFibrantDisplay.instIsNormalSSetLiftTp

/-- Identity types and reflexivity for the universe `model` of `D`, for κ inaccessible: the
restriction to Kan contexts of those of the path type `pathType`. -/
def idIntro (hκ : κ.IsInaccessible) : PolymorphicIdIntro D.model D.model :=
  (D.toKanLevel hκ).idIntro

/-- J on all simplicial contexts for the identity types of `pathType`, with motives in the ambient
universe of `F`, from the cleavages `liftTp` of `D` and `F`. This ambient J is shared by the strict
model and recursion on paths of codes. -/
def ambientElim (hκ : κ.IsInaccessible) :
    PolymorphicIdElim (D.pathType hκ).polymorphicIdIntro F.ambient :=
  (D.toKanLevel hκ).ambientElim F.toFibrantDisplay

/-- J on Kan contexts for the identity types `idIntro` of `D`, with motives in the universe `model`
of `F`: the restriction of `ambientElim`. The motive can lie at a smaller or larger level. -/
def idElim (hκ : κ.IsInaccessible) : PolymorphicIdElim (D.idIntro hκ) F.model :=
  (D.toKanLevel hκ).idElim F.toFibrantDisplay

end SimplicialHoTT.Classifier
