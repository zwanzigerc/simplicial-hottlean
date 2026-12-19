/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SimplicialFormers
import SimplicialHoTT.NaturalModel.RestrictId
import SimplicialHoTT.Simplicial.PathTypes.Vertical
import SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath

/-!
# Identity types in simplicial universes of small Kan fibrations

Let `D` be a `Presentation`, a universe on Kan complexes whose classified maps are the small Kan
fibrations. The endpoint map of the vertical paths of its universal family is again a small Kan
fibration, so the generic family of paths is classified once (`path_square`). Its code gives
HoTTLean path types for `D` in simplicial sets (`pathType`, by `classifiedPath`), and with the
chosen normal lift (`liftTp`, the `cleavage` of the universal family) it gives HoTTLean's
eliminator in simplicial sets, with motives in a second presentation `F`. We then restrict the
result to the same Kan contexts and context extensions as Π and Σ (`idIntro`, `idElim`).

This is the source of the strict equations of J. HoTTLean's `PathType.polymorphicIdElim` builds J
from path types and Hurewicz cleavages that are stable under reindexing and normal, following
Awodey–Hua (Proposition 2.7). It gives J's substitution rule as a strict equation from the
stability of the cleavages under reindexing, and its computation rule from their normality together
with that stability.

## Main definitions

* `Presentation.ambient`: the universe of a presentation, on arbitrary simplicial contexts.
* `Presentation.pathType`: its path types, from the classifying square of vertical paths.
* `Presentation.liftTp`: the normal cleavage of its universal family.
* `Presentation.idIntro`, `Presentation.idElim`: identity types and J on Kan contexts.

## Main results

* `Presentation.path_square`: the endpoint map of vertical paths is a pullback of the universal
  family.

## References

* S. Awodey, J. Hua, *Path types in algebraic type theory*, arXiv:2601.06567.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT.ClanPresentation Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v
namespace Presentation
variable (D F : Presentation.{v})

/-- Use the same display with arbitrary simplicial contexts: the universe of `D` in simplicial
sets, with the ambient pullbacks as context extensions. -/
def ambient : UnstructuredUniverse SSet.{v + 1} where
  Ty := D.universeOf.Ty.obj
  Tm := D.universeOf.Tm.obj
  tp := D.universeOf.tp.hom
  ext A := pullback D.universeOf.tp.hom A
  var A := pullback.fst _ A
  disp A := pullback.snd _ A
  disp_pullback A := IsPullback.of_hasPullback _ A

/-- The terms and codes of `D.ambient` are Kan complexes, and so are its context extensions of Kan
complexes. -/
theorem closed : D.ambient.Closed fibrantContexts where
  terms := D.universeOf.Tm.property
  types := D.universeOf.Ty.property
  extension h A := kan.domain h
    (kan.baseChange (D.ambient.disp_pullback A) D.universeOf.morphismProperty)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The endpoint map of the vertical paths of the universal family is a pullback of the universal
family. The endpoint map represents paths over a fixed code with both ends prescribed.
Its base and total space are Kan, so the principal classification on Kan contexts
suffices. Transport that single pullback square back to simplicial sets. -/
theorem path_square :
    ∃ (χ : pullback D.ambient.tp D.ambient.tp ⟶ D.ambient.Ty)
      (t : Vertical.paths D.ambient.tp ⟶ D.ambient.Tm),
      IsPullback t (Vertical.endpoints D.ambient.tp) D.ambient.tp χ := by
  have hp := Vertical.small_endpoints D.ambient.tp D.small_tp
  let B : Kan.{v + 1} := ⟨_, D.closed.extension D.closed.terms D.ambient.tp⟩
  let E : Kan.{v + 1} := ⟨_, kan.domain B.property ((fibration_iff _).mp hp.1)⟩
  let q : E ⟶ B := ObjectProperty.homMk (Vertical.endpoints D.ambient.tp)
  obtain ⟨χ, t, sq⟩ := (D.principal q).mpr hp
  refine ⟨χ.hom, t.hom, ?_⟩
  let h := D.universeOf.disp_pullback χ
  let e := h.isoIsPullback _ _ sq
  refine (KanPolynomial.ambient D.universeOf χ).of_iso
    (fibrantContexts.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp [ambient]) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (h.isoIsPullback_hom_fst _ _ sq).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (h.isoIsPullback_hom_snd _ _ sq).symm

/-- The path types of `D` in simplicial sets, from a chosen classifying square for vertical paths
(`path_square`, `classifiedPath`). -/
def pathType : PathType cylinder D.ambient :=
  classifiedPath D.ambient D.path_square.choose D.path_square.choose_spec.choose
    D.path_square.choose_spec.choose_spec

/-- The normal cleavage of the universal family of `D`, a Kan fibration, for the simplicial
cylinder (`cleavage`). -/
def liftTp : cylinder.Hurewicz D.ambient.tp := by
  letI : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage D.ambient.tp

/-- The cleavage `liftTp` is stable under reindexing of the context (HoTTLean's `IsUniform`). -/
instance instIsUniformSSetLiftTp : D.liftTp.IsUniform := by
  have : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage_uniform _

/-- The cleavage `liftTp` is normal: lifts of constant paths are constant. -/
instance instIsNormalSSetLiftTp : D.liftTp.IsNormal := by
  have : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage_normal _

/-- Identity types and reflexivity for `D` on Kan contexts: the restriction of those of the path
type `pathType`. -/
def idIntro : PolymorphicIdIntro D.closed.restrict D.closed.restrict :=
  D.closed.introOn D.pathType.polymorphicIdIntro

/-- J for the identity types of `D`, with motives in `F`, on Kan contexts: the restriction of
HoTTLean's `PathType.polymorphicIdElim` for `pathType` and the normal cleavages `liftTp` of `D`
and `F`. Its substitution and computation rules hold as strict equations, because the cleavages
are stable under reindexing and normal. -/
def idElim : PolymorphicIdElim D.idIntro F.closed.restrict :=
  D.closed.elimOn F.closed D.pathType.polymorphicIdIntro
    (D.pathType.polymorphicIdElim D.liftTp F.ambient F.liftTp)

end Presentation

end SimplicialHoTT
