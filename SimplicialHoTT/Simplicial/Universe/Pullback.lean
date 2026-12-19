/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.Basic

/-!
# Strict reindexing computes ordinary pullbacks

For a labelled family `F` over `B` and a map `f : A ⟶ B`, the reindexed family `F.reindex f` is
defined simplexwise, so reindexing is functorial on the nose. This module shows that it also
computes ordinary pullbacks: the comparison map from its total space to that of `F`, together
with the two projections and `f`, forms a pullback square of simplicial sets. Hence reindexing
preserves Kan fibrations. Moreover, if the supports of a family have cardinality below `κ`, so do
the fibres of its projection, in every degree.

## Main results

* `Family.isPullback`: the comparison map exhibits the projection of `F.reindex f` as the
  pullback of the projection of `F` along `f`.
* `Family.fibration_reindex`: reindexing preserves Kan fibrations.
* `Family.smallMap`: if the supports of a family have cardinality below `κ`, so do the fibres of
  its projection, in every degree.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

namespace Family
variable {A B : SSet.{u}} {L : Type u} (F : Family B L)

/-- The comparison with the original total space exhibits a pullback. -/
theorem isPullback (f : A ⟶ B) :
    IsPullback (F.comparison f) (F.reindex f).proj F.proj f := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff ..).mpr ⟨rfl, ?_, ?_⟩
  · rintro x y ⟨h, e⟩
    apply Subtype.ext
    apply Prod.ext
    · exact e
    · exact congrArg (fun z : F.total.obj n => z.1.2) h
  · rintro ⟨⟨b, l⟩, hl⟩ a e
    change b = f.app n a at e
    subst b
    exact ⟨⟨(a, l), hl⟩, rfl, rfl⟩

/-- If the projection of `F` is a Kan fibration, so is the projection of its reindexing along
any map. -/
theorem fibration_reindex (f : A ⟶ B) (h : Fibration F.proj) :
    Fibration (F.reindex f).proj := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (F.isPullback f) h

/-- If every support of `F` has cardinality below `κ`, then every fibre of its projection has
cardinality below `κ`: the fibre over a simplex injects into the support over it. -/
theorem smallMap {κ : Cardinal.{u}} (h : F.Small κ) : SmallMap κ F.proj := by
  intro n b
  let j : {x : F.total.obj n // F.proj.app n x = b} → F.supp n b :=
    fun x => ⟨x.1.1.2, Eq.mp (congrArg (fun a => x.1.1.2 ∈ F.supp n a) x.2) x.1.2⟩
  refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := j) ?_) (h n b)
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact x.2.trans y.2.symm
  · exact congrArg Subtype.val e

end Family
end SimplicialHoTT.Labelled
