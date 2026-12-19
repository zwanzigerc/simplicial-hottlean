/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.Hurewicz
import SimplicialHoTT.Simplicial.PathTypes.NormalLift

/-!
# The simplicial cylinder and the normal cleavage of a Kan fibration

HoTTLean states path types and its construction of J for a cylinder functor and Hurewicz
cleavages. On simplicial sets the cylinder is `X ↦ X ⊗ Δ[1]` (`cylinder`). Use the right tensor
with the simplicial interval so that the endpoint and projection maps agree definitionally with the
ones in `SimplicialHoTT.Labelled.NormalLift`. Every Kan fibration then has the cleavage given by
the chosen lifts `Labelled.NormalLift.pathLift` (`cleavage`), which is uniform, that is, stable
under reindexing of the context (`cleavage_uniform`), and normal (`cleavage_normal`).

These are the cleavages that HoTTLean's `PathType.polymorphicIdElim` takes. With them, J's
substitution rule holds as a strict equation because the cleavages are stable under reindexing,
and its computation rule because they are moreover normal.

## Main definitions

* `cylinder`: the cylinder `X ⊗ Δ[1]` on simplicial sets, as a HoTTLean `Cylinder`.
* `cleavage`: the normal Hurewicz cleavage of a Kan fibration for this cylinder.

## Main results

* `cleavage_uniform`: the cleavage is stable under reindexing (HoTTLean's `IsUniform`).
* `cleavage_normal`: lifts of constant paths are constant (HoTTLean's `IsNormal`).

## Implementation notes

"Uniform" is HoTTLean's `Hurewicz.IsUniform`: chosen lifts commute with precomposition by maps of
contexts, and are not required to commute with other maps between lifting problems. This is not a
uniform fibration structure in the sense of Awodey, which gives lifts against the pushout products
of cofibrations with the endpoints of the interval, stable under pullback of the cofibrations; no
such structure is constructed in this package.

## References

* S. Awodey, *Cartesian cubical model categories*, arXiv:2305.00893.
-/

noncomputable section
universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open Model.UnstructuredUniverse SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT

/-- Exchange the two interval coordinates of an iterated cylinder. -/
private def swapIntervals (X : SSet.{v}) :
    (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun x => ((x.1.1, x.2), x.1.2)
  naturality _ _ _ := rfl

/-- Mathlib's cylinder `X ⊗ Δ[1]` on simplicial sets, with the interval on the right, as a HoTTLean
`Cylinder`: the endpoints are `ι₀` and `ι₁`, the projection is `fst`, and the symmetry exchanges the
two interval coordinates. -/
def cylinder : Cylinder SSet.{v} where
  I := tensorRight Δ[1]
  δ0 := { app := fun _ => ι₀, naturality := fun _ _ _ => rfl }
  δ1 := { app := fun _ => ι₁, naturality := fun _ _ _ => rfl }
  π := { app := fun X => fst X Δ[1], naturality := fun _ _ _ => rfl }
  δ0_π := rfl
  δ1_π := rfl
  symm := { app := swapIntervals, naturality := fun _ _ _ => rfl }
  symm_symm := rfl
  whiskerLeft_I_δ0_symm := rfl
  whiskerLeft_I_δ1_symm := rfl
  symm_π_π := rfl

variable {X Y : SSet.{v}} (p : X ⟶ Y) [Fibration p]

/-- The Hurewicz cleavage of a Kan fibration `p` for `cylinder`: restrict the generic normalized
lift of a Kan fibration to each problem (`Labelled.NormalLift.pathLift`). -/
def cleavage : cylinder.Hurewicz p where
  lift x H h := Labelled.NormalLift.pathLift p x H h.symm
  lift_comp_self x H h := Labelled.NormalLift.over p x H h.symm
  δ0_comp_lift x H h := Labelled.NormalLift.start p x H h.symm

/-- The cleavage is stable under reindexing of the context (HoTTLean's `IsUniform`). -/
instance cleavage_uniform : (cleavage p).IsUniform where
  lift_comp i x H h := Labelled.NormalLift.uniform p x H h.symm i

/-- The cleavage is normal: lifts of constant paths are constant. -/
instance cleavage_normal : (cleavage p).IsNormal where
  isNormal x H h a ha := Labelled.NormalLift.normal p x H h.symm a ha

end SimplicialHoTT
