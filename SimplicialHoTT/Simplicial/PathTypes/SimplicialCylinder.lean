import SimplicialHoTT.NaturalModel.Hurewicz
import SimplicialHoTT.Simplicial.PathTypes.NormalLift

/-!
# The simplicial cylinder and the normal cleavage of a Kan fibration

Use the right tensor with the simplicial interval so that the endpoint and
projection maps agree definitionally with the ones in `SimplicialHoTT.Labelled.NormalLift`.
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

/-- Mathlib's cylinder on simplicial sets, with the interval on the right. -/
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

/-- Restrict the generic normalized lift of a Kan fibration to each problem. -/
def cleavage : cylinder.Hurewicz p where
  lift x H h := Labelled.NormalLift.pathLift p x H h.symm
  lift_comp_self x H h := Labelled.NormalLift.over p x H h.symm
  δ0_comp_lift x H h := Labelled.NormalLift.start p x H h.symm

instance cleavage_uniform : (cleavage p).IsUniform where
  lift_comp i x H h := Labelled.NormalLift.uniform p x H h.symm i

instance cleavage_normal : (cleavage p).IsNormal where
  isNormal x H h a ha := Labelled.NormalLift.normal p x H h.symm a ha

end SimplicialHoTT
