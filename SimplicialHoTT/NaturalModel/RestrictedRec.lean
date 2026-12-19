/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.RestrictId

/-!
# Restricting the recursor to a full subcategory of contexts

For universes closed in a full subcategory `O` of contexts, with identity types and J restricted
to `O` as in `RestrictId`, the inclusion of `O` sends the substitution `motiveInst` into the motive
context and the recursor `idRec` of the restricted eliminator `Closed.elimOn` to those of the
ambient identity types and eliminator.

## Main results

* `Closed.hom_motiveInst`: the inclusion preserves `motiveInst`.
* `Closed.hom_idRec`: the inclusion preserves the application of `idRec`.
-/

noncomputable section
open CategoryTheory

namespace Model.UnstructuredUniverse.Closed
universe v u
variable {C : Type u} [Category.{v} C] {O : ObjectProperty C}
    {U V : UnstructuredUniverse C} (H : U.Closed O) (K : V.Closed O)
    (i : PolymorphicIdIntro U U) (e : PolymorphicIdElim i V)
    {Γ : O.FullSubcategory} {A : Γ ⟶ H.restrict.Ty}
    (a : Γ ⟶ H.restrict.Tm) (ha : a ≫ H.restrict.tp = A)
    (M : (H.introOn i).motiveCtx a ha ⟶ K.restrict.Ty)
    (r : Γ ⟶ K.restrict.Tm) (hr : r ≫ K.restrict.tp = (H.introOn i).reflInst a ha ≫ M)
    (b : Γ ⟶ H.restrict.Tm) (hb : b ≫ H.restrict.tp = A)
    (q : Γ ⟶ H.restrict.Tm) (hq : q ≫ H.restrict.tp = (H.introOn i).Id a b ha hb)

/-- Forgetting the context predicate preserves the substitution `motiveInst` from `Γ` into the
motive context, given by `b` and `q`. -/
theorem hom_motiveInst :
    O.ι.map ((H.introOn i).motiveInst a ha b hb q hq) =
      i.motiveInst (O.ι.map a) (congrArg O.ι.map ha) (O.ι.map b) (congrArg O.ι.map hb)
        (O.ι.map q) (congrArg O.ι.map hq) := by
  unfold PolymorphicIdIntro.motiveInst
  rw [H.hom_substCons]
  rw! [H.hom_substCons]
  rfl

/-- Forgetting the context predicate preserves the application of idRec. -/
theorem hom_idRec :
    O.ι.map ((H.elimOn K i e).idRec a ha _ rfl M r hr b hb q hq) =
      e.idRec (O.ι.map a) (congrArg O.ι.map ha) _ rfl (O.ι.map M)
        (O.ι.map r) (H.hom_typed K i a ha M r hr)
        (O.ι.map b) (congrArg O.ι.map hb) (O.ι.map q) (congrArg O.ι.map hq) := by
  unfold PolymorphicIdElim.idRec
  rw [Functor.map_comp, H.hom_motiveInst]
  rfl

end Model.UnstructuredUniverse.Closed
