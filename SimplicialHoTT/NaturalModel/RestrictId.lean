/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.UnstructuredUniverse
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Restricting identity types to a full subcategory

A universe `U` in a category `C` is closed in a full subcategory `O` when its objects `Tm` and
`Ty` lie in `O`, and so does the chosen context extension `Γ.A` of every object `Γ` of `O`. Then
`U` restricts to a universe on `O` with the same extensions (`Closed.restrict`), and identity
types with a J eliminator for `U` restrict with it (`Closed.introOn`, `Closed.elimOn`), keeping
the strict substitution and computation equations. The motives of J may take values in a second
closed universe.

We only need closure under the chosen context extensions. The cylinder
used to construct J in the ambient category need not preserve contexts.

## Main definitions

* `Closed`: closure of a universe in a full subcategory.
* `Closed.restrict`: the restricted universe.
* `Closed.introOn`, `Closed.elimOn`: the restricted identity types and J eliminator.

## Main results

* `Closed.hom_substCons`, `Closed.hom_substWk`, `Closed.hom_reflInst`, `Closed.hom_motiveSubst`:
  the inclusion of `O` sends the substitutions built from the restricted universe and its identity
  types to those built from `U`.
-/
noncomputable section
open CategoryTheory
namespace Model.UnstructuredUniverse
universe v u
variable {C : Type u} [Category.{v} C] {O : ObjectProperty C}
    {U V : UnstructuredUniverse C}

/-- Membership of the universe objects and closure under display pullbacks. -/
structure Closed (U : UnstructuredUniverse C) (O : ObjectProperty C) : Prop where
  /-- The object of terms is in `O`. -/
  terms : O U.Tm
  /-- The object of types is in `O`. -/
  types : O U.Ty
  /-- The chosen extension of an object of `O` by a type is in `O`. -/
  extension {Γ : C} (h : O Γ) (A : Γ ⟶ U.Ty) : O (U.ext A)

namespace Closed
variable (H : U.Closed O) (K : V.Closed O)

private lemma map_mk {X Y : O.FullSubcategory} (f : X.obj ⟶ Y.obj) :
    O.ι.map (ObjectProperty.homMk (X := X) (Y := Y) f) = f := rfl

/-- The universe on the full subcategory `O` with the objects, projection, chosen extensions,
variables and display maps of `U`; the display squares are pullbacks in `O` because the
inclusion of `O` reflects them. -/
def restrict : UnstructuredUniverse O.FullSubcategory where
  Tm := ⟨U.Tm, H.terms⟩
  Ty := ⟨U.Ty, H.types⟩
  tp := ObjectProperty.homMk U.tp
  ext {Γ} A := ⟨U.ext (O.ι.map A), H.extension Γ.property (O.ι.map A)⟩
  var A := ObjectProperty.homMk (U.var (O.ι.map A))
  disp A := ObjectProperty.homMk (U.disp (O.ι.map A))
  disp_pullback A := IsPullback.of_map_of_faithful O.ι (U.disp_pullback (O.ι.map A))

variable {Γ Δ : O.FullSubcategory}

lemma hom_substCons (σ : Δ ⟶ Γ) (A : Γ ⟶ H.restrict.Ty) (a : Δ ⟶ H.restrict.Tm)
    (ha : a ≫ H.restrict.tp = σ ≫ A) :
    O.ι.map (H.restrict.substCons σ A a ha) =
      U.substCons (O.ι.map σ) (O.ι.map A) (O.ι.map a) (congrArg O.ι.map ha) := by
  apply (U.disp_pullback (O.ι.map A)).hom_ext
  · exact (congrArg O.ι.map (H.restrict.substCons_var σ A a ha)).trans
      (U.substCons_var ..).symm
  · exact (congrArg O.ι.map (H.restrict.substCons_disp σ A a ha)).trans
      (U.substCons_disp ..).symm

lemma hom_substWk (σ : Δ ⟶ Γ) (A : Γ ⟶ H.restrict.Ty) (A' : Δ ⟶ H.restrict.Ty)
    (h : σ ≫ A = A') :
    O.ι.map (H.restrict.substWk σ A A' h) =
      U.substWk (O.ι.map σ) (O.ι.map A) (O.ι.map A') (congrArg O.ι.map h) :=
  H.hom_substCons ..

/-- The identity types and reflexivity terms of `i` on the restricted universe: on objects of `O`
they are those of `U`, and their equations are inherited. -/
def introOn (i : PolymorphicIdIntro U U) :
    PolymorphicIdIntro H.restrict H.restrict where
  Id {_ A} a b ha hb := ObjectProperty.homMk (i.Id (A := O.ι.map A) (O.ι.map a) (O.ι.map b)
    (congrArg O.ι.map ha) (congrArg O.ι.map hb))
  refl {_ A} a ha := ObjectProperty.homMk
      (i.refl (A := O.ι.map A) (O.ι.map a) (congrArg O.ι.map ha))
  Id_comp σ _ a b ha hb := O.ι.map_injective (i.Id_comp (O.ι.map σ) (O.ι.map a) (O.ι.map b)
    (congrArg O.ι.map ha) (congrArg O.ι.map hb))
  refl_comp σ _ a ha := O.ι.map_injective
      (i.refl_comp (O.ι.map σ) (O.ι.map a) (congrArg O.ι.map ha))
  refl_tp a ha := O.ι.map_injective (i.refl_tp (O.ι.map a) (congrArg O.ι.map ha))

variable (i : PolymorphicIdIntro U U) {A : Γ ⟶ H.restrict.Ty}
  (a : Γ ⟶ H.restrict.Tm) (ha : a ≫ H.restrict.tp = A)

lemma hom_reflInst :
    O.ι.map ((H.introOn i).reflInst a ha) =
      i.reflInst (O.ι.map a) (congrArg O.ι.map ha) := by
  unfold PolymorphicIdIntro.reflInst PolymorphicIdIntro.motiveInst
  rw [H.hom_substCons]
  rw! [H.hom_substCons]
  rfl

lemma hom_motiveSubst (σ : Δ ⟶ Γ) :
    O.ι.map ((H.introOn i).motiveSubst σ a ha rfl) =
      i.motiveSubst (O.ι.map σ) (O.ι.map a) (congrArg O.ι.map ha) rfl := by
  unfold PolymorphicIdIntro.motiveSubst
  rw [H.hom_substWk]
  rw! [H.hom_substWk]
  rfl

lemma hom_typed (T : (H.introOn i).motiveCtx a ha ⟶ K.restrict.Ty) (c : Γ ⟶ K.restrict.Tm)
    (hc : c ≫ K.restrict.tp = (H.introOn i).reflInst a ha ≫ T) :
    (O.ι.map c) ≫ V.tp = i.reflInst (O.ι.map a) (congrArg O.ι.map ha) ≫ (O.ι.map T) := by
  rw [← H.hom_reflInst i a ha]
  exact congrArg O.ι.map hc

/-- The J eliminator `e` on the restricted universes, for the identity types `introOn i`.
Strict stability and the computation equation are inherited by restriction.
The motive may take values in a second closed universe. -/
def elimOn (e : PolymorphicIdElim i V) : PolymorphicIdElim (H.introOn i) K.restrict where
  jElim a ha T c hc := ObjectProperty.homMk
    (e.jElim (O.ι.map a) (congrArg O.ι.map ha) (O.ι.map T) (O.ι.map c)
        (H.hom_typed K i a ha T c hc))
  jElim_tp a ha T c hc := O.ι.map_injective
    (e.jElim_tp (O.ι.map a) (congrArg O.ι.map ha) (O.ι.map T) (O.ι.map c)
        (H.hom_typed K i a ha T c hc))
  reflSubst_jElim a ha T c hc := by
    apply O.ι.map_injective
    change O.ι.map ((H.introOn i).reflInst a ha) ≫
      e.jElim (O.ι.map a) _ (O.ι.map T) (O.ι.map c) (H.hom_typed K i a ha T c hc) = (O.ι.map c)
    rw [H.hom_reflInst]
    exact e.reflSubst_jElim ..
  jElim_comp σ _ a ha T c hc := by
    apply O.ι.map_injective
    erw [map_mk]
    simp only [Functor.map_comp]
    rw! [H.hom_motiveSubst i a ha σ]
    exact e.jElim_comp (O.ι.map σ) (O.ι.map a) (congrArg O.ι.map ha) (O.ι.map T) (O.ι.map c)
      (H.hom_typed K i a ha T c hc)

end Closed
end Model.UnstructuredUniverse
