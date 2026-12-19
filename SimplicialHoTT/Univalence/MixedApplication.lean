/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.MixedEquivalence

/-!
# Application in the two mixed-level section laws

The mixed-level counterpart of `Operations.sectionValue_apply`: for function terms `f : A → B`
and `g : B → A` between a type `A` of one fibrant display and a type `B` of another, the composite
of the decoded maps, evaluated at the variable `a`, is `g (f a)` computed with the Π-eliminations
of the two function types. For classifiers, these are the constructions for their displays.

## Main definitions

* `FibrantDisplay.applyAt`: application of a substituted function term to a term.
* `Classifier.applyAt`: the same for classifiers.

## Main results

* `FibrantDisplay.applyAt_eq`: application evaluates the decoded map at a generalized element.
* `FibrantDisplay.sectionValue_apply`: the composite of the decoded maps at the variable `a` is
  `g (f a)`.
* `Classifier.applyAt_eq`, `Classifier.sectionValue_apply`: the same for classifiers.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace FibrantDisplay
variable (D F : FibrantDisplay.{v}) {G : FibrantDisplay.{v}}
    (P : PolymorphicPi D.model F.model G.model)
    {Γ Δ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ) (f : G.Tm (D.arr F P A B))
    (σ : Δ ⟶ Γ)

/-- Application of the function term `f : A → B`, substituted along `σ : Δ ⟶ Γ`, to a term `a` of
`σ ≫ A`, by the Π-elimination of `P`. -/
def applyAt (a : D.Tm (σ ≫ A)) : F.Tm (σ ≫ B) :=
  let t : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B)) :=
    ⟨σ ≫ f.val, by rw [Category.assoc, f.property, arr_subst]⟩
  ⟨P.app _ t.val t.property a.val a.property,
    (P.app_tp _ _ t.property _ a.property).trans (D.model.sec_disp_assoc _ _ a.property _)⟩

/-- Application to a generalized element evaluates the decoded map there. -/
theorem applyAt_eq (a : D.Tm (σ ≫ A)) (z : Δ.obj ⟶ D.X A)
    (hx : z ≫ D.x A = a.val.hom) (hp : z ≫ D.pairMap A = σ.hom) :
    (D.applyAt F P A B f σ a).val.hom = z ≫ (D.readMap F P A B f).val ≫ F.x B := by
  let t : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B)) :=
    ⟨σ ≫ f.val, by rw [Category.assoc, f.property, arr_subst]⟩
  let s := (D.model.sec _ a.val a.property).hom
  have hs : s ≫ D.wk A σ = z := by
    apply (D.square A).hom_ext
    · rw [Category.assoc, D.wk_x, hx]
      exact congrArg (fun u => u.hom) (D.model.sec_var _ a.val a.property)
    · rw [Category.assoc, D.wk_p, ← Category.assoc, hp,
        show s ≫ D.pairMap (σ ≫ A) = 𝟙 _ from
          congrArg (fun u => u.hom) (D.model.sec_disp _ a.val a.property), Category.id_comp]
  have w : (D.applyAt F P A B f σ a).val.hom =
      s ≫ (D.readMap F P _ _ t).val ≫ F.x (σ ≫ B) := by
    rw [D.readMap_x]
    rfl
  rw [w, ← F.wk_x B σ, ← Category.assoc _ (F.wk B _), D.readMap_subst F P A B σ f t rfl,
    Category.assoc (D.wk A _), ← Category.assoc s, hs]

/-- The semantic composite is precisely the body `g (f a)` at the variable `a`. -/
theorem sectionValue_apply (Q : PolymorphicPi F.model D.model G.model)
    (g : G.Tm (F.arr D Q B A)) :
    D.sectionValue A (D.composite F P Q A B f g) =
      (F.applyAt D Q B A g (D.model.disp A)
        (D.applyAt F P A B f (D.model.disp A) ⟨D.model.var A, D.model.var_tp A⟩)).val := by
  apply ObjectProperty.hom_ext
  have ha := D.applyAt_eq F P A B f (D.model.disp A)
    ⟨D.model.var A, D.model.var_tp A⟩ (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  rw [Category.id_comp] at ha
  rw [F.applyAt_eq D Q B A g _ _ (D.readMap F P A B f).val ha.symm
    (D.readMap F P A B f).property, ← Category.assoc]
  rfl

end FibrantDisplay

namespace Classifier
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
    (P : PolymorphicPi D.model F.model G.model)
    {Γ Δ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ) (f : G.Tm (D.arr F P A B))
    (σ : Δ ⟶ Γ)

/-- Application of the function term `f : A → B`, substituted along `σ : Δ ⟶ Γ`, to a term `a` of
`σ ≫ A`, by the Π-elimination of `P`. -/
def applyAt (a : D.Tm (σ ≫ A)) : F.Tm (σ ≫ B) :=
  D.toFibrantDisplay.applyAt F.toFibrantDisplay P A B f σ a

/-- Application to a generalized element evaluates the decoded map there. -/
theorem applyAt_eq (a : D.Tm (σ ≫ A)) (z : Δ.obj ⟶ D.X A)
    (hx : z ≫ D.x A = a.val.hom) (hp : z ≫ D.pairMap A = σ.hom) :
    (D.applyAt F P A B f σ a).val.hom = z ≫ (D.readMap F P A B f).val ≫ F.x B :=
  D.toFibrantDisplay.applyAt_eq F.toFibrantDisplay P A B f σ a z hx hp

/-- The semantic composite is precisely the body `g (f a)` at the variable `a`. -/
theorem sectionValue_apply (Q : PolymorphicPi F.model D.model G.model)
    (g : G.Tm (F.arr D Q B A)) :
    D.sectionValue A (D.composite F P Q A B f g) =
      (F.applyAt D Q B A g (D.model.disp A)
        (D.applyAt F P A B f (D.model.disp A) ⟨D.model.var A, D.model.var_tp A⟩)).val :=
  D.toFibrantDisplay.sectionValue_apply F.toFibrantDisplay P A B f Q g

end Classifier

end SimplicialHoTT
