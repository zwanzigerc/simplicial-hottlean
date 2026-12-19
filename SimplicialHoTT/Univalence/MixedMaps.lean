/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CardinalFormers

/-!
# Mixed-level functions as maps of extensions

Interpret a nondependent product over a code in `D`, with codomain in `F`
and product in `G`. Only the product uses `G`. The maps between extensions
live over the original Kan context.

This is the counterpart of `SimplicialFunctions` for fibrant displays `D`, `F` and `G` that may
differ: for a type `A` of `D` and a type `B` of `F` over a Kan context `Γ`, terms of the function
type `A → B` in `G`, formed with a Π-structure `P`, correspond to maps of context extensions
`Γ.A ⟶ Γ.B` over `Γ`, compatibly with substitution. For classifiers `D`, `F` and `G` at cutoffs
that may differ, these are the constructions for their fibrant displays
(`Classifier.toFibrantDisplay`).

## Main definitions

* `FibrantDisplay.arr`: the code in `G` of the function type `A → B`.
* `FibrantDisplay.Map`: maps of context extensions `Γ.A ⟶ Γ.B` over `Γ`.
* `FibrantDisplay.readMap`: function terms of `A → B` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`.
* `Classifier.arr`, `Classifier.Map`, `Classifier.readMap`: the same for classifiers.

## Main results

* `FibrantDisplay.arr_subst`: the function type commutes with substitution.
* `FibrantDisplay.readMap_subst`: the map decoded from a substituted function term and the map
  decoded from the original term commute with the weakenings of the substitution.
* `Classifier.arr_subst`, `Classifier.readMap_subst`: the same for classifiers.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace FibrantDisplay

variable (D F : FibrantDisplay.{v}) {G : FibrantDisplay.{v}}
  (P : PolymorphicPi D.model F.model G.model) {Γ Δ : Kan.{v}}

/-- Types of the universe of `D` over a Kan context `Γ`: maps from `Γ` to the codes. -/
abbrev Ty (Γ : Kan.{v}) := Γ ⟶ D.model.Ty
/-- Terms over `Γ` of a type `A` of the universe of `D`. -/
abbrev Tm (A : D.Ty Γ) := {t : Γ ⟶ D.model.Tm // t ≫ D.model.tp = A}

variable (A : D.Ty Γ) (B : F.Ty Γ)

/-- The simplicial set underlying the context extension `Γ.A`. -/
abbrev X := (D.model.ext A).obj
/-- The display map `Γ.A ⟶ Γ`, as a map of simplicial sets. -/
abbrev pairMap := (D.model.disp A).hom
/-- The variable of type `A` over `Γ.A`, as a map of simplicial sets to the total space of
`D`. -/
abbrev x := (D.model.var A).hom

/-- The context extension `Γ.A` is the pullback of the display `p` along `A`. -/
lemma square : IsPullback (D.x A) (D.pairMap A) D.p A.hom :=
  D.ambient.disp_pullback A.hom

/-- The weakening `Δ.(σ ≫ A) ⟶ Γ.A` of a substitution `σ : Δ ⟶ Γ`, as a map of simplicial
sets. -/
abbrev wk (σ : Δ ⟶ Γ) := (D.model.substWk σ A).hom

@[reassoc] theorem wk_x (σ : Δ ⟶ Γ) : D.wk A σ ≫ D.x A = D.x (σ ≫ A) :=
  congrArg (fun f => f.hom) (D.model.substWk_var σ A _ rfl)

@[reassoc] theorem wk_p (σ : Δ ⟶ Γ) :
    D.wk A σ ≫ D.pairMap A = D.pairMap (σ ≫ A) ≫ σ.hom :=
  congrArg (fun f => f.hom) (D.model.substWk_disp σ A _ rfl)

/-- Maps of simplicial sets `Γ.A ⟶ Γ.B` over `Γ`, for a type `A` of `D` and a type `B` of `F`. -/
abbrev Map := {f : D.X A ⟶ F.X B // f ≫ F.pairMap B = D.pairMap A}

/-- The code in `G` of the function type `A → B`: the Π-type of `B` weakened to `Γ.A`. -/
def arr : G.Ty Γ := P.Pi (D.model.disp A ≫ B)

/-- The function type commutes with substitution. -/
lemma arr_subst (σ : Δ ⟶ Γ) : D.arr F P (σ ≫ A) (σ ≫ B) = σ ≫ D.arr F P A B := by
  unfold arr
  rw [← P.Pi_comp σ A rfl (D.model.disp A ≫ B), substWk_disp_assoc]

/-- The body of a function: terms over `Γ` of the Π-type in `G` of a family `T` of `F` over `Γ.A`
correspond to terms of `T`, with λ-abstraction as the inverse. -/
def bodies (T : F.Ty (D.model.ext A)) : G.Tm (P.Pi T) ≃ F.Tm T where
  toFun f := ⟨P.unLam T f.val f.property, P.unLam_tp ..⟩
  invFun b := ⟨P.lam T b.val b.property, P.lam_tp ..⟩
  left_inv _ := Subtype.ext (P.lam_unLam ..)
  right_inv _ := Subtype.ext (P.unLam_lam ..)

lemma bodies_subst (σ : Δ ⟶ Γ) (T : F.Ty (D.model.ext A)) (T' : F.Ty (D.model.ext (σ ≫ A)))
    (hT : T' = D.model.substWk σ A ≫ T) (f : G.Tm (P.Pi T)) (f' : G.Tm (P.Pi T'))
    (hf : f'.val = σ ≫ f.val) :
    (D.bodies F P (σ ≫ A) T' f').val = D.model.substWk σ A ≫ (D.bodies F P A T f).val := by
  subst T'
  obtain ⟨f', hf'⟩ := f'
  change f' = σ ≫ f.val at hf
  subst f'
  exact P.unLam_comp σ rfl f.val f.property

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- Terms of `B` weakened to `Γ.A` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`, by the pullback
square of the context extension `Γ.B`. -/
def maps : F.Tm (D.model.disp A ≫ B) ≃ D.Map F A B where
  toFun t :=
    ⟨(F.square B).lift t.val.hom (D.pairMap A) (congrArg (fun f => f.hom) t.property),
      (F.square B).lift_snd ..⟩
  invFun f :=
    ⟨ObjectProperty.homMk (f.val ≫ F.x B), ObjectProperty.hom_ext _ (by
      change (f.val ≫ F.x B) ≫ F.p = D.pairMap A ≫ B.hom
      rw [Category.assoc, (F.square B).w, ← Category.assoc, f.property])⟩
  left_inv _ := Subtype.ext (ObjectProperty.hom_ext _ ((F.square B).lift_fst ..))
  right_inv f := Subtype.ext ((F.square B).hom_ext
    ((F.square B).lift_fst ..) (((F.square B).lift_snd ..).trans f.property.symm))

/-- Function terms of `A → B` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`: take the body of the
function and read it as a map by `maps`. -/
def readMap : G.Tm (D.arr F P A B) ≃ D.Map F A B :=
  (D.bodies F P A (D.model.disp A ≫ B)).trans (D.maps F A B)

theorem readMap_x (t : G.Tm (D.arr F P A B)) :
    (D.readMap F P A B t).val ≫ F.x B = (D.bodies F P A (D.model.disp A ≫ B) t).val.hom :=
  (F.square B).lift_fst ..

/-- The map decoded from a substituted function term and the map decoded from the original term
commute with the weakenings of the substitution. -/
lemma readMap_subst (σ : Δ ⟶ Γ) (t : G.Tm (D.arr F P A B))
    (t' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (D.readMap F P _ _ t').val ≫ F.wk B σ = D.wk A σ ≫ (D.readMap F P _ _ t).val := by
  apply (F.square B).hom_ext
  · rw [Category.assoc, wk_x, readMap_x, Category.assoc, readMap_x]
    exact congrArg (fun f => f.hom) (D.bodies_subst F P A σ (D.model.disp A ≫ B)
      (D.model.disp (σ ≫ A) ≫ σ ≫ B) (by rw [substWk_disp_assoc]) t t' ht)
  · rw [Category.assoc, wk_p, ← Category.assoc, (D.readMap F P _ _ t').property,
      Category.assoc, (D.readMap F P _ _ t).property, wk_p]

end FibrantDisplay

namespace Classifier

variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
  (P : PolymorphicPi D.model F.model G.model) {Γ Δ : Kan.{v}}

/-- Types of the universe of `D` over a Kan context `Γ`: maps from `Γ` to the codes. -/
abbrev Ty (Γ : Kan.{v}) := Γ ⟶ D.model.Ty
/-- Terms over `Γ` of a type `A` of the universe of `D`. -/
abbrev Tm (A : D.Ty Γ) := {t : Γ ⟶ D.model.Tm // t ≫ D.model.tp = A}

variable (A : D.Ty Γ) (B : F.Ty Γ)

/-- The simplicial set underlying the context extension `Γ.A`. -/
abbrev X := (D.model.ext A).obj
/-- The display map `Γ.A ⟶ Γ`, as a map of simplicial sets. -/
abbrev pairMap := (D.model.disp A).hom
/-- The variable of type `A` over `Γ.A`, as a map of simplicial sets to the total space of
`D`. -/
abbrev x := (D.model.var A).hom

lemma square : IsPullback (D.x A) (D.pairMap A) D.p A.hom :=
  D.toFibrantDisplay.square A

/-- The weakening `Δ.(σ ≫ A) ⟶ Γ.A` of a substitution `σ : Δ ⟶ Γ`, as a map of simplicial
sets. -/
abbrev wk (σ : Δ ⟶ Γ) := (D.model.substWk σ A).hom

@[reassoc] theorem wk_x (σ : Δ ⟶ Γ) : D.wk A σ ≫ D.x A = D.x (σ ≫ A) :=
  D.toFibrantDisplay.wk_x A σ

@[reassoc] theorem wk_p (σ : Δ ⟶ Γ) :
    D.wk A σ ≫ D.pairMap A = D.pairMap (σ ≫ A) ≫ σ.hom :=
  D.toFibrantDisplay.wk_p A σ

/-- Maps of simplicial sets `Γ.A ⟶ Γ.B` over `Γ`, for a type `A` of `D` and a type `B` of `F`. -/
abbrev Map := {f : D.X A ⟶ F.X B // f ≫ F.pairMap B = D.pairMap A}

/-- The code in `G` of the function type `A → B`: the Π-type of `B` weakened to `Γ.A`. -/
def arr : G.Ty Γ := D.toFibrantDisplay.arr F.toFibrantDisplay P A B

lemma arr_subst (σ : Δ ⟶ Γ) : D.arr F P (σ ≫ A) (σ ≫ B) = σ ≫ D.arr F P A B :=
  D.toFibrantDisplay.arr_subst F.toFibrantDisplay P A B σ

/-- The body of a function: terms over `Γ` of the Π-type in `G` of a family `T` of `F` over `Γ.A`
correspond to terms of `T`, with λ-abstraction as the inverse. -/
def bodies (T : F.Ty (D.model.ext A)) : G.Tm (P.Pi T) ≃ F.Tm T :=
  D.toFibrantDisplay.bodies F.toFibrantDisplay P A T

lemma bodies_subst (σ : Δ ⟶ Γ) (T : F.Ty (D.model.ext A)) (T' : F.Ty (D.model.ext (σ ≫ A)))
    (hT : T' = D.model.substWk σ A ≫ T) (f : G.Tm (P.Pi T)) (f' : G.Tm (P.Pi T'))
    (hf : f'.val = σ ≫ f.val) :
    (D.bodies F P (σ ≫ A) T' f').val = D.model.substWk σ A ≫ (D.bodies F P A T f).val :=
  D.toFibrantDisplay.bodies_subst F.toFibrantDisplay P A σ T T' hT f f' hf

/-- Terms of `B` weakened to `Γ.A` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`, by the pullback
square of the context extension `Γ.B`. -/
def maps : F.Tm (D.model.disp A ≫ B) ≃ D.Map F A B :=
  D.toFibrantDisplay.maps F.toFibrantDisplay A B

/-- Function terms of `A → B` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`: take the body of the
function and read it as a map by `maps`. -/
def readMap : G.Tm (D.arr F P A B) ≃ D.Map F A B :=
  D.toFibrantDisplay.readMap F.toFibrantDisplay P A B

theorem readMap_x (t : G.Tm (D.arr F P A B)) :
    (D.readMap F P A B t).val ≫ F.x B = (D.bodies F P A (D.model.disp A ≫ B) t).val.hom :=
  D.toFibrantDisplay.readMap_x F.toFibrantDisplay P A B t

lemma readMap_subst (σ : Δ ⟶ Γ) (t : G.Tm (D.arr F P A B))
    (t' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (D.readMap F P _ _ t').val ≫ F.wk B σ = D.wk A σ ≫ (D.readMap F P _ _ t).val :=
  D.toFibrantDisplay.readMap_subst F.toFibrantDisplay P A B σ t t' ht

end Classifier

end SimplicialHoTT
