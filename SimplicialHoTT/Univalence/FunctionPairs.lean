/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.SimplicialFunctions
import SimplicialHoTT.Univalence.FamilyFormers

/-!
# Parameters for the two inverse maps and the two section laws

The presheaves of parameters for the interpretation of HoTTLean's `isEquiv₀₀`: pairs of types
`(A, B)` over a Kan context (`Operations.pairs`), then a function `f : A → B`, a first inverse
`g : B → A` and a second inverse `h : B → A`, as the presheaves of terms of the families of
function types `Operations.forward`, `Operations.inverse₁` and `Operations.inverse₂`. Function
terms decode as maps of context extensions over the context (`Operations.readMap`). The two
section laws concern their composites (`Operations.composite`), and
`Operations.composite_apply` identifies such a composite with the interpretation of `g (f a)` at
the variable `a`.

## Main definitions

* `Operations.pairs`: the presheaf of pairs of types on Kan contexts.
* `Operations.forward`, `Operations.inverse₁`, `Operations.inverse₂`: the families of function
  types `A → B`, `B → A` and `B → A` over the successive presheaves of parameters.
* `Operations.composite`: the composite of two decoded functions, a self-map of a context
  extension over the context.
* `Operations.along`, `Operations.applyTo`: substitution in, and application of, function terms.

## Main results

* `Operations.composite_subst`: composites commute with substitution.
* `Operations.composite_apply`: the composite of `f` and `g` is the interpretation of `g (f a)`.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v
variable (M : Operations.{v}) {Γ Δ : Kan.{v}} (A B : M.Ty Γ)

/-- The presheaf on Kan contexts of pairs of types `(A, B)`, with substitution acting on both
components. -/
def pairs : Kan.{v}ᵒᵖ ⥤ Type v where
  obj Γ := M.Ty Γ.unop × M.Ty Γ.unop
  map σ := ↾fun ab => (σ.unop ≫ ab.1, σ.unop ≫ ab.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.id_comp _) (Category.id_comp _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.assoc ..) (Category.assoc ..)

/-- The family of function types `A → B` over pairs of types `(A, B)`. -/
def forward : Family M.U M.pairs where
  code ab := M.arr ab.1 ab.2
  naturality σ ab := M.arr_subst ab.1 ab.2 σ

/-- The family of function types `B → A`, for the first inverse, over the parameters
`(A, B, f)` with `f : A → B`. -/
def inverse₁ : Family M.U M.forward.Tm where
  code x := M.arr x.1.2 x.1.1
  naturality σ x := M.arr_subst x.1.2 x.1.1 σ

/-- The family of function types `B → A`, for the second inverse, over the parameters
`(A, B, f, g)`: the family `inverse₁` pulled back along the projection of its presheaf of
terms. -/
def inverse₂ := M.inverse₁.pull M.inverse₁.proj

/-- The composite of the maps of context extensions decoded from `f : A → B` and `g : B → A`,
first `f` and then `g`: a self-map of the extension by `A` over the context. -/
def composite (f : M.Tm (M.arr A B)) (g : M.Tm (M.arr B A)) : M.Map A A :=
  ⟨(M.readMap A B f).val ≫ (M.readMap B A g).val, by
    rw [Category.assoc, (M.readMap B A g).property, (M.readMap A B f).property]⟩

theorem composite_subst (σ : Δ ⟶ Γ)
    (f : M.Tm (M.arr A B)) (g : M.Tm (M.arr B A))
    (f' : M.Tm (M.arr (σ ≫ A) (σ ≫ B))) (g' : M.Tm (M.arr (σ ≫ B) (σ ≫ A)))
    (hf : f'.val = σ ≫ f.val) (hg : g'.val = σ ≫ g.val) :
    (M.composite _ _ f' g').val ≫ M.wk A σ = M.wk A σ ≫ (M.composite A B f g).val := by
  dsimp only [composite]
  rw [Category.assoc, M.readMap_subst B A σ g g' hg, ← Category.assoc,
    M.readMap_subst A B σ f f' hf, Category.assoc]

/-- The substitution of a term `f` of `A → B` along `σ`, as a term of the function type from
`σ ≫ A` to `σ ≫ B`. -/
def along (f : M.Tm (M.arr A B)) (σ : Δ ⟶ Γ) : M.Tm (M.arr (σ ≫ A) (σ ≫ B)) :=
  ⟨σ ≫ f.val, by rw [Category.assoc, f.property, arr_subst]⟩

/-- The application of a term `f` of `A → B` to a term `a` of `A`, a term of `B`. -/
def applyTo (f : M.Tm (M.arr A B)) (a : M.Tm A) : M.Tm B :=
  ⟨M.pi.app (M.U.disp A ≫ B) f.val f.property a.val a.property,
    (M.pi.app_tp _ _ f.property _ a.property).trans (M.U.sec_disp_assoc A _ a.property B)⟩

lemma applyTo_eq (f : M.Tm (M.arr A B)) (a : M.Tm A) :
    (M.applyTo A B f a).val.hom =
    (M.U.sec A a.val a.property).hom ≫ (M.readMap A B f).val ≫ M.x B := by
  rw [M.readMap_x]
  rfl

/-- The composite in the section law is the interpretation of g (f a) at the variable a. -/
theorem composite_apply (f : M.Tm (M.arr A B)) (g : M.Tm (M.arr B A)) :
    (M.composite A B f g).val ≫ M.x A =
      (M.applyTo _ _ (M.along B A g (M.U.disp A))
        (M.bodies A (M.U.disp A ≫ B) f)).val.hom := by
  let b := M.bodies A (M.U.disp A ≫ B) f
  let s := (M.U.sec _ b.val b.property).hom
  have hs : s ≫ M.wk B (M.U.disp A) = (M.readMap A B f).val := by
    apply (M.square B).hom_ext
    · rw [Category.assoc, M.wk_x, M.readMap_x]
      exact congrArg (fun t => t.hom) (M.U.sec_var _ b.val b.property)
    · rw [Category.assoc, M.wk_p, ← Category.assoc, (M.readMap A B f).property,
        show s ≫ M.p (M.U.disp A ≫ B) = 𝟙 _ from
          congrArg (fun t => t.hom) (M.U.sec_disp _ b.val b.property), Category.id_comp]
  rw [M.applyTo_eq, ← M.wk_x A (M.U.disp A), ← Category.assoc _ (M.wk A _),
    M.readMap_subst B A (M.U.disp A) g (M.along B A g (M.U.disp A)) rfl]
  change _ = s ≫ _ ≫ _
  rw [Category.assoc (M.wk B _), ← Category.assoc s, hs, ← Category.assoc]
  rfl

end SimplicialHoTT.Operations
