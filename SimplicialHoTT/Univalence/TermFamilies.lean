/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.PathTypes.PathTerms

/-!
# Families of HoTTLean types and their presheaves of terms

A `Family` of types of a universe assigns a type to each parameter, naturally in the context.
Parameters may be any presheaf on contexts. A term over a parameter is
a morphism into the term object with the prescribed code. All
substitutions are induced by precomposition. The parameters together with a term of their type
form a new presheaf of parameters, `Family.Tm`, so families can be iterated: `FamilyFormers` forms
the Σ-types of such iterated families, and `EquivalenceCode` builds the interpreted equivalence
types as nested Σ-types in this way.

## Main definitions

* `Family`: a family of types of a universe indexed by a presheaf of parameters.
* `Family.Tm`: the presheaf of parameters together with a term of their type.
* `Family.pull`: a family reindexed along a map of presheaves of parameters.
* `Family.generic`: the generic term, over the context extension by the type of a parameter.
-/

noncomputable section
open CategoryTheory Opposite Model Model.UnstructuredUniverse

namespace SimplicialHoTT
universe u v
variable {C : Type u} [Category.{v} C]

/-- A family of types of the universe `U` indexed by a presheaf `P` of parameters: a type over `Γ`
for each parameter over `Γ`, compatible with substitution. -/
structure Family (U : UnstructuredUniverse C) (P : Cᵒᵖ ⥤ Type v) where
  /-- The code of the type assigned to a parameter. -/
  code {Γ : C} (p : P.obj (op Γ)) : Γ ⟶ U.Ty
  /-- The type of a substituted parameter is the substituted type. -/
  naturality {Γ Δ : C} (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) :
    code (P.map σ.op p) = σ ≫ code p

namespace Family
variable {U : UnstructuredUniverse C} {P Q : Cᵒᵖ ⥤ Type v}
  (A : Family U P) {Γ Δ : C}

/-- Terms over `Γ` of the type assigned to a parameter `p`. -/
abbrev Term (p : P.obj (op Γ)) := {t : Γ ⟶ U.Tm // t ≫ U.tp = A.code p}

/-- Substitution of a term along `σ : Δ ⟶ Γ`, as a term of the type of the substituted
parameter. -/
def reindex (σ : Δ ⟶ Γ) {p : P.obj (op Γ)} (t : A.Term p) : A.Term (P.map σ.op p) :=
  ⟨σ ≫ t.val, by rw [Category.assoc, t.property, A.naturality]⟩

@[simp] theorem reindex_val (σ : Δ ⟶ Γ) {p : P.obj (op Γ)} (t : A.Term p) :
    (A.reindex σ t).val = σ ≫ t.val := rfl

theorem total_ext {x y : Σ p : P.obj (op Γ), A.Term p}
    (ep : x.1 = y.1) (et : x.2.val = y.2.val) : x = y := by
  obtain ⟨p, t⟩ := x
  obtain ⟨q, u⟩ := y
  change p = q at ep
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext et)

/-- The presheaf of terms of the family: over `Γ`, a parameter together with a term of its
type. -/
def Tm : Cᵒᵖ ⥤ Type v where
  obj Γ := Σ p : P.obj Γ, A.Term p
  map σ := ↾fun x => ⟨P.map σ x.1, A.reindex σ.unop x.2⟩
  map_id Γ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply A.total_ext
    · change P.map (𝟙 Γ) x.1 = x.1
      rw [P.map_id]
      rfl
    · exact Category.id_comp _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply A.total_ext
    · change P.map (f ≫ g) x.1 = P.map g (P.map f x.1)
      rw [P.map_comp]
      rfl
    · exact Category.assoc _ _ _

/-- The projection from the terms of the family to their parameters. -/
def proj : A.Tm ⟶ P where
  app _ := ↾fun x => x.1
  naturality _ _ _ := by rfl

/-- The family reindexed along a map `f : Q ⟶ P` of presheaves of parameters. -/
def pull (f : Q ⟶ P) : Family U Q where
  code q := A.code (f.app _ q)
  naturality σ q := by rw [f.naturality_apply, A.naturality]

/-- The generic term of the type of a parameter `p` over `Γ`: over the context extension of `Γ`
by that type, the parameter `p` weakened along the display map, with the variable as its term. -/
def generic (p : P.obj (op Γ)) : A.Tm.obj (op (U.ext (A.code p))) :=
  ⟨P.map (U.disp (A.code p)).op p, ⟨U.var _, by rw [A.naturality, U.var_tp]⟩⟩

end Family
end SimplicialHoTT
