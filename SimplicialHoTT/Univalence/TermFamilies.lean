import SimplicialHoTT.Simplicial.PathTypes.PathTerms

/-!
# Families of HoTTLean types and their presheaves of terms

Parameters may be any presheaf on contexts. A term over a parameter is
a morphism into the term object with the prescribed code. All
substitutions are induced by precomposition.
-/

noncomputable section
open CategoryTheory Opposite Model Model.UnstructuredUniverse

namespace SimplicialHoTT
universe u v
variable {C : Type u} [Category.{v} C]

structure Family (U : UnstructuredUniverse C) (P : Cᵒᵖ ⥤ Type v) where
  code {Γ : C} (p : P.obj (op Γ)) : Γ ⟶ U.Ty
  naturality {Γ Δ : C} (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) :
    code (P.map σ.op p) = σ ≫ code p

namespace Family
variable {U : UnstructuredUniverse C} {P Q : Cᵒᵖ ⥤ Type v}
  (A : Family U P) {Γ Δ : C}

abbrev Term (p : P.obj (op Γ)) := {t : Γ ⟶ U.Tm // t ≫ U.tp = A.code p}

def reindex (σ : Δ ⟶ Γ) {p : P.obj (op Γ)} (t : A.Term p) : A.Term (P.map σ.op p) :=
  ⟨σ ≫ t.val, by rw [Category.assoc, t.property, A.naturality]⟩

@[simp] theorem reindex_val (σ : Δ ⟶ Γ) {p : P.obj (op Γ)} (t : A.Term p) :
    (A.reindex σ t).val = σ ≫ t.val := rfl

theorem total_ext {x y : Σ p : P.obj (op Γ), A.Term p}
    (ep : x.1 = y.1) (et : x.2.val = y.2.val) : x = y := by
  obtain ⟨p,t⟩ := x
  obtain ⟨q,u⟩ := y
  change p = q at ep
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext et)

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

def proj : A.Tm ⟶ P where
  app _ := ↾fun x => x.1
  naturality _ _ _ := by rfl

def pull (f : Q ⟶ P) : Family U Q where
  code q := A.code (f.app _ q)
  naturality σ q := by rw [f.naturality_apply, A.naturality]

def generic (p : P.obj (op Γ)) : A.Tm.obj (op (U.ext (A.code p))) :=
  ⟨P.map (U.disp (A.code p)).op p, ⟨U.var _, by rw [A.naturality, U.var_tp]⟩⟩

end Family
end SimplicialHoTT
