/-
Ported from sinhp/HoTTLean, branch TYPES2026, commit
a9344e9fde264bcf375a0c5ea0f0d370080f9db7, Apache License 2.0.
HoTTLean/Model/Unstructured/UnstructuredUniverse.lean, lines 439–605.
-/
import SimplicialHoTT.NaturalModel.Unstructured

universe v u

noncomputable section

open CategoryTheory Limits Opposite

namespace Model
namespace UnstructuredUniverse

variable {Ctx : Type u} [Category Ctx] (M : UnstructuredUniverse Ctx)

structure PolymorphicIdIntro (U0 U1 : UnstructuredUniverse Ctx) where
  (Id : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a0 a1 : Γ ⟶ U0.Tm), (a0 ≫ U0.tp = A) → a1 ≫ U0.tp = A →
    (Γ ⟶ U1.Ty))
  (Id_comp : ∀ {Γ Δ} (σ : Δ ⟶ Γ) {A : Γ ⟶ U0.Ty} (a0 a1 : Γ ⟶ U0.Tm)
    (a0_tp : a0 ≫ U0.tp = A) (a1_tp : a1 ≫ U0.tp = A),
    Id (A := σ ≫ A) (σ ≫ a0) (σ ≫ a1) (by cat_disch) (by cat_disch) = σ ≫ Id a0 a1 a0_tp a1_tp)
  (refl : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm), a ≫ U0.tp = A → (Γ ⟶ U1.Tm))
  (refl_comp : ∀ {Γ Δ} (σ : Δ ⟶ Γ) {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm)
    (a_tp : a ≫ U0.tp = A), refl (σ ≫ a) (by cat_disch) = σ ≫ refl a a_tp)
  (refl_tp : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A),
    refl a a_tp ≫ U1.tp = Id a a a_tp a_tp)

section

variable {U0 U1 : UnstructuredUniverse Ctx} (i : PolymorphicIdIntro U0 U1)

namespace PolymorphicIdIntro

attribute [simp] refl_tp

variable {Γ Δ} (σ : Δ ⟶ Γ) {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)

/-- Given `Γ ⊢ a : A`, this is the identity type `Γ.(y : A) ⊢ Id(a, y) : U1.Ty`. -/
@[simp]
abbrev weakenId : U0.ext A ⟶ U1.Ty :=
  i.Id (A := U0.disp A ≫ A) (U0.disp A ≫ a) (U0.var A) (by simp [*]) (by simp)

lemma weakenId_comp :
    i.weakenId (A := σ ≫ A) (σ ≫ a) (by simp [*]) =
    U0.substWk σ A ≫ i.weakenId a a_tp := by
  simp [← Id_comp]

/-- Given `Γ ⊢ a : A`, this is the context `Γ.(y : A).Id(a, y)`. -/
@[simp]
abbrev motiveCtx : Ctx :=
  U1.ext (i.weakenId a a_tp)

variable (b : Γ ⟶ U0.Tm) (b_tp : b ≫ U0.tp = A)
  (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = i.Id a b a_tp b_tp)

/-- Given `Γ ⊢ b : A` and `Γ ⊢ h : Id(a, b)`,
this is the substitution `Γ ⊢ σ.b.h : Γ.(y : A).Id(a, y)`. -/
abbrev motiveInst : Γ ⟶ i.motiveCtx a a_tp :=
  let σb := U0.substCons (𝟙 _) A b (by simp [b_tp])
  U1.substCons σb (i.weakenId a a_tp) h (by simp +zetaDelta [*, ← Id_comp])

/-- Given `Γ ⊢ a : A`, this is the substitution `Γ ⊢ 𝟙.a.refl : Γ.(y : A).Id(a, y)`. -/
abbrev reflInst : Γ ⟶ i.motiveCtx a a_tp :=
  i.motiveInst a a_tp a a_tp (i.refl a a_tp) (by simp)

/-- Given a substitution `Δ ⊢ σ : Γ` and `Γ ⊢ a : A`,
this is the substitution `Δ.(y : σ ≫ A).Id(σ ≫ a, y) ⊢ (↑²≫σ).v₁.v₀ : Γ.(y : A).Id(a, y)`. -/
abbrev motiveSubst {σA} (σA_eq : σA = σ ≫ A := by rfl) :
    i.motiveCtx (A := σA) (σ ≫ a) (by simp [*]) ⟶ i.motiveCtx a a_tp :=
  U1.substWk (U0.substWk σ A σA (by simp [*])) _ _ (by
    simp [← Id_comp, substWk_disp_assoc, σA_eq])

@[reassoc]
lemma motiveInst_comp_motiveSubst
    {σA} (σA_eq : σA = σ ≫ A := by rfl) :
    i.motiveInst (σ ≫ a) (by simp [*]) (σ ≫ b) (by simp [*]) (σ ≫ h) (by simp [*, Id_comp]) ≫
      i.motiveSubst σ a a_tp σA_eq =
    σ ≫ i.motiveInst a a_tp b b_tp h h_tp := by
  subst a_tp σA_eq
  repeat any_goals apply (disp_pullback ..).hom_ext
  any_goals simp [substWk_disp]

@[reassoc]
lemma reflInst_comp_motiveSubst {σA} (σA_eq : σA = σ ≫ A := by rfl) :
    i.reflInst (A := σA) (σ ≫ a) (by simp [*]) ≫ i.motiveSubst σ a a_tp σA_eq =
    σ ≫ i.reflInst a a_tp := by
  convert i.motiveInst_comp_motiveSubst ..
  simp [← refl_comp, *]

end PolymorphicIdIntro

open PolymorphicIdIntro in
structure PolymorphicIdElim (U2 : UnstructuredUniverse Ctx) where
  /-- Paulin-Mohring formulation of the J rule,
  stated over the context `Γ.(y : A).Id(a, y)`. -/
  (jElim : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (C : i.motiveCtx a a_tp ⟶ U2.Ty)
    (c : Γ ⟶ U2.Tm), (c ≫ U2.tp = i.reflInst a a_tp ≫ C) →
    (i.motiveCtx a a_tp ⟶ U2.Tm))
  (jElim_comp : ∀ {Γ Δ} (σ : Δ ⟶ Γ) {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (C : i.motiveCtx a a_tp ⟶ U2.Ty)
    (c : Γ ⟶ U2.Tm) (c_tp : c ≫ U2.tp = i.reflInst a a_tp ≫ C),
    jElim (σ ≫ a) (by simp [a_tp]) (i.motiveSubst σ a a_tp rfl ≫ C) (σ ≫ c)
      (by simp [*, reflInst_comp_motiveSubst_assoc]) =
    i.motiveSubst σ a a_tp rfl ≫ jElim a a_tp C c c_tp)
  (jElim_tp : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (C : i.motiveCtx a a_tp ⟶ U2.Ty)
    (c : Γ ⟶ U2.Tm) (c_tp : c ≫ U2.tp = i.reflInst a a_tp ≫ C),
    jElim a a_tp C c c_tp ≫ U2.tp = C)
  (reflSubst_jElim : ∀ {Γ} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (C : i.motiveCtx a a_tp ⟶ U2.Ty)
    (c : Γ ⟶ U2.Tm) (c_tp : c ≫ U2.tp = i.reflInst a a_tp ≫ C),
    i.reflInst a a_tp ≫ jElim a a_tp C c c_tp = c)

namespace PolymorphicIdElim
open PolymorphicIdIntro

attribute [simp] jElim_tp reflSubst_jElim

variable {i} {U2 : UnstructuredUniverse Ctx} (e : PolymorphicIdElim i U2)
  {Γ Δ} (σ : Δ ⟶ Γ)
  {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
  (I : U0.ext A ⟶ U1.Ty) (I_eq : I = i.weakenId a a_tp := by rfl)
  (M : U1.ext I ⟶ U2.Ty)
  (r : Γ ⟶ U2.Tm)
  (r_tp : r ≫ U2.tp =
    -- TODO: by>
    U1.substCons (U0.sec A a a_tp) I (i.refl a a_tp) (by simp [I_eq, ← Id_comp]) ≫ M)
  (b : Γ ⟶ U0.Tm) (b_tp : b ≫ U0.tp = A)
  (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = i.Id a b a_tp b_tp)

def idRec : Γ ⟶ U2.Tm :=
  i.motiveInst a a_tp b b_tp h h_tp ≫
  e.jElim a a_tp (eqToHom (by simp [I_eq]) ≫ M) r
    (by
      rw [r_tp]; congr 1 <;> simp [I_eq]
      . rw! [I_eq]; rfl)

theorem idRec_comp (σA) (σA_eq : σ ≫ A = σA)
    (σI) (σI_eq : U0.substWk σ A σA σA_eq ≫ I = σI) :
    e.idRec (A := σA) (σ ≫ a) (by simp [*])
      σI (by simp [← Id_comp, ← σI_eq, *])
      (U1.substWk (U0.substWk σ _ _ σA_eq) _ _ σI_eq ≫ M)
      (σ ≫ r) (by
        rw [Category.assoc, r_tp]
        simp only [← Category.assoc]; congr 1
        apply (U1.disp_pullback _).hom_ext <;>
          simp [← refl_comp, comp_sec, *])
      (σ ≫ b) (by simp [*])
      (σ ≫ h) (by simp [*, ← Id_comp]) =
    σ ≫ e.idRec a a_tp I I_eq M r r_tp b b_tp h h_tp := by
  unfold idRec
  slice_rhs 1 2 => rw [← motiveInst_comp_motiveSubst]
  slice_rhs 2 3 => rw [← jElim_comp]
  cases I_eq
  have : σI =
      i.Id (A := U0.disp σA ≫ σA) (U0.disp σA ≫ σ ≫ a) (U0.var σA) (by simp [*]) (by simp) := by
    cases σI_eq; simp [← Id_comp, *]
  cases this; cases σA_eq
  simp

@[simp]
theorem idRec_tp :
    e.idRec a a_tp I I_eq M r r_tp b b_tp h h_tp ≫ U2.tp =
      U1.substCons (U0.sec A b b_tp) I h (by simp [h_tp, I_eq, ← Id_comp]) ≫ M := by
  simp only [idRec, Category.assoc, jElim_tp]
  rw! (castMode := .all) [I_eq]
  simp only [← Category.assoc]; congr 1
  simp [motiveInst, sec]

@[simp]
theorem idRec_refl :
    e.idRec a a_tp I I_eq M r r_tp a a_tp (i.refl a a_tp) (by simp) = r := by
  simp [idRec]

end PolymorphicIdElim

end

end UnstructuredUniverse

end Model
