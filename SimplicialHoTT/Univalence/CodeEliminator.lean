/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.UniverseJ

/-!
# Heterogeneous identity elimination for paths of codes

Let `U` be a simplicial set; in the application it is the simplicial set of codes. The first
universe, `UniverseJ.types U`, has one type with terms the codes of `U`. The second,
`UniverseJ.paths U`, has pairs of codes as types and paths between them as terms. Identity
formation takes two codes to their pair, and reflexivity is the constant path
(`UniverseJ.codeIntro`). The motive uses a separate universe whose display is a Kan fibration.
This gives HoTTLean's Paulin-Mohring rule without requiring a code in `U` for `U`
(`UniverseJ.codeElim`).

The eliminator shrinks the generic path of the motive context to its starting point with the
minimum connection (`UniverseJ.codeContract`), lifts the base case along the resulting homotopy
of motive types with the normal cleavage of the motive display, and evaluates the lift at the
final endpoint. Uniformity of the cleavage gives stability under substitution, and normality the
strict computation rule at reflexivity.

## Main definitions

* `UniverseJ.types`, `UniverseJ.paths`: the universes of codes and of paths between codes.
* `UniverseJ.codeIntro`: identity types of codes and reflexivity.
* `UniverseJ.codeContract`: the homotopy from the reflexivity substitution to the identity of the
  motive context.
* `UniverseJ.codeElim`: identity elimination with motives in any universe whose display is a Kan
  fibration.
-/

noncomputable section
universe v
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet Model Model.UnstructuredUniverse
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.UniverseJ

/-- The universe in simplicial sets with display a simplicial map `p`, whose context extensions are
the ordinary pullbacks of `p`. -/
abbrev universeFrom {E B : SSet.{v}} (p : E ⟶ B) : UnstructuredUniverse SSet.{v} where
  Ty := B
  Tm := E
  tp := p
  ext A := pullback p A
  var A := pullback.fst p A
  disp A := pullback.snd p A
  disp_pullback A := IsPullback.of_hasPullback p A

variable (U : SSet.{v})

/-- The universe whose display is the map from `U` to the terminal simplicial set: over each
context it has a single type, whose terms are the maps into `U`. -/
abbrev types : UnstructuredUniverse SSet.{v} := universeFrom (terminal.from U)

/-- The universe whose display is the endpoint map `P U ⟶ U ⨯ U`: its types are pairs of maps
into `U`, and its terms of such a type are the paths in `U` between them. -/
abbrev paths : UnstructuredUniverse SSet.{v} := universeFrom (prod.lift (p₀ U) (p₁ U))

/-- Identity formation takes the pair of endpoints. Reflexivity is the constant path. -/
def codeIntro : PolymorphicIdIntro (types U) (paths U) where
  Id a b _ _ := prod.lift a b
  Id_comp {Γ Δ} σ {A} a b _ _ := by
    change prod.lift (σ ≫ a) (σ ≫ b) = σ ≫ prod.lift a b
    apply prod.hom_ext <;> simp
  refl a _ := a ≫ refl U
  refl_comp {Γ Δ} σ {A} a _ := Category.assoc _ _ _
  refl_tp a _ := by
    change (a ≫ refl U) ≫ prod.lift (p₀ U) (p₁ U) = prod.lift a a
    apply prod.hom_ext <;> simp

section Motive
variable {Γ Δ T : SSet.{v}} {A : Γ ⟶ (types U).Ty}
    (a : Γ ⟶ U) (ha : a ≫ (types U).tp = A)

/-- Forget both the target code and the path in a motive context. -/
def codeBase : (codeIntro U).motiveCtx a ha ⟶ Γ :=
  (paths U).disp ((codeIntro U).weakenId a ha) ≫ (types U).disp A

/-- Read the generic path in the motive context. -/
def codePath : (codeIntro U).motiveCtx a ha ⟶ P U :=
  (paths U).var ((codeIntro U).weakenId a ha)

@[reassoc]
lemma codePath_start : codePath U a ha ≫ p₀ U = codeBase U a ha ≫ a := by
  have e := (paths U).var_tp_assoc ((codeIntro U).weakenId a ha) prod.fst
  change codePath U a ha ≫ prod.lift (p₀ U) (p₁ U) ≫ prod.fst =
    (paths U).disp _ ≫ prod.lift ((types U).disp A ≫ a) ((types U).var A) ≫ prod.fst at e
  rw [prod.lift_fst, prod.lift_fst, ← Category.assoc] at e
  exact e

@[reassoc]
lemma codePath_end : codePath U a ha ≫ p₁ U =
    (paths U).disp ((codeIntro U).weakenId a ha) ≫ (types U).var A := by
  have e := (paths U).var_tp_assoc ((codeIntro U).weakenId a ha) prod.snd
  change codePath U a ha ≫ prod.lift (p₀ U) (p₁ U) ≫ prod.snd =
    (paths U).disp _ ≫ prod.lift ((types U).disp A ≫ a) ((types U).var A) ≫ prod.snd at e
  rw [prod.lift_snd, prod.lift_snd] at e
  exact e

lemma codeCtx_ext {f g : T ⟶ (codeIntro U).motiveCtx a ha}
    (hbase : f ≫ codeBase U a ha = g ≫ codeBase U a ha)
    (hpath : f ≫ codePath U a ha = g ≫ codePath U a ha) : f = g := by
  apply ((paths U).disp_pullback _).hom_ext hpath
  apply ((types U).disp_pullback A).hom_ext
  · rw [Category.assoc, Category.assoc, ← codePath_end, ← Category.assoc, hpath,
      Category.assoc]
  · rw [Category.assoc, Category.assoc]
    exact hbase

/-- A substitution into the motive is determined by the base substitution
and a path starting at the specified code. Its new target is the second endpoint. -/
def codeCons (γ : T ⟶ Γ) (z : T ⟶ P U) (hz : z ≫ p₀ U = γ ≫ a) :
    T ⟶ (codeIntro U).motiveCtx a ha :=
  (paths U).substCons
    ((types U).substCons γ A (z ≫ p₁ U) (terminalIsTerminal.hom_ext _ _))
    ((codeIntro U).weakenId a ha) z (by
      change z ≫ prod.lift (p₀ U) (p₁ U) =
        (types U).substCons γ A (z ≫ p₁ U) _ ≫
          prod.lift ((types U).disp A ≫ a) ((types U).var A)
      apply prod.hom_ext
      · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, substCons_disp_assoc, hz]
      · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, substCons_var])

@[reassoc]
lemma codeCons_base (γ : T ⟶ Γ) (z : T ⟶ P U) (hz : z ≫ p₀ U = γ ≫ a) :
    codeCons U a ha γ z hz ≫ codeBase U a ha = γ := by
  unfold codeCons codeBase
  rw [substCons_disp_assoc, substCons_disp]

@[reassoc]
lemma codeCons_path (γ : T ⟶ Γ) (z : T ⟶ P U) (hz : z ≫ p₀ U = γ ≫ a) :
    codeCons U a ha γ z hz ≫ codePath U a ha = z :=
  (paths U).substCons_var ..

@[reassoc]
lemma reflInst_base : (codeIntro U).reflInst a ha ≫ codeBase U a ha = 𝟙 Γ := by
  unfold PolymorphicIdIntro.reflInst PolymorphicIdIntro.motiveInst codeBase
  rw [substCons_disp_assoc, substCons_disp]

@[reassoc]
lemma reflInst_path : (codeIntro U).reflInst a ha ≫ codePath U a ha = a ≫ refl U := by
  unfold PolymorphicIdIntro.reflInst PolymorphicIdIntro.motiveInst codePath
  rw [substCons_var]
  rfl

@[reassoc]
lemma motiveSubst_base (σ : Δ ⟶ Γ) :
    (codeIntro U).motiveSubst σ a ha rfl ≫ codeBase U a ha =
      codeBase U (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc, ha]) ≫ σ := by
  unfold codeBase PolymorphicIdIntro.motiveSubst
  rw [substWk_disp_assoc, substWk_disp]
  exact (Category.assoc _ _ _).symm

@[reassoc]
lemma motiveSubst_path (σ : Δ ⟶ Γ) :
    (codeIntro U).motiveSubst σ a ha rfl ≫ codePath U a ha =
      codePath U (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc, ha]) := by
  unfold codePath PolymorphicIdIntro.motiveSubst
  rw [substWk_var]

/-- A homotopy from the reflexivity substitution to the identity. It fixes the
original context and contracts the generic path using the minimum connection. -/
def codeContract : (codeIntro U).motiveCtx a ha ⊗ Δ[1] ⟶ (codeIntro U).motiveCtx a ha :=
  codeCons U a ha (fst _ _ ≫ codeBase U a ha) (codePath U a ha ▷ Δ[1] ≫ contract U)
    (by rw [Category.assoc, contract_p₀, whiskerRight_fst_assoc, codePath_start, Category.assoc])

@[reassoc]
lemma codeContract_base : codeContract U a ha ≫ codeBase U a ha = fst _ _ ≫ codeBase U a ha :=
  codeCons_base ..

@[reassoc]
lemma codeContract_path : codeContract U a ha ≫ codePath U a ha =
    codePath U a ha ▷ Δ[1] ≫ contract U :=
  codeCons_path ..

@[reassoc]
lemma codeContract_zero : ι₀ ≫ codeContract U a ha =
    codeBase U a ha ≫ (codeIntro U).reflInst a ha := by
  apply codeCtx_ext U a ha
  · rw [Category.assoc, codeContract_base, ι₀_fst_assoc, Category.assoc, reflInst_base,
      Category.comp_id]
  · rw [Category.assoc, codeContract_path, ι₀_comp_assoc, contract_zero, codePath_start_assoc,
      Category.assoc, reflInst_path]

@[reassoc]
lemma codeContract_one : ι₁ ≫ codeContract U a ha = 𝟙 _ := by
  apply codeCtx_ext U a ha
  · rw [Category.assoc, codeContract_base, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, codeContract_path, ι₁_comp_assoc, contract_one, Category.comp_id,
      Category.id_comp]

@[reassoc]
lemma codeContract_refl : (codeIntro U).reflInst a ha ▷ Δ[1] ≫ codeContract U a ha =
    fst _ _ ≫ (codeIntro U).reflInst a ha := by
  apply codeCtx_ext U a ha
  · rw [Category.assoc, codeContract_base, whiskerRight_fst_assoc, Category.assoc]
  · rw [Category.assoc, codeContract_path, ← comp_whiskerRight_assoc, reflInst_path,
      comp_whiskerRight_assoc, contract_refl, whiskerRight_fst_assoc, Category.assoc, reflInst_path]

@[reassoc]
lemma codeContract_subst (σ : Δ ⟶ Γ) :
    codeContract U (A := σ ≫ A) (σ ≫ a) (by rw [Category.assoc, ha]) ≫
      (codeIntro U).motiveSubst σ a ha rfl =
    (codeIntro U).motiveSubst σ a ha rfl ▷ Δ[1] ≫ codeContract U a ha := by
  apply codeCtx_ext U a ha
  · simp only [Category.assoc, motiveSubst_base, codeContract_base, codeContract_base_assoc,
      whiskerRight_fst_assoc]
  · simp only [Category.assoc, motiveSubst_path, codeContract_path, ← comp_whiskerRight_assoc]

end Motive

section Lift
variable (V : UnstructuredUniverse SSet.{v}) [Fibration V.tp]
    {T D : SSet.{v}} (x : T ⟶ V.Tm) (H : T ⊗ Δ[1] ⟶ V.Ty) (h : x ≫ V.tp = ι₀ ≫ H)

/-- Evaluate the normal lift of a homotopy of motive codes at its final endpoint. -/
private def finish (h : x ≫ V.tp = ι₀ ≫ H) : T ⟶ V.Tm :=
  ι₁ ≫ (cleavage V.tp).lift x H h

private lemma finish_tp : finish V x H h ≫ V.tp = ι₁ ≫ H := by
  unfold finish
  erw [Category.assoc, (cleavage V.tp).lift_comp_self]

private lemma finish_subst (σ : D ⟶ T) (x' : D ⟶ V.Tm) (H' : D ⊗ Δ[1] ⟶ V.Ty)
    (h' : x' ≫ V.tp = ι₀ ≫ H') (hx : x' = σ ≫ x) (hH : H' = σ ▷ Δ[1] ≫ H) :
    finish V x' H' h' = σ ≫ finish V x H h := by
  subst x' H'
  exact congrArg (ι₁ ≫ ·) ((cleavage V.tp).lift_comp σ x H h)

private lemma finish_constant (σ : D ⟶ T) (A : D ⟶ V.Ty)
    (hH : σ ▷ Δ[1] ≫ H = fst D Δ[1] ≫ A) :
    σ ≫ finish V x H h = σ ≫ x := by
  have h' : (σ ≫ x) ≫ V.tp = ι₀ ≫ σ ▷ Δ[1] ≫ H := by
    rw [Category.assoc, h, ι₀_comp_assoc]
  rw [← finish_subst V x H h σ _ _ h' rfl rfl]
  have e := (cleavage V.tp).isNormal (σ ≫ x) _ h' A hH
  exact (congrArg (ι₁ ≫ ·) e).trans (ι₁_fst_assoc _ _)

end Lift

/-- HoTTLean's heterogeneous identity eliminator for code paths, with
motives in any universe whose display map is a Kan fibration. -/
def codeElim (V : UnstructuredUniverse SSet.{v}) [Fibration V.tp] :
    PolymorphicIdElim (codeIntro U) V where
  jElim a ha C c hc :=
    finish V (codeBase U a ha ≫ c) (codeContract U a ha ≫ C) (by
      rw [Category.assoc, hc, codeContract_zero_assoc])
  jElim_comp {Γ Δ} σ {A} a ha C c hc := by
    apply finish_subst
    · rw [motiveSubst_base_assoc]
    · exact codeContract_subst_assoc U a ha σ C
  jElim_tp a ha C c hc := by
    rw [finish_tp, codeContract_one_assoc]
  reflSubst_jElim a ha C c hc := by
    rw [finish_constant _ _ _ _ _ ((codeIntro U).reflInst a ha ≫ C)
      (by rw [codeContract_refl_assoc]), reflInst_base_assoc]

end SimplicialHoTT.UniverseJ
