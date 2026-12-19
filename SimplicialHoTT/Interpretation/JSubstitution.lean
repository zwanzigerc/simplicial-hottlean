/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.JBridge

/-!
# Naturality of the recursor on classified paths of codes

Path induction on codes through a Russell path structure, `UniverseJ.RussellPaths.applyRec`, is
natural in its context: precomposing the path `z` and the reflexivity branch `c` with a map `σ`
precomposes the result with `σ` (`applyRec_subst`). The proof reduces to the substitution law
`idRec_comp` of HoTTLean's identity eliminator, after checking that the constant type of codes, the
identity family and the decoding of the motive context are stable under substitution
(`A_subst`, `W_subst`, `decode_subst`). `KanUniverseTower.FrontJ.run_subst` restates this for
the recursor `KanUniverseTower.FrontJ.run` of a tower of Kan levels on Kan contexts, and
`FrontJ.run_subst` for the recursor `FrontJ.run` of the simplicial tower of a sequence of cutoffs.

## Main results

* `UniverseJ.RussellPaths.applyRec_subst`: naturality of path induction on codes.
* `KanUniverseTower.FrontJ.run_subst`: naturality of `KanUniverseTower.FrontJ.run`.
* `FrontJ.run_subst`: naturality of `FrontJ.run`.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace UniverseJ.RussellPaths
variable {U : SSet.{v}} {V W : UnstructuredUniverse SSet.{v}}
    {I : PolymorphicIdIntro V V} (R : RussellPaths U V I)
    (J : PolymorphicIdElim I W) {T D : SSet.{v}}
    (σ : D ⟶ T) (x : T ⟶ U)

theorem A_subst : σ ≫ R.A T = R.A D := by
  rw [A, terminal.comp_from_assoc]

theorem W_subst : V.substWk σ _ _ (R.A_subst σ) ≫ R.W x = R.W (σ ≫ x) := by
  unfold W PolymorphicIdIntro.weakenId
  rw [← I.Id_comp]
  simp only [α, Category.assoc, substWk_disp_assoc, substWk_var, R.A_subst]

theorem decode_subst :
    V.substWk _ _ _ (R.W_subst σ x) ≫ R.decode x = R.decode (σ ≫ x) := by
  apply R.paths.hom_ext
  · rw [Category.assoc, R.decode_t, R.decode_t, substWk_var]
  · rw [Category.assoc, R.decode_pair, R.decode_pair, substWk_disp_assoc]
    congr 1
    rw [params, params, prod.comp_lift, substWk_disp_assoc]
    congr 1
    apply R.codes.hom_ext
    · rw [Category.assoc, other_a, other_a, substWk_var]
    · exact terminalIsTerminal.hom_ext ..

theorem applyRec_subst (d : P U ⟶ W.Ty) (z : T ⟶ P U) (c : T ⟶ W.Tm)
    (h : c ≫ W.tp = z ≫ p₀ U ≫ refl U ≫ d) :
    R.applyRec J d (σ ≫ z) (σ ≫ c) (by rw [Category.assoc, h, Category.assoc]) =
      σ ≫ R.applyRec J d z c h := by
  unfold applyRec
  rw [← J.idRec_comp (I_eq := rfl) (σA_eq := R.A_subst σ) (σI_eq := R.W_subst σ (z ≫ p₀ U))]
  rw! [Category.assoc σ z (p₀ U)]
  simp only [← Category.assoc _ (R.decode _) d, R.decode_subst, α, Category.assoc]

end UniverseJ.RussellPaths

namespace KanUniverseTower.FrontJ
variable (T : KanUniverseTower.{v} univMax)
local notation "M" => KanLevelPair.operations T.lowerPair T.embedding
local notation "R" => FibrantDisplay.russellPaths (T.level 0) (T.level 1) T.embedding

-- Unifies implicit arguments at default transparency, as Lean did before this option: the proof
-- in the statement rewrites with `hc`.
set_option backward.isDefEq.respectTransparency false in
/-- `run` is natural in its context: precomposing the path and the reflexivity branch with `σ`
precomposes the result with `σ`. -/
theorem run_subst {Θ Δ : Kan.{v}} (z : Θ ⟶ (M).pathCtx) (d : (M).Ty (M).pathCtx)
    (c : Θ ⟶ (M).U.Tm) (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d)
    (σ : Δ ⟶ Θ) :
    run T (σ ≫ z) d (σ ≫ c) (by simp only [Category.assoc, hc]) =
      σ ≫ run T z d c hc :=
  ObjectProperty.hom_ext _ ((R).applyRec_subst ((T.level 1).ambientElim (T.level 0))
    σ.hom d.hom z.hom c.hom (congrArg (fun f => f.hom) hc))

end KanUniverseTower.FrontJ

namespace FrontJ
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
local notation "M" => Levels.operations (K.lowerPair D) (K.embedding D)

-- Unifies implicit arguments at default transparency, as Lean did before this option: the proof
-- in the statement rewrites with `hc`.
set_option backward.isDefEq.respectTransparency false in
theorem run_subst {T Δ : Kan.{v}} (z : T ⟶ (M).pathCtx) (d : (M).Ty (M).pathCtx)
    (c : T ⟶ (M).U.Tm) (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d)
    (σ : Δ ⟶ T) :
    run K D (σ ≫ z) d (σ ≫ c) (by simp only [Category.assoc, hc]) =
      σ ≫ run K D z d c hc :=
  KanUniverseTower.FrontJ.run_subst ((K.kanUniverseTower D).truncate univMax) z d c hc σ

end FrontJ
end SimplicialHoTT
