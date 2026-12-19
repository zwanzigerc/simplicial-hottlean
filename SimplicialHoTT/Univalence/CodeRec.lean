/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CodeEliminator

/-!
# HoTTLean's identity recursor applied to the path between two codes

Let `e` be an identity eliminator for the identity types of codes `UniverseJ.codeIntro U`, with
motives in a universe `V`. Given a motive `d` over the simplicial set `P U` of paths of codes, a
family of paths `z` and a term `c` of the motive at the constant paths on the starting points of
`z`, `UniverseJ.applyRec` applies HoTTLean's `idRec` to `z`. The result is a term of the motive at
`z` (`UniverseJ.applyRec_tp`), which agrees with `c` after any substitution that makes `z` a
constant path (`UniverseJ.applyRec_on_refl`). `UniverseJ.Recursor` packages such an operation with
these two equations.

## Main definitions

* `UniverseJ.applyRec`: path induction along paths of codes, for a given identity eliminator.
* `UniverseJ.codeRec`: the same for the eliminator `UniverseJ.codeElim`.
* `UniverseJ.Recursor`: path induction on codes with its typing and computation equations.
* `UniverseJ.standard`: the recursor given by `UniverseJ.codeRec`.

## Main results

* `UniverseJ.applyRec_tp`, `UniverseJ.applyRec_on_refl`: the typing and computation equations.
-/

noncomputable section
universe v
open CategoryTheory Limits HomotopicalAlgebra Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.UniverseJ

variable (U : SSet.{v}) (V : UnstructuredUniverse SSet.{v})
    {T D : SSet.{v}} (d : P U ⟶ V.Ty) (z : T ⟶ P U) (c : T ⟶ V.Tm)
    (h : c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d)

private lemma typed :
    z ≫ (paths U).tp = (codeIntro U).Id (A := terminal.from T) (z ≫ p₀ U) (z ≫ p₁ U)
      (terminalIsTerminal.hom_ext ..) (terminalIsTerminal.hom_ext ..) := by
  change z ≫ prod.lift (p₀ U) (p₁ U) = prod.lift (z ≫ p₀ U) (z ≫ p₁ U)
  apply prod.hom_ext <;> simp

section
variable (e : PolymorphicIdElim (codeIntro U) V)

/-- Path induction along the family of paths `z`: HoTTLean's `idRec` for the eliminator `e`, with
the motive `d` over the paths in `U` and the term `c` of the motive at the constant paths on the
starting points of `z`. -/
def applyRec (e : PolymorphicIdElim (codeIntro U) V) (h : c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d) :
    T ⟶ V.Tm :=
  e.idRec (A := terminal.from T) (z ≫ p₀ U) (terminalIsTerminal.hom_ext ..) _ rfl
    ((paths U).var _ ≫ d) c (by
      rw [substCons_var_assoc]
      change c ≫ V.tp = ((z ≫ p₀ U) ≫ refl U) ≫ d
      simp only [Category.assoc, h])
    (z ≫ p₁ U) (terminalIsTerminal.hom_ext ..) z (typed U z)

lemma applyRec_tp : applyRec U V d z c e h ≫ V.tp = z ≫ d := by
  unfold applyRec
  rw [e.idRec_tp _ _ _ rfl, substCons_var_assoc]

private theorem inst_refl (σ : D ⟶ T) (a : D ⟶ U) (hz : σ ≫ z = a ≫ refl U) :
    σ ≫ (codeIntro U).motiveInst (A := terminal.from T)
      (z ≫ p₀ U) (terminalIsTerminal.hom_ext ..) (z ≫ p₁ U)
      (terminalIsTerminal.hom_ext ..) z (typed U z) =
    σ ≫ (codeIntro U).reflInst (A := terminal.from T) (z ≫ p₀ U)
      (terminalIsTerminal.hom_ext ..) := by
  unfold PolymorphicIdIntro.reflInst PolymorphicIdIntro.motiveInst
  apply ((paths U).disp_pullback _).hom_ext
  · rw [Category.assoc σ, Category.assoc σ, substCons_var, substCons_var]
    change σ ≫ z = σ ≫ (z ≫ p₀ U) ≫ refl U
    rw [Category.assoc z, ← Category.assoc σ z, hz, Category.assoc, refl_p₀_assoc]
  · rw [Category.assoc σ, Category.assoc σ, substCons_disp, substCons_disp]
    apply ((types U).disp_pullback _).hom_ext
    · rw [Category.assoc σ, Category.assoc σ, substCons_var, substCons_var,
        ← Category.assoc, ← Category.assoc, hz]
      simp
    · rw [Category.assoc σ, Category.assoc σ, substCons_disp, substCons_disp]

theorem applyRec_on_refl (σ : D ⟶ T) (a : D ⟶ U) (hz : σ ≫ z = a ≫ refl U) :
    σ ≫ applyRec U V d z c e h = σ ≫ c := by
  unfold applyRec PolymorphicIdElim.idRec
  rw [← Category.assoc, inst_refl U z σ a hz, Category.assoc, e.reflSubst_jElim]

end

variable [Fibration V.tp]

/-- Path induction along `z` for a universe `V` whose display is a Kan fibration: HoTTLean's
`idRec` in a code-indexed motive, for the eliminator `codeElim` (`applyRec`). -/
def codeRec (h : c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d) : T ⟶ V.Tm :=
  applyRec U V d z c (codeElim U V) h

lemma codeRec_tp : codeRec U V d z c h ≫ V.tp = z ≫ d :=
  applyRec_tp U V d z c h (codeElim U V)

lemma codeRec_on_refl (σ : D ⟶ T) (a : D ⟶ U) (e : σ ≫ z = a ≫ refl U) :
    σ ≫ codeRec U V d z c h = σ ≫ c :=
  applyRec_on_refl U V d z c h (codeElim U V) σ a e

end SimplicialHoTT.UniverseJ

namespace SimplicialHoTT.UniverseJ

/-- Path induction on codes, with its typing and computation equations.
Both uses in the equivalence comparison use the same induction operation. -/
structure Recursor (U : SSet.{v}) (V : UnstructuredUniverse SSet.{v}) where
  /-- Path induction: from a motive `d` over the paths in `U`, a family of paths `z` and a term
  `c` of the motive at the constant paths on the starting points of `z`, a term of `V`. -/
  run : ∀ {T : SSet.{v}} (d : P U ⟶ V.Ty) (z : T ⟶ P U) (c : T ⟶ V.Tm),
    c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d → (T ⟶ V.Tm)
  /-- The result of `run` is a term of the motive at `z`. -/
  tp : ∀ {T : SSet.{v}} (d : P U ⟶ V.Ty) (z : T ⟶ P U) (c : T ⟶ V.Tm)
    (h : c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d), run d z c h ≫ V.tp = z ≫ d
  /-- After any substitution that makes `z` a constant path, `run` agrees with `c`. -/
  on_refl : ∀ {T D : SSet.{v}} (d : P U ⟶ V.Ty) (z : T ⟶ P U) (c : T ⟶ V.Tm)
    (h : c ≫ V.tp = z ≫ p₀ U ≫ refl U ≫ d) (σ : D ⟶ T) (a : D ⟶ U),
    σ ≫ z = a ≫ refl U → σ ≫ run d z c h = σ ≫ c

/-- Induction in the auxiliary path display when no larger universe is specified. -/
def standard (U : SSet.{v}) (V : UnstructuredUniverse SSet.{v}) [Fibration V.tp] :
    Recursor U V where
  run d z c h := codeRec U V d z c h
  tp d z c h := codeRec_tp U V d z c h
  on_refl d z c h σ a e := codeRec_on_refl U V d z c h σ a e

end SimplicialHoTT.UniverseJ
