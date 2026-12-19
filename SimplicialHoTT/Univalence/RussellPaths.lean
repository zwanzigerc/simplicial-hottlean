/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.HigherCodePaths

/-!
# Reading the motive context of J on a Russell universe

The upper display classifies both the lower codes and their identity type.
The two pullback squares let us recover the path of codes from the bound
variable in an arbitrary motive context.

`RussellPaths U V I` records these two squares for a simplicial set `U` of codes and a universe
`V` with identity types `I`: the codes are the terms of a closed type `u` of `V`, the paths of
codes are the terms of the identity type of two codes, and constant paths are reflexivity.
`RussellPaths.decode` reads the motive context `T.(y : u).Id(x, y)` of identity elimination at a
code `x` as a path of codes. `HigherRec` turns elimination rules for `I` into path induction on
codes in this way, and constructs these data for the Russell embedding of a lower universe into a
higher one.

## Main definitions

* `UniverseJ.RussellPaths`: a closed type of codes and the paths of codes as its identity type.
* `UniverseJ.RussellPaths.decode`: the path of codes represented by a motive context.

## Main results

* `UniverseJ.RussellPaths.decode_inst`: instantiating the motive context at a code `y` and a proof
  of `Id(x, y)`, then decoding, gives the path that the proof represents.
* `UniverseJ.RussellPaths.decode_refl`: the instance at reflexivity decodes to the constant path.
* `UniverseJ.RussellPaths.inst_refl`: where a path is constant, its instance agrees with the
  instance at reflexivity.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.UniverseJ
universe v

/-- Paths of codes as identity proofs in a universe `V` with identity types `I`: the codes `U` are
the terms of a closed type `u`, the paths between two codes are the terms of their identity type,
and constant paths are reflexivity. -/
structure RussellPaths (U : SSet.{v}) (V : UnstructuredUniverse SSet.{v})
    (I : PolymorphicIdIntro V V) where
  /-- The closed type whose terms are the codes. -/
  u : ⊤_ SSet ⟶ V.Ty
  /-- Each code as a term of `V`. -/
  a : U ⟶ V.Tm
  /-- The codes are exactly the terms of type `u`. -/
  codes : IsPullback a (terminal.from U) V.tp u
  /-- Each path of codes as a term of `V`. -/
  t : P U ⟶ V.Tm
  /-- Over the pairs of codes, the paths are exactly the terms of the identity type of the two
  codes. -/
  paths : IsPullback t (prod.lift (p₀ U) (p₁ U)) V.tp
    (I.Id (A := terminal.from (U ⨯ U) ≫ u) (prod.fst ≫ a) (prod.snd ≫ a)
      (by rw [Category.assoc, codes.w, ← Category.assoc, terminal.comp_from])
      (by rw [Category.assoc, codes.w, ← Category.assoc, terminal.comp_from]))
  /-- Constant paths are reflexivity. -/
  constant : refl U ≫ t = I.refl a codes.w

namespace RussellPaths
variable {U : SSet.{v}} {V : UnstructuredUniverse SSet.{v}}
    {I : PolymorphicIdIntro V V} (R : RussellPaths U V I)
    {T D : SSet.{v}}

/-- The closed type `u` of codes, weakened to the context `T`. -/
abbrev A (T : SSet.{v}) := terminal.from T ≫ R.u
/-- A code over `T`, as a term of `V`; it has type `A T` by `typed`. -/
abbrev α (x : T ⟶ U) := x ≫ R.a

theorem typed (x : T ⟶ U) : R.α x ≫ V.tp = R.A T := by
  rw [α, Category.assoc, R.codes.w, ← Category.assoc, terminal.comp_from]

/-- The identity type of two codes, over the context `U ⨯ U` of pairs of codes. -/
abbrev code := I.Id (R.α (prod.fst : U ⨯ U ⟶ U)) (R.α prod.snd) (R.typed _) (R.typed _)

theorem code_comp (x y : T ⟶ U) :
    prod.lift x y ≫ R.code = I.Id (R.α x) (R.α y) (R.typed _) (R.typed _) := by
  unfold code
  rw [← I.Id_comp]
  simp only [α, prod.lift_fst_assoc, prod.lift_snd_assoc, A, terminal.comp_from_assoc]

theorem path_tp (z : T ⟶ P U) :
    (z ≫ R.t) ≫ V.tp = I.Id (R.α (z ≫ p₀ U)) (R.α (z ≫ p₁ U)) (R.typed _) (R.typed _) := by
  rw [← R.code_comp, Category.assoc, R.paths.w, ← Category.assoc, prod.comp_lift]

/-- Decode the second code variable in the extended context. -/
def other (T : SSet.{v}) : V.ext (R.A T) ⟶ U :=
  R.codes.lift (V.var _) (terminal.from _) (by
    rw [(V.disp_pullback _).w, A, terminal.comp_from_assoc])

theorem other_a (T : SSet.{v}) : R.other T ≫ R.a = V.var (R.A T) :=
  R.codes.lift_fst ..

variable (x : T ⟶ U)

/-- The two codes over the context `T.(y : u)`: the code `x`, weakened, and the variable `y`, read
as a code. -/
abbrev params := prod.lift (V.disp (R.A T) ≫ x) (R.other T)
/-- The identity type `Id(x, y)` over `T.(y : u)`, whose context extension is the motive context
of identity elimination at `x`. -/
abbrev W := I.weakenId (R.α x) (R.typed x)

theorem params_code : R.params x ≫ R.code = R.W x := by
  rw [params, R.code_comp]
  simp only
      [W, PolymorphicIdIntro.weakenId, α, Category.assoc, other_a, A, terminal.comp_from_assoc]

/-- The path of codes represented by the motive context `T.(y : u).(h : Id(x, y))` of identity
elimination at `x`: the variable `h`, read as a path from `x` to `y`. -/
def decode : I.motiveCtx (R.α x) (R.typed x) ⟶ P U :=
  R.paths.lift (V.var (R.W x)) (V.disp _ ≫ R.params x) (by
    change _ = _ ≫ R.code
    rw [Category.assoc, R.params_code, (V.disp_pullback _).w])

theorem decode_t : R.decode x ≫ R.t = V.var (R.W x) :=
  R.paths.lift_fst ..

theorem decode_pair :
    R.decode x ≫ prod.lift (p₀ U) (p₁ U) = V.disp (R.W x) ≫ R.params x :=
  R.paths.lift_snd ..

theorem decode_inst (y : T ⟶ U) (q : T ⟶ V.Tm)
    (hq : q ≫ V.tp = I.Id (R.α x) (R.α y) (R.typed x) (R.typed y))
    (z : T ⟶ P U) (hx : z ≫ p₀ U = x) (hy : z ≫ p₁ U = y) (ht : z ≫ R.t = q) :
    I.motiveInst (R.α x) (R.typed x) (R.α y) (R.typed y) q hq ≫ R.decode x = z := by
  apply R.paths.hom_ext
  · rw [Category.assoc, decode_t, PolymorphicIdIntro.motiveInst, substCons_var, ht]
  · rw [Category.assoc, decode_pair, PolymorphicIdIntro.motiveInst, substCons_disp_assoc,
        params, prod.comp_lift, prod.comp_lift z, hx, hy, substCons_disp_assoc, Category.id_comp]
    congr 1
    apply R.codes.hom_ext
    · rw [Category.assoc, other_a, substCons_var]
    · exact terminalIsTerminal.hom_ext ..

theorem constant_comp : x ≫ refl U ≫ R.t = I.refl _ (R.typed x) := by
  rw [R.constant, ← I.refl_comp]
  congr 1
  simp only [A, Category.assoc, R.codes.w, terminal.comp_from_assoc]

theorem decode_refl :
    I.reflInst (R.α x) (R.typed x) ≫ R.decode x = x ≫ refl U := by
  apply R.decode_inst x x
  · rw [Category.assoc, refl_p₀, Category.comp_id]
  · rw [Category.assoc, refl_p₁, Category.comp_id]
  · rw [Category.assoc, R.constant_comp]

theorem decode_path (z : T ⟶ P U) :
    I.motiveInst _ (R.typed (z ≫ p₀ U)) _ (R.typed (z ≫ p₁ U)) _ (R.path_tp z) ≫
      R.decode (z ≫ p₀ U) = z :=
  R.decode_inst _ _ _ _ z rfl rfl rfl

theorem inst_refl (z : T ⟶ P U) (σ : D ⟶ T) (b : D ⟶ U) (hz : σ ≫ z = b ≫ refl U) :
    σ ≫ I.motiveInst _ (R.typed (z ≫ p₀ U)) _ (R.typed (z ≫ p₁ U)) _ (R.path_tp z) =
    σ ≫ I.reflInst _ (R.typed (z ≫ p₀ U)) := by
  unfold PolymorphicIdIntro.reflInst PolymorphicIdIntro.motiveInst
  apply (V.disp_pullback _).hom_ext
  · rw [Category.assoc σ, Category.assoc σ, substCons_var, substCons_var]
    rw [← R.constant_comp]
    simp only [Category.assoc, ← Category.assoc σ z, hz, refl_p₀_assoc]
  · rw [Category.assoc σ, Category.assoc σ, substCons_disp, substCons_disp]
    apply (V.disp_pullback _).hom_ext
    · rw [Category.assoc σ, Category.assoc σ, substCons_var, substCons_var]
      simp only [α, Category.assoc, ← Category.assoc σ z, hz, refl_p₀_assoc, refl_p₁_assoc]
    · rw [Category.assoc σ, Category.assoc σ, substCons_disp, substCons_disp]

end RussellPaths
end SimplicialHoTT.UniverseJ
