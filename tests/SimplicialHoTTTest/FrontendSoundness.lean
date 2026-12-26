/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# Soundness for the frontend comparison over towers of levels

Tests for the interpretation of the elaborated value of `Identity.toEquiv₀₀` and of univalence for
it, in the modules `PathArgument`, `PathInputs`, `PathEvaluation`, `AbstractPath`,
`AppliedAgreement`, `InterpretedFrontend` and `FrontendUnivalence` of
`SimplicialHoTT.Interpretation`. The construction of `PathArgument` is made for any pair of Kan
levels (`KanLevelPair.pathArgument`), and those of the other modules for any tower
`T : KanUniverseTower univMax` of Kan levels (`KanUniverseTower.interpretation`,
`KanUniverseTower.frontend_sound`, …). The library states the first for a pair of classifiers `L`
at `L.toKanLevelPair`, and the others for a sequence of cutoffs `K` with classifiers `D` at the
tower `(K.kanUniverseTower D).truncate univMax`.

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that two
terms are definitionally equal. Each `check_corollary` states the statement of a theorem of the
library, proved by the theorem for a pair of levels or for a tower at the instance. The sections:

1. Two classifiers `L : Levels`: the bound identity proof as a path of lower codes.
2. The predicate `Expanded.Inputs`: it is equivalent to the predicate for the tower, and the
   results about it are those for the tower.
3. The evaluation of the normal form under its three binders.
4. The interpretation of univalence for an expression, and its soundness.
5. The elaborated value of `Identity.toEquiv₀₀`: agreement and soundness.
6. Any tower: the statements of the main theorems for a variable tower, the values of the
   interpretation, and the univalence criterion as a witness object for the display of level 0.
-/

open CategoryTheory SimplicialHoTT SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean (univMax Expr)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SimplicialHoTTTest.FrontendSoundness

universe v

/-! ## 1. The bound identity proof as a path of lower codes -/

section
variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model) {Γ : Kan.{v}}
  (σ : Γ ⟶ L.low.pairs) (b : Bridge (L.low.ops L.hκ))

check_defeq pathDomain : L.toKanLevelPair.pathDomain e σ ≟ L.pathDomain e σ
check_defeq pathArgument : L.toKanLevelPair.pathArgument e σ ≟ L.pathArgument e σ
check_defeq pathArgument_value :
  (L.pathArgument e σ).hom ≟
    L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e L.hμ).hom
check_corollary pathArgument_over : L.pathArgument_over e σ :=
  L.toKanLevelPair.pathArgument_over e σ
check_corollary pathArgument_src : L.pathArgument_src e σ :=
  L.toKanLevelPair.pathArgument_src e σ
check_corollary pathArgument_tgt : L.pathArgument_tgt e σ :=
  L.toKanLevelPair.pathArgument_tgt e σ
check_corollary pathArgument_var : L.pathArgument_var e σ :=
  L.toKanLevelPair.pathArgument_var e σ
check_corollary comparison_body : L.comparison_body e σ b :=
  L.toKanLevelPair.comparison_body e σ b

end

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-! ## 2. The predicate `Expanded.Inputs`

`Expanded.Inputs` and `KanUniverseTower.Expanded.Inputs` are two structures, so that the results
that assume the first are proved from those about the second through `inputs_iff`. -/

section
variable {χ : Type*} (I : Interpretation χ (K.seq D)) {Γ : (K.seq D).CObj} {x y p : Expr χ}
  {z : Γ.1 ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx}

/-- The three conditions of `Expanded.Inputs` are those of `KanUniverseTower.Expanded.Inputs` for
the tower `(K.kanUniverseTower D).truncate univMax`. -/
theorem inputs_iff :
    Expanded.Inputs I Γ z x y p ↔
      KanUniverseTower.Expanded.Inputs (T := (K.kanUniverseTower D).truncate univMax)
        I Γ z x y p :=
  ⟨fun h ↦ ⟨h.left, h.right, h.path⟩, fun h ↦ ⟨h.left, h.right, h.path⟩⟩

variable (h : Expanded.Inputs I Γ z x y p) (a : (D 0).Ty Γ.1)

include h in
check_corollary inputs_src : h.src :=
  KanUniverseTower.Expanded.Inputs.src (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)
include h in
check_corollary inputs_tgt : h.tgt :=
  KanUniverseTower.Expanded.Inputs.tgt (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)
include h in
check_corollary inputs_wk : h.wk a :=
  (inputs_iff K D I).mpr
    (KanUniverseTower.Expanded.Inputs.wk (T := (K.kanUniverseTower D).truncate univMax)
      ((inputs_iff K D I).mp h) a)
include h in
check_corollary inputs_underJ : h.underJ :=
  (inputs_iff K D I).mpr
    (KanUniverseTower.Expanded.Inputs.underJ (T := (K.kanUniverseTower D).truncate univMax)
      ((inputs_iff K D I).mp h))
check_corollary bound_inputs : Expanded.bound_inputs K D I :=
  (inputs_iff K D I).mpr
    (KanUniverseTower.Expanded.bound_inputs ((K.kanUniverseTower D).truncate univMax) I)
include h in
check_corollary transport_mem : h.transport_mem :=
  KanUniverseTower.Expanded.Inputs.transport_mem (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)
include h in
check_corollary isEquiv_mem : h.isEquiv_mem :=
  KanUniverseTower.Expanded.Inputs.isEquiv_mem (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)
include h in
check_corollary proof_mem : h.proof_mem :=
  KanUniverseTower.Expanded.Inputs.proof_mem (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)
include h in
check_corollary pair_mem : h.pair_mem :=
  KanUniverseTower.Expanded.Inputs.pair_mem (T := (K.kanUniverseTower D).truncate univMax)
    ((inputs_iff K D I).mp h)

end

/-! ## 3. The evaluation of the normal form under its three binders -/

check_corollary paths_mem : @Expanded.paths_mem K D :=
  @KanUniverseTower.Expanded.paths_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary body_mem : @Expanded.body_mem K D :=
  @KanUniverseTower.Expanded.body_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary normal_mem : @Expanded.normal_mem K D :=
  @KanUniverseTower.Expanded.normal_mem ((K.kanUniverseTower D).truncate univMax)

/-! ## 4. The interpretation of univalence for an expression -/

section
variable {χ : Type*}

check_corollary target_mem : @Expanded.target_mem χ K D :=
  @KanUniverseTower.Expanded.target_mem χ ((K.kanUniverseTower D).truncate univMax)
check_corollary applied_mem : @Expanded.applied_mem χ K D :=
  @KanUniverseTower.Expanded.applied_mem χ ((K.kanUniverseTower D).truncate univMax)
check_corollary claim_mem : @Expanded.claim_mem χ K D :=
  @KanUniverseTower.Expanded.claim_mem χ ((K.kanUniverseTower D).truncate univMax)
check_corollary univalenceType_mem : @Expanded.univalenceType_mem χ K D :=
  @KanUniverseTower.Expanded.univalenceType_mem χ ((K.kanUniverseTower D).truncate univMax)
check_corollary wf : @Expanded.wf χ K D :=
  @KanUniverseTower.Expanded.wf χ ((K.kanUniverseTower D).truncate univMax)
check_corollary sound : @Expanded.sound χ K D :=
  @KanUniverseTower.Expanded.sound χ ((K.kanUniverseTower D).truncate univMax)

variable [DecidableEq χ] (b : Bridge ((D 0).ops (K.inaccessible 0))) (name : χ)

check_defeq interpretation :
  ((K.kanUniverseTower D).truncate univMax).interpretation b name ≟
    Expanded.interpretation K D b name
check_defeq interpretation_value :
  Expanded.interpretation K D b name ≟
    (Interpretation.empty χ (K.seq D)).snoc name 1 (by change 1 < 3; decide) (K.uaTerm D b)

end

/-! ## 5. The elaborated value of `Identity.toEquiv₀₀` -/

check_corollary agreement : Expanded.agreement K D :=
  ((K.kanUniverseTower D).truncate univMax).agreement
check_corollary raw_mem : Expanded.raw_mem K D :=
  KanUniverseTower.Expanded.raw_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary frontend_sound : Expanded.frontend_sound K D :=
  ((K.kanUniverseTower D).truncate univMax).frontend_sound

/-! ## 6. Any tower -/

/-- The statement of `KanUniverseTower.frontend_sound`, for a variable tower: its only hypothesis
besides the tower is the univalence criterion for the level 0. -/
theorem tower_frontend_sound (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    Sound (T.interpretation b Expanded.name) Expanded.signature :=
  T.frontend_sound b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.frontend_sound tower_frontend_sound

/-- The statement of `KanUniverseTower.agreement`, for a variable tower and a variable
interpretation of the constants. -/
theorem tower_agreement (T : KanUniverseTower.{v} univMax)
    (I : Interpretation Lean.Name T.toUHomSeq) (b : Bridge (T.ops 0)) :
    Expanded.interpret I T.length_ok = KanUniverseTower.Univalence.closedComparison T b :=
  T.agreement I b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.agreement tower_agreement

section
variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

check_defeq criterion_display : (T.ops 0).D.ambient.tp ≟ (T.level 0).p

/-- A witness object for the display of the level 0 is the univalence criterion. -/
example (w : WitnessSemantics (T.level 0).p) : Bridge (T.ops 0) := ⟨w⟩

/-- The univalence criterion is a witness object for the display of the level 0. -/
example : WitnessSemantics (T.level 0).p := b.witnesses

/-- The univalence constant is interpreted at level 1 by the closed univalence term. -/
example : (T.interpretation b Expanded.name).ax Expanded.name 1 (by change 1 < 4; decide) =
    some (T.uaTerm b) :=
  rfl

/-- No other constant is interpreted. -/
example (c : Lean.Name) (l : ℕ) (hl : l < univMax + 1) (hc : c ≠ Expanded.name) :
    (T.interpretation b Expanded.name).ax c l hl = none :=
  dite_eq_right fun h ↦ hc h.1.symm

end

end SimplicialHoTTTest.FrontendSoundness

end
