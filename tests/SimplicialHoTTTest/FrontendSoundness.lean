/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# Soundness for the frontend comparison and function extensionality over towers of levels

Tests for the interpretation of the elaborated value of `Identity.toEquiv₀₀`, of univalence for
it and of function extensionality derived from univalence, in the modules `PathArgument`,
`PathInputs`, `PathEvaluation`, `AbstractPath`, `AppliedAgreement`, `InterpretedFrontend`,
`FrontendUnivalence`, `SimplicialAgreement`, `InterpretFunext` and `ModelFunext` of
`SimplicialHoTT.Interpretation`. The construction of `PathArgument` is made for any pair of Kan
levels (`KanLevelPair.pathArgument`), and those of the other modules for any tower
`T : KanUniverseTower univMax` of Kan levels (`KanUniverseTower.interpretation`,
`KanUniverseTower.frontend_sound`, `KanUniverseTower.funext`, …). The library states the first for
a pair of classifiers `L` at `L.toKanLevelPair`, and the others for a sequence of cutoffs `K` with
classifiers `D` at the tower `(K.kanUniverseTower D).truncate univMax`.

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that two
terms are definitionally equal. Each `check_corollary` states the statement of a theorem of the
library, proved by the theorem for a pair of levels or for a tower at the instance. The sections:

1. Two classifiers `L : Levels`: the bound identity proof as a path of lower codes.
2. The predicate `Expanded.Inputs`: it is equivalent to the predicate for the tower, and the
   results about it are those for the tower.
3. The evaluation of the normal form under its three binders.
4. The interpretation of univalence for an expression, and its soundness.
5. The elaborated value of `Identity.toEquiv₀₀`: agreement and soundness.
6. The interpreted comparison at a pair of codes, and the value of the univalence constant.
7. Function extensionality derived from univalence.
8. Any tower: the statements of the main theorems for a variable tower, the values of the
   interpretation and of the function extensionality term, and the univalence criterion as a
   witness object for the display of level 0.
-/

open CategoryTheory SimplicialHoTT SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open ChosenTerminal
open SynthLean (univMax Expr)
open scoped SynthLean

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

/-! ## 6. The interpreted comparison at a pair of codes, and the univalence constant -/

section
variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The interpretation of the univalence constant is well formed for its signature: the hypothesis
of HoTTLean's total interpreter. -/
theorem interpretation_wf :
    Fact ((Expanded.interpretation K D b Expanded.name).Wf (K.length_ok D) Expanded.signature) :=
  ⟨Expanded.wf K D b Expanded.name Expanded.raw _ (Expanded.raw_mem K D _ b)⟩

attribute [local instance] interpretation_wf

check_corollary interpret_tp : Expanded.interpret_tp K D :=
  KanUniverseTower.Expanded.interpret_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary agreement_at : @Expanded.agreement_at K D :=
  @KanUniverseTower.Expanded.agreement_at ((K.kanUniverseTower D).truncate univMax)
check_defeq witnessValue :
  KanUniverseTower.Expanded.witnessValue ((K.kanUniverseTower D).truncate univMax) b ≟
    Expanded.witnessValue K D b
check_defeq witnessValue_value :
  Expanded.witnessValue K D b ≟
    (Expanded.interpretation K D b Expanded.name).interpTm (slen := K.length_ok D)
      (E := Expanded.signature) Expanded.witness_wf
check_corollary witness_eq : Expanded.witness_eq K D :=
  ((K.kanUniverseTower D).truncate univMax).witness_eq

/-! ## 7. Function extensionality derived from univalence -/

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

check_defeq interpretedType :
  KanUniverseTower.Funext.interpretedType ((K.kanUniverseTower D).truncate univMax) b ≟
    Funext.interpretedType K D b
check_defeq interpretedType_value :
  Funext.interpretedType K D b ≟
    (Expanded.interpretation K D b Expanded.name).interpTy (slen := K.length_ok D)
      (E := Expanded.signature)
      (Funext.funext_type_wf.of_axioms_le (SynthLean.Axioms.empty_le Expanded.signature))
check_corollary interpretedType_mem : Funext.interpretedType_mem K D :=
  KanUniverseTower.Funext.interpretedType_mem ((K.kanUniverseTower D).truncate univMax)
check_defeq interpret :
  KanUniverseTower.Funext.interpret ((K.kanUniverseTower D).truncate univMax) b ht ≟
    Funext.interpret K D b ht
check_defeq interpret_value :
  (Funext.interpret K D b ht).val ≟
    (Expanded.interpretation K D b Expanded.name).interpTm (slen := K.length_ok D) ht
check_corollary interpret_mem : @Funext.interpret_mem K D :=
  @KanUniverseTower.Funext.interpret_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary funext_interpret_tp : @Funext.interpret_tp K D :=
  @KanUniverseTower.Funext.interpret_tp ((K.kanUniverseTower D).truncate univMax)
check_defeq derived :
  ((K.kanUniverseTower D).truncate univMax).funext b ≟ Funext.derived K D b
check_defeq derived_value : Funext.derived K D b ≟ Funext.interpret K D b Funext.derived_wf
check_corollary derived_tp : Funext.derived_tp K D :=
  ((K.kanUniverseTower D).truncate univMax).funext_tp

end

check_defeq funext₀₀ :
  ((K.kanUniverseTower (Direct.classifiers K)).truncate univMax).funext
      (Direct.bridgeAt (K.inaccessible 0)) ≟
    Direct.funext₀₀ K
check_corollary funext₀₀_mem : Direct.funext₀₀_mem K :=
  ((K.kanUniverseTower (Direct.classifiers K)).truncate univMax).funext_mem
    (Direct.bridgeAt (K.inaccessible 0))

/-! ## 8. Any tower -/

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

/-- The statement of `KanUniverseTower.witness_eq`, for a variable tower: the univalence constant
has the value `T.uaTerm b`. -/
theorem tower_witness_eq (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    KanUniverseTower.Expanded.witnessValue T b = T.uaTerm b :=
  T.witness_eq b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.witness_eq tower_witness_eq

/-- The type of `KanUniverseTower.funext`, for a variable tower: a closed term of level 1 of the
interpreted function extensionality type, with no hypothesis besides the tower and the univalence
criterion for the level 0. -/
def towerFunext (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.level 1).Tm (KanUniverseTower.Funext.interpretedType T b) :=
  T.funext b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.funext towerFunext

/-- The statement of `KanUniverseTower.funext_mem`, for a variable tower: the value of `T.funext b`
is HoTTLean's interpretation of the term derived from univalence, in the empty context. -/
theorem tower_funext_mem (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.funext b).val ∈ (T.interpretation b Expanded.name).ofTerm T.toUHomSeq.nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen T.length_ok) :=
  T.funext_mem b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.funext_mem tower_funext_mem

/-- The statement of `KanUniverseTower.funext_tp`, for a variable tower: the value of `T.funext b`
lies over the interpreted function extensionality type. -/
theorem tower_funext_tp (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    (T.funext b).val ≫ (T.level 1).model.tp = KanUniverseTower.Funext.interpretedType T b :=
  T.funext_tp b

/-- info: same type -/
#guard_msgs in
#same_type KanUniverseTower.funext_tp tower_funext_tp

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

/-- The signature has no constant for function extensionality: its only constant is univalence. -/
example (c : Lean.Name) (hc : c ≠ Expanded.name) : Expanded.signature c = none :=
  ite_eq_right fun h ↦ hc h.symm

check_defeq funext_value :
  T.funext b ≟ KanUniverseTower.Funext.interpret T b Funext.derived_wf

/-- HoTTLean's interpreter is a partial function, so `T.funext b` is its only value on the term
derived from univalence. -/
example (t : 𝟭_ Kan.{v} ⟶ (T.level 1).model.Tm)
    (ht : t ∈ (T.interpretation b Expanded.name).ofTerm T.toUHomSeq.nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen T.length_ok)) :
    t = (T.funext b).val :=
  Part.mem_unique ht (T.funext_mem b)

/-- The type of `T.funext b` is HoTTLean's interpretation of the function extensionality type. -/
example :
    (T.funext b).val ≫ (T.level 1).model.tp ∈
      (T.interpretation b Expanded.name).ofType T.toUHomSeq.nilCObj 1 Funext.funextType
        (Funext.derived_wf.wf_tp.lt_slen T.length_ok) := by
  rw [T.funext_tp b]
  exact KanUniverseTower.Funext.interpretedType_mem T b

end

end SimplicialHoTTTest.FrontendSoundness

namespace SimplicialHoTT.KanUniverseTower

/-- `KanUniverseTower.funext` is protected: inside the namespace, `funext` is Lean's function
extensionality. -/
example {α : Type*} {β : α → Type*} {f g : ∀ a, β a} (h : ∀ a, f a = g a) : f = g :=
  funext h

end SimplicialHoTT.KanUniverseTower

end
