/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge
import SimplicialHoTTTest.DefEq
import SimplicialHoTTTest.StandardAxioms

/-!
# The univalence signature and function extensionality over towers of Kan levels

Tests for the results of the bridge about the signature `Expanded.signature`, whose only axiom is
univalence for the elaborated `Identity.toEquiv₀₀`. The bridge proves them for any tower
`T : KanUniverseTower univMax` of Kan levels with a bridge `b` for the operations of its level 0:
soundness, agreement and the value of the univalence constant (`Bridge.GenericFrontend`), and
function extensionality (`Bridge.Funext`). For a family `D` of classifiers at the cutoffs `K` they
are taken at the tower `(K.kanUniverseTower D).truncate univMax`, for the direct presentation at the
direct classifiers, and without hypotheses at the tower `Direct.univTower` with the bridge
`Direct.univBridge` (`Bridge.Closed`).

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that two terms
are definitionally equal. Each `check_corollary` states the statement of a theorem for classifiers,
proved by the theorem for towers. The sections:

1. A family of classifiers: the structured interpretation, its soundness, and the values of the
   comparison and of the univalence constant.
2. A family of classifiers: function extensionality.
3. The direct presentation: its values are those for the direct classifiers, and its statements.
4. Any tower: the statements of the theorems for a variable tower, the values of the
   interpretation on the constants, and the uniqueness of the function extensionality term.
5. The closed instance: its structured sequence, and every result stated without hypotheses;
   `assert_no_hypotheses` (`SimplicialHoTTTest.DefEq`) checks that none has an argument or a
   universe parameter.
6. The axioms of the theorems stated here.
-/

open CategoryTheory ChosenTerminal SimplicialHoTT SimplicialHoTT.ClanPresentation
open SimplicialHoTT.PR178 Model
open SynthLean (univMax Expr)
open scoped SynthLean

noncomputable section

namespace SimplicialHoTTTest.PR178

universe v

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-! ## 1. A family of classifiers: the univalence signature -/

check_corollary length_ok_eq : Generic.length_ok K D :=
  towerSequence.length_ok ((K.kanUniverseTower D).truncate univMax)
check_defeq frontend_eq :
  towerSequence.frontend ((K.kanUniverseTower D).truncate univMax) b ≟ Generic.frontend K D b
check_defeq frontend_value :
  Generic.frontend K D b ≟
    StructuredUniverse.Interpretation.ofUnstructured (s := sequence K D univMax)
      (Expanded.interpretation K D b Expanded.name)
check_corollary frontend_wf_eq : Generic.frontend_wf K D b :=
  towerSequence.frontend_wf ((K.kanUniverseTower D).truncate univMax) b
check_corollary frontend_sound_eq : Generic.frontend_sound K D b :=
  towerSequence.frontend_sound ((K.kanUniverseTower D).truncate univMax) b
check_corollary frontend_type_eq : Generic.frontend_type K D b :=
  towerSequence.frontend_type ((K.kanUniverseTower D).truncate univMax) b
check_corollary frontend_term_eq : Generic.frontend_term K D b :=
  towerSequence.frontend_term ((K.kanUniverseTower D).truncate univMax) b
check_corollary empty_wf_eq : Generic.empty_wf K D b :=
  towerSequence.empty_wf ((K.kanUniverseTower D).truncate univMax) b

/-- The structured interpretation is well formed for the empty signature: the hypothesis of the
total structured interpreter for the comparison. -/
theorem empty_wf_fact :
    Fact ((Generic.frontend K D b).Wf (Generic.length_ok K D) (noAxioms Lean.Name)) :=
  ⟨Generic.empty_wf K D b⟩

/-- The structured interpretation is well formed for the univalence signature: the hypothesis of
the total structured interpreter for the univalence constant and for function extensionality. -/
theorem frontend_wf_fact :
    Fact ((Generic.frontend K D b).Wf (Generic.length_ok K D) Expanded.signature) :=
  ⟨Generic.frontend_wf K D b⟩

attribute [local instance] empty_wf_fact frontend_wf_fact

check_defeq comparisonValue_eq :
  towerSequence.comparisonValue ((K.kanUniverseTower D).truncate univMax) b ≟
    Generic.comparisonValue K D b
check_defeq comparisonValue_value :
  Generic.comparisonValue K D b ≟
    (Generic.frontend K D b).interpTm (slen := Generic.length_ok K D) (E := noAxioms Lean.Name)
      Expanded.raw_wf
check_corollary toEquiv_agreement_eq : Generic.toEquiv_agreement K D b :=
  towerSequence.toEquiv_agreement ((K.kanUniverseTower D).truncate univMax) b
check_defeq witnessValue_eq :
  towerSequence.witnessValue ((K.kanUniverseTower D).truncate univMax) b ≟
    Generic.witnessValue K D b
check_defeq witnessValue_value :
  Generic.witnessValue K D b ≟
    (Generic.frontend K D b).interpTm (slen := Generic.length_ok K D) (E := Expanded.signature)
      Expanded.witness_wf
check_corollary univalence_value_eq : Generic.univalence_value K D b :=
  towerSequence.univalence_value ((K.kanUniverseTower D).truncate univMax) b

/-! ## 2. A family of classifiers: function extensionality -/

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

check_defeq funextTypeValue_eq :
  towerSequence.funextTypeValue ((K.kanUniverseTower D).truncate univMax) b ≟
    Generic.funextTypeValue K D b
check_defeq funextTypeValue_value :
  Generic.funextTypeValue K D b ≟
    (Generic.frontend K D b).interpTy (slen := Generic.length_ok K D) (E := Expanded.signature)
      (Funext.funext_type_wf.of_axioms_le (SynthLean.Axioms.empty_le Expanded.signature))
check_corollary funextTypeValue_mem_eq : Generic.funextTypeValue_mem K D b :=
  towerSequence.funextTypeValue_mem ((K.kanUniverseTower D).truncate univMax) b
check_corollary funextType_agreement_eq : Generic.funextType_agreement K D b :=
  towerSequence.funextType_agreement ((K.kanUniverseTower D).truncate univMax) b
check_defeq funextOf_eq :
  towerSequence.funextOf ((K.kanUniverseTower D).truncate univMax) b ht ≟
    Generic.funextOf K D b ht
check_defeq funextOf_value :
  Generic.funextOf K D b ht ≟
    (Generic.frontend K D b).interpTm (slen := Generic.length_ok K D) ht
check_corollary funextOf_mem_eq : @Generic.funextOf_mem K D b :=
  @towerSequence.funextOf_mem ((K.kanUniverseTower D).truncate univMax) b
check_corollary funextOf_tp_eq : @Generic.funextOf_tp K D b :=
  @towerSequence.funextOf_tp ((K.kanUniverseTower D).truncate univMax) b
check_corollary funextOf_agreement_eq : @Generic.funextOf_agreement K D b :=
  @towerSequence.funextOf_agreement ((K.kanUniverseTower D).truncate univMax) b
check_defeq funext₀₀_eq :
  towerSequence.funext₀₀ ((K.kanUniverseTower D).truncate univMax) b ≟ Generic.funext₀₀ K D b
check_defeq funext₀₀_value :
  Generic.funext₀₀ K D b ≟ Generic.funextOf K D b Funext.derived_wf
check_corollary funext₀₀_mem_eq : Generic.funext₀₀_mem K D b :=
  towerSequence.funext₀₀_mem ((K.kanUniverseTower D).truncate univMax) b
check_corollary funext₀₀_tp_eq : Generic.funext₀₀_tp K D b :=
  towerSequence.funext₀₀_tp ((K.kanUniverseTower D).truncate univMax) b
check_corollary funext₀₀_agreement_eq : Generic.funext₀₀_agreement K D b :=
  towerSequence.funext₀₀_agreement ((K.kanUniverseTower D).truncate univMax) b

end

/-! ## 3. The direct presentation -/

section
variable (K : Cutoffs.{v}) {t : Expr Lean.Name}
  (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

check_defeq direct_frontend_eq :
  Generic.frontend K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≟ frontend K
check_defeq direct_comparisonValue_eq :
  Generic.comparisonValue K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≟
    comparisonValue K
check_defeq direct_witnessValue_eq :
  Generic.witnessValue K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≟
    witnessValue K
check_defeq direct_funextTypeValue_eq :
  Generic.funextTypeValue K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≟
    funextTypeValue K
check_defeq direct_funextOf_eq :
  Generic.funextOf K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ht ≟
    funextOf K ht
check_defeq direct_funext₀₀_eq :
  Generic.funext₀₀ K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≟ funext₀₀ K

/-- The structured and the unstructured interpreter agree on types. -/
example (Γ : (direct K univMax).CObj) (l : ℕ) (A : Expr Lean.Name) (hl : l < univMax + 1) :
    (frontend K).ofType Γ l A hl = (Direct.frontend K).ofType Γ l A hl :=
  frontend_type K Γ l A hl

/-- The function extensionality type: its value is its structured interpretation, and the
unstructured interpreter gives the same. -/
example : funextTypeValue K ∈
    (frontend K).ofType (direct K univMax).nilCObj 1 Funext.funextType (by change 1 < 4; decide) :=
  funextTypeValue_mem K
example : funextTypeValue K =
    Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  funextType_agreement K

/-- Any term derived with this type: its value is its structured interpretation, it lies over the
value of the type, and the unstructured interpreter gives the same. -/
example : funextOf K ht ∈
    (frontend K).ofTerm (direct K univMax).nilCObj 1 t (by change 1 < 4; decide) :=
  funextOf_mem K ht
example : funextOf K ht ≫ (Direct.classifiers K 1).model.tp = funextTypeValue K :=
  funextOf_tp K ht
example : funextOf K ht = (Direct.funextOf K ht).val := funextOf_agreement K ht

/-- The term that the syntax derives from the univalence constant. -/
example : funext₀₀ K ∈ (frontend K).ofTerm (direct K univMax).nilCObj 1 Funext.Derivation.value
    (by change 1 < 4; decide) :=
  funext₀₀_mem K
example : funext₀₀ K ≫ (Direct.classifiers K 1).model.tp = funextTypeValue K := funext₀₀_tp K
example : funext₀₀ K = (Direct.funext₀₀ K).val := funext₀₀_agreement K

end

/-! ## 4. Any tower -/

/-- The statement of `towerSequence.frontend_sound`, for a variable tower: its only hypothesis
besides the tower is the univalence criterion for the level 0. -/
theorem tower_frontend_sound (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    PR178.Sound (towerSequence.frontend T b) Expanded.signature :=
  towerSequence.frontend_sound T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.frontend_sound tower_frontend_sound

/-- The statement of `towerSequence.toEquiv_agreement`, for a variable tower: the elaborated
`Identity.toEquiv₀₀` has the value of the comparison defined by identity elimination. -/
theorem tower_toEquiv_agreement (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    towerSequence.comparisonValue T b = KanUniverseTower.Univalence.closedComparison T b :=
  towerSequence.toEquiv_agreement T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.toEquiv_agreement tower_toEquiv_agreement

/-- The statement of `towerSequence.univalence_value`, for a variable tower: the univalence constant
has the value `T.uaTerm b`. -/
theorem tower_univalence_value (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    towerSequence.witnessValue T b = T.uaTerm b :=
  towerSequence.univalence_value T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.univalence_value tower_univalence_value

/-- The statement of `towerSequence.funext₀₀_mem`, for a variable tower: `towerSequence.funext₀₀` is
the structured interpretation of the term derived from univalence, in the empty context. -/
theorem tower_funext₀₀_mem (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    towerSequence.funext₀₀ T b ∈ (towerSequence.frontend T b).ofTerm (towerSequence T).nilCObj 1
      Funext.Derivation.value (by change 1 < 4; decide) :=
  towerSequence.funext₀₀_mem T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.funext₀₀_mem tower_funext₀₀_mem

/-- The statement of `towerSequence.funext₀₀_tp`, for a variable tower: `towerSequence.funext₀₀`
lies over the interpreted function extensionality type. -/
theorem tower_funext₀₀_tp (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    towerSequence.funext₀₀ T b ≫ (T.level 1).model.tp = towerSequence.funextTypeValue T b :=
  towerSequence.funext₀₀_tp T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.funext₀₀_tp tower_funext₀₀_tp

/-- The statement of `towerSequence.funext₀₀_agreement`, for a variable tower: the two interpreters
give function extensionality the same value. -/
theorem tower_funext₀₀_agreement (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    towerSequence.funext₀₀ T b = (T.funext b).val :=
  towerSequence.funext₀₀_agreement T b

/-- info: same type -/
#guard_msgs in
#same_type towerSequence.funext₀₀_agreement tower_funext₀₀_agreement

section
variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))
  {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

/-- The two interpreters agree on types and on terms. -/
example (Γ : (towerSequence T).CObj) (l : ℕ) (A : Expr Lean.Name) (hl : l < univMax + 1) :
    (towerSequence.frontend T b).ofType Γ l A hl =
      (T.interpretation b Expanded.name).ofType Γ l A hl :=
  towerSequence.frontend_type T b Γ l A hl
example (Γ : (towerSequence T).CObj) (l : ℕ) (u : Expr Lean.Name) (hl : l < univMax + 1) :
    (towerSequence.frontend T b).ofTerm Γ l u hl =
      (T.interpretation b Expanded.name).ofTerm Γ l u hl :=
  towerSequence.frontend_term T b Γ l u hl

/-- The function extensionality type: its value is its structured interpretation, and the
unstructured interpreter gives the same. -/
example : towerSequence.funextTypeValue T b ∈
    (towerSequence.frontend T b).ofType (towerSequence T).nilCObj 1 Funext.funextType
      (by change 1 < 4; decide) :=
  towerSequence.funextTypeValue_mem T b
example : towerSequence.funextTypeValue T b = KanUniverseTower.Funext.interpretedType T b :=
  towerSequence.funextType_agreement T b

/-- Any term derived with this type: its value is its structured interpretation, it lies over the
value of the type, and the unstructured interpreter gives the same. -/
example : towerSequence.funextOf T b ht ∈
    (towerSequence.frontend T b).ofTerm (towerSequence T).nilCObj 1 t (by change 1 < 4; decide) :=
  towerSequence.funextOf_mem T b ht
example : towerSequence.funextOf T b ht ≫ (T.level 1).model.tp =
    towerSequence.funextTypeValue T b :=
  towerSequence.funextOf_tp T b ht
example : towerSequence.funextOf T b ht = (KanUniverseTower.Funext.interpret T b ht).val :=
  towerSequence.funextOf_agreement T b ht

end

section
variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

/-- The univalence constant is interpreted at level 1 by the closed univalence term. -/
example : (towerSequence.frontend T b).ax Expanded.name 1 (by change 1 < 4; decide) =
    some (T.uaTerm b) :=
  rfl

/-- No other constant is interpreted. -/
example (c : Lean.Name) (l : ℕ) (hl : l < univMax + 1) (hc : c ≠ Expanded.name) :
    (towerSequence.frontend T b).ax c l hl = none :=
  dite_eq_right fun h ↦ hc h.1.symm

/-- The structured interpreter is a partial function, so `towerSequence.funext₀₀ T b` is its only
value on the term derived from univalence. -/
example (t : 𝟭_ Kan.{v} ⟶ (T.level 1).model.Tm)
    (ht : t ∈ (towerSequence.frontend T b).ofTerm (towerSequence T).nilCObj 1
      Funext.Derivation.value (by change 1 < 4; decide)) :
    t = towerSequence.funext₀₀ T b :=
  Part.mem_unique ht (towerSequence.funext₀₀_mem T b)

/-- The type of `towerSequence.funext₀₀ T b` is the structured interpretation of the function
extensionality type. -/
example :
    towerSequence.funext₀₀ T b ≫ (T.level 1).model.tp ∈
      (towerSequence.frontend T b).ofType (towerSequence T).nilCObj 1 Funext.funextType
        (by change 1 < 4; decide) := by
  rw [towerSequence.funext₀₀_tp T b]
  exact towerSequence.funextTypeValue_mem T b

end

/-! ## 5. The closed instance

`Direct.univTower` has the direct classifiers at the inaccessible cardinals `Cardinal.univ.{i, 4}`,
i < 4, as its levels. No statement of this section has a hypothesis. -/

example : StructuredUniverse.UHomSeq KanDisplay.{4} := towerSequence Direct.univTower
example : (towerSequence Direct.univTower).length = 3 := rfl
example : (towerSequence Direct.univTower).PiSeq := inferInstance
example : (towerSequence Direct.univTower).SigSeq := inferInstance
example : (towerSequence Direct.univTower).IdSeq := inferInstance

check_defeq univ_level_zero :
  (towerSequence Direct.univTower).objs 0 (by decide) ≟
    level (Direct.classifier Cardinal.univ.{0, 4} Cardinal.IsInaccessible.univ)
check_defeq univ_level_one :
  (towerSequence Direct.univTower).objs 1 (by decide) ≟
    level (Direct.classifier Cardinal.univ.{1, 4} Cardinal.IsInaccessible.univ)
check_defeq univ_level_two :
  (towerSequence Direct.univTower).objs 2 (by decide) ≟
    level (Direct.classifier Cardinal.univ.{2, 4} Cardinal.IsInaccessible.univ)
check_defeq univ_level_three :
  (towerSequence Direct.univTower).objs 3 (by decide) ≟
    level (Direct.classifier Cardinal.univ.{3, 4} Cardinal.IsInaccessible.univ)

example (χ : Type*) :
    PR178.Sound (StructuredUniverse.Interpretation.empty χ (towerSequence Direct.univTower))
      (noAxioms χ) :=
  univ_core_sound χ

example : StructuredUniverse.Interpretation Lean.Name (towerSequence Direct.univTower) :=
  univFrontend

example : PR178.Sound univFrontend Expanded.signature := univ_frontend_sound

example : univFrontend.ax Expanded.name 1 (by decide) =
    some (Direct.univTower.uaTerm Direct.univBridge) :=
  rfl

example : towerSequence.comparisonValue Direct.univTower Direct.univBridge =
    KanUniverseTower.Univalence.closedComparison Direct.univTower Direct.univBridge :=
  univ_toEquiv_agreement

example : towerSequence.witnessValue Direct.univTower Direct.univBridge =
    Direct.univTower.uaTerm Direct.univBridge :=
  univ_univalence_value

example : 𝟭_ Kan.{4} ⟶ (Direct.univTower.level 1).model.Tm := univFunext₀₀

example : univFunext₀₀ ∈ univFrontend.ofTerm (towerSequence Direct.univTower).nilCObj 1
    Funext.Derivation.value (by change 1 < 4; decide) :=
  univFunext₀₀_mem

example : univFunext₀₀ ≫ (Direct.univTower.level 1).model.tp =
    towerSequence.funextTypeValue Direct.univTower Direct.univBridge :=
  univFunext₀₀_tp

example : univFunext₀₀ = (Direct.univTower.funext Direct.univBridge).val :=
  univFunext₀₀_agreement

-- The values are those of the unstructured interpreter in `Direct.Closed`.
example : univFunext₀₀ = Direct.univFunext₀₀.val := univFunext₀₀_agreement
example : towerSequence.witnessValue Direct.univTower Direct.univBridge = Direct.univUaTerm :=
  univ_univalence_value

-- The exception is `univ_core_sound`, whose argument is the type of constants.
assert_no_hypotheses
  univFrontend univ_frontend_sound univ_toEquiv_agreement univ_univalence_value univFunext₀₀
  univFunext₀₀_mem univFunext₀₀_tp univFunext₀₀_agreement

/-! ## 6. Axioms -/

assert_standard_axioms
  length_ok_eq frontend_eq frontend_value frontend_wf_eq frontend_sound_eq frontend_type_eq
  frontend_term_eq empty_wf_eq empty_wf_fact frontend_wf_fact comparisonValue_eq
  comparisonValue_value toEquiv_agreement_eq witnessValue_eq witnessValue_value univalence_value_eq
  funextTypeValue_eq funextTypeValue_value funextTypeValue_mem_eq funextType_agreement_eq
  funextOf_eq funextOf_value funextOf_mem_eq funextOf_tp_eq funextOf_agreement_eq
  funext₀₀_eq funext₀₀_value funext₀₀_mem_eq funext₀₀_tp_eq funext₀₀_agreement_eq
  direct_frontend_eq direct_comparisonValue_eq direct_witnessValue_eq direct_funextTypeValue_eq
  direct_funextOf_eq direct_funext₀₀_eq
  tower_frontend_sound tower_toEquiv_agreement tower_univalence_value
  tower_funext₀₀_mem tower_funext₀₀_tp tower_funext₀₀_agreement
  univ_level_zero univ_level_one univ_level_two univ_level_three

end SimplicialHoTTTest.PR178

end
