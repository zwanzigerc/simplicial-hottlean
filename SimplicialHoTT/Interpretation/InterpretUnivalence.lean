/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.CodeVariables
import SimplicialHoTT.Interpretation.LowerEquiv

/-!
# Interpreting the expanded univalence statement

The signature `theory` of `UnivalenceSyntax` has two constants: a comparison `comparison` of type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)`, and a witness `witness` whose type states that
`comparison A B` has a left and a right inverse for all codes `A` and `B`. Both equivalence
predicates, in the type of equivalences and in the statement, are expanded into the ordinary type
formers, so HoTTLean's interpreter evaluates them itself.

Let `T` be a tower of Kan levels of length `univMax`, with a bridge `b` for the operations of its
level 0. This module interprets the comparison symbol by the two J applications of the tower,
namely by the J-defined comparison `KanLevelPair.comparisonTerm` of its lower pair closed over
both codes (`closedComparison`), and the witness by the closed univalence term
`KanUniverseTower.uaTerm`. Both terms have the interpreted types, so the interpretation is well
formed and sound (`wf`, `sound`). HoTTLean's total term interpreter, run on the typing derivation
of the witness, returns the closed univalence term (`evaluated_eq`), which decodes at every pair
of lower codes to the mixed-level univalence section `KanLevelPair.univalenceTerm`
(`evaluated_apply`).

The declarations in the namespace `KanUniverseTower.Univalence` are stated for any tower `T`.
Those in the namespace `Univalence` are stated for the simplicial tower of a sequence of cutoffs
`K` with classifiers `D`, with `Levels.comparisonTerm` and `Cutoffs.uaTerm`; they are those for
the tower `(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `KanUniverseTower.Univalence.arrowCode`: the family of function types
  `Id(A, B) → (El A ≃ El B)` over pairs of lower codes.
* `KanUniverseTower.Univalence.closedComparison`: the closed J-defined comparison.
* `KanUniverseTower.Univalence.interpretation`: the interpretation of the two constants.
* `KanUniverseTower.Univalence.evaluated`: HoTTLean's interpreter applied to the typing derivation
  of the witness.
* `Univalence.arrowCode`, `Univalence.closedComparison`, `Univalence.interpretation`,
  `Univalence.evaluated`: the same for `Cutoffs`.

## Main results

* `KanUniverseTower.Univalence.wf`, `KanUniverseTower.Univalence.sound`: the interpretation is
  well formed and sound for `theory`.
* `KanUniverseTower.Univalence.evaluated_eq`, `KanUniverseTower.Univalence.evaluated_apply`: the
  interpreted witness is the closed univalence term, and it decodes to the univalence section at
  every pair of lower codes.
* `KanUniverseTower.Univalence.eta_mem`: the closed univalence term also interprets the
  η-expansion of the witness.
* `Univalence.wf`, `Univalence.sound`, `Univalence.evaluated_eq`, `Univalence.evaluated_apply`,
  `Univalence.eta_mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanUniverseTower.Univalence
open SimplicialHoTT.Univalence (Symbol source target functionType comparisonType comparison
  applied claim univalenceType witness theory witness_wf witnessAtPair expansion eta)
universe v

variable (T : KanUniverseTower.{v} univMax)
    (I : Model.UnstructuredUniverse.Interpretation Symbol T.toUHomSeq)
    (b : Bridge (T.ops 0))

local notation "S" => T.toUHomSeq
local notation "L" => T.lowerPair
local notation "E" => T.embedding
local notation "h₃" => T.length_ok
local notation "Γ₂" => FamilySyntax.pairCtx T.toUHomSeq T.length_ok
local notation "ρ" => KanLevelPair.readPair T.lowerPair T.embedding

/-- The lower type of equivalences between two lower codes, reindexed along `readPair`, is the
type of equivalences between the two components of `readPair`. -/
theorem target_eq :
    (ρ) ≫ (L).targetCode (E) = ((L).operations (E)).equivCode
      ((ρ) ≫ (T.level 0).first) ((ρ) ≫ (T.level 0).second) :=
  (((L).operations (E)).equivCode_subst (L).low.first (L).low.second (ρ)).symm

/-- The lower type of equivalences between two lower codes, reindexed along `readPair`, interprets
`target`. -/
theorem target_mem :
    (ρ) ≫ (L).targetCode (E) ∈ I.ofType (Γ₂) 0 target (by change 0 < 4; decide) := by
  rw [target_eq]
  exact LowerEquiv.mem T I (Γ := Γ₂) (a := (ρ) ≫ (T.level 0).first)
    (b := (ρ) ≫ (T.level 0).second) (first_el T I) (second_el T I)

/-- The family over pairs of lower codes `(A, B)` of mixed-level function types from the upper
identity type of `A` and `B` to the lower type `El A ≃ El B` of equivalences: the type of the
J-defined comparison `KanLevelPair.comparisonTerm`. -/
abbrev arrowCode := (L).arrow ((L).sourceCode (E)) ((L).targetCode (E))

/-- The family of function types `arrowCode`, reindexed along `readPair`, interprets
`functionType`. -/
theorem function_mem :
    (ρ) ≫ arrowCode T ∈ I.ofType (Γ₂) 1 functionType (by change 1 < 4; decide) := by
  have eq := (L).high.arr_subst (L).low (L).down ((L).sourceCode (E)) ((L).targetCode (E)) (ρ)
  unfold arrowCode KanLevelPair.arrow
  rw [← eq]
  exact MixedPredicate.arrow_mem T I (Γ := Γ₂) (source_mem T I) (target_mem T I)

/-- The closed comparison: the J-defined comparison `KanLevelPair.comparisonTerm` abstracted over
both lower codes, a closed level-1 term of the closed type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)` formed from `arrowCode` (`closedComparison_tp`). -/
def closedComparison : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  ((L).closeTerm (E) (arrowCode T) ((L).comparisonTerm (E) b)).val

/-- The closed comparison has the closed type formed from `arrowCode`. -/
theorem closedComparison_tp :
    closedComparison T b ≫ (T.level 1).model.tp = (L).closeType (E) (arrowCode T) :=
  ((L).closeTerm (E) (arrowCode T) ((L).comparisonTerm (E) b)).property

/-- The interpretation of the two constants of `theory` in the tower, both at level 1:
`Symbol.comparison` by `closedComparison` and `Symbol.univalence` by the closed univalence term
`KanUniverseTower.uaTerm`. -/
def interpretation : Model.UnstructuredUniverse.Interpretation Symbol (S) :=
  ((Model.UnstructuredUniverse.Interpretation.empty Symbol (S)).snoc .comparison 1
    (by change 1 < 3; decide) (closedComparison T b)).snoc .univalence 1
    (by change 1 < 3; decide) (T.uaTerm b)

local notation "J" => interpretation T b

/-- The closed comparison interprets the constant `comparison`. -/
theorem comparison_mem : closedComparison T b ∈
    (J).ofTerm (S).nilCObj 1 comparison (by change 1 < 4; decide) := by
  refine (J).mem_ofTerm_ax.mpr ⟨closedComparison T b, rfl, ?_⟩
  rw [show isTerminal.from (S).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

/-- At the two code variables, the J-defined comparison interprets the comparison applied to
them. -/
theorem applied_mem : (ρ) ≫ ((L).comparisonTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 applied (by change 1 < 4; decide) := by
  exact Binder.openPair_mem (S) h₃ (J) (C := functionType) (f := comparison)
    (c := (ρ) ≫ arrowCode T) (function_mem T (J)) ((ρ) ≫ ((L).comparisonTerm (E) b).val)
    ((Category.assoc ..).trans (congrArg (fun x => (ρ) ≫ x) ((L).comparisonTerm (E) b).property))
    (comparison_mem T b)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The type `uaBody` of bi-inverse data for the J-defined comparison interprets `claim`. -/
theorem claim_mem : T.uaBody b ∈
    (J).ofType (Γ₂) 1 claim (by change 1 < 4; decide) := by
  unfold KanUniverseTower.uaBody KanLevelPair.univalenceBody
  rw [← KanLevelPair.isEquivCode_subst]
  exact MixedPredicate.mem T (J) (Γ := Γ₂) (A := source) (B := target) (f := applied)
    (a := (ρ) ≫ (L).sourceCode (E)) (b := (ρ) ≫ (L).targetCode (E))
    ((L).forward.reindex (ρ) (p := ((L).sourceCode (E), (L).targetCode (E)))
      ((L).comparisonTerm (E) b)) (source_mem T (J)) (target_mem T (J)) (applied_mem T b)

/-- The closed type formed from `arrowCode` interprets `comparisonType`. -/
theorem comparisonType_mem : (L).closeType (E) (arrowCode T) ∈
    I.ofType (S).nilCObj 1 comparisonType (by change 1 < 4; decide) :=
  Binder.close_mem (S) h₃ I (C := functionType) (c := (ρ) ≫ arrowCode T)
    (function_mem T I)

/-- The closed univalence type interprets `univalenceType`. -/
theorem univalenceType_mem : (L).closedUnivalenceType (E) b ∈
    (J).ofType (S).nilCObj 1 univalenceType (by change 1 < 4; decide) :=
  Binder.close_mem (S) h₃ (J) (C := claim) (c := T.uaBody b) (claim_mem T b)

/-- The interpretation of the two constants is well formed for `theory`. -/
theorem wf : (J).Wf h₃ theory where
  ax {c Al} eq := by
    cases c <;> cases eq
    · exact ⟨closedComparison T b, rfl, _, comparisonType_mem T (J), closedComparison_tp T b⟩
    · exact ⟨T.uaTerm b, rfl, _, univalenceType_mem T b, T.uaTerm_tp b⟩

/-- The interpretation of the two constants is sound for `theory`. -/
theorem sound : Sound (J) theory :=
  sound_of_wf _ _ (wf T b)

/-- The closed univalence term interprets the constant `witness`. -/
theorem witness_mem : T.uaTerm b ∈
    (J).ofTerm (S).nilCObj 1 witness (by change 1 < 4; decide) := by
  refine (J).mem_ofTerm_ax.mpr ⟨T.uaTerm b, rfl, ?_⟩
  rw [show isTerminal.from (S).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

/-- At the two code variables, the univalence section `KanLevelPair.univalenceTerm` interprets the
witness applied to them (`witnessAtPair`). -/
theorem witnessAtPair_mem : (ρ) ≫ ((L).univalenceTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 witnessAtPair (by change 1 < 4; decide) := by
  exact Binder.openPair_mem (S) h₃ (J) (C := claim) (f := witness)
    (c := T.uaBody b) (claim_mem T b) ((ρ) ≫ ((L).univalenceTerm (E) b).val)
    ((Category.assoc ..).trans (congrArg (fun x => (ρ) ≫ x) ((L).univalenceTerm (E) b).property))
    (witness_mem T b)

/-- HoTTLean's total term interpreter applied to the typing derivation `witness_wf` of the
witness. -/
def evaluated : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  letI : Fact ((J).Wf h₃ theory) := ⟨wf T b⟩
  Model.UnstructuredUniverse.Interpretation.interpTm (I := J) (slen := h₃) witness_wf

/-- The interpreted witness is the closed univalence term. -/
theorem evaluated_eq : evaluated T b = T.uaTerm b := by
  have : Fact ((J).Wf h₃ theory) := ⟨wf T b⟩
  exact Part.mem_unique
    (Model.UnstructuredUniverse.Interpretation.interpTm_mem (I := J) (slen := h₃) witness_wf)
    (witness_mem T b)

/-- The interpreted witness has the closed univalence type. -/
theorem evaluated_tp :
    evaluated T b ≫ (T.level 1).model.tp =
      T.lowerPair.closedUnivalenceType T.embedding b := by
  rw [evaluated_eq]
  exact T.uaTerm_tp b

/-- Evaluating the constant, opening both binders and substituting any pair
of lower codes gives exactly the mixed univalence section at those codes. -/
theorem evaluated_apply {Γ : Kan.{v}} (σ : Γ ⟶ (T.level 0).pairs) :
    T.lowerPair.instantiatePair T.embedding σ ≫
      (T.lowerPair.openTerm T.embedding
        (T.lowerPair.univalenceBody T.embedding b)
        ⟨evaluated T b, evaluated_tp T b⟩).val =
      σ ≫ (T.lowerPair.univalenceTerm T.embedding b).val := by
  have eq : (⟨evaluated T b, evaluated_tp T b⟩ :
      T.lowerPair.high.Tm (T.lowerPair.closedUnivalenceType T.embedding b)) =
      ⟨T.uaTerm b, T.uaTerm_tp b⟩ := Subtype.ext (evaluated_eq T b)
  erw [eq]
  exact T.lowerPair.closedUnivalence_apply T.embedding b σ

/-- The closed univalence term also interprets the η-expansion `expansion` of the witness, by
soundness for the judgmental equality `eta`. -/
theorem eta_mem : T.uaTerm b ∈
    (J).ofTerm (S).nilCObj 1 expansion (by change 1 < 4; decide) := by
  have ⟨Γ, hΓ, _, _, _, t, ht, ht', _⟩ := (sound T b).2.2.2.2 eta
  have eq : Γ = (S).nilCObj := Part.mem_some_iff.mp hΓ
  subst Γ
  have e := Part.mem_unique ht (witness_mem T b)
  subst t
  exact ht'

end SimplicialHoTT.KanUniverseTower.Univalence

namespace SimplicialHoTT.Univalence
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (I : Model.UnstructuredUniverse.Interpretation Symbol (K.seq D))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "h₃" => K.length_ok D
local notation "Γ₂" => FamilySyntax.pairCtx (K.seq D) (K.length_ok D)
local notation "ρ" => Levels.readPair (K.lowerPair D) (K.embedding D)

theorem target_eq :
    (ρ) ≫ (L).targetCode (E) = ((L).operations (E)).equivCode
      ((ρ) ≫ (D 0).first) ((ρ) ≫ (D 0).second) :=
  KanUniverseTower.Univalence.target_eq ((K.kanUniverseTower D).truncate univMax)

theorem target_mem :
    (ρ) ≫ (L).targetCode (E) ∈ I.ofType (Γ₂) 0 target (by change 0 < 4; decide) :=
  KanUniverseTower.Univalence.target_mem ((K.kanUniverseTower D).truncate univMax) I

/-- The family over pairs of lower codes `(A, B)` of mixed-level function types from the upper
identity type of `A` and `B` to the lower type `El A ≃ El B` of equivalences: the type of the
J-defined comparison `Levels.comparisonTerm`. -/
abbrev arrowCode := (L).arrow ((L).sourceCode (E)) ((L).targetCode (E))

theorem function_mem :
    (ρ) ≫ arrowCode K D ∈ I.ofType (Γ₂) 1 functionType (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.function_mem ((K.kanUniverseTower D).truncate univMax) I

/-- The closed comparison: the J-defined comparison `Levels.comparisonTerm` abstracted over both
lower codes, a closed level-1 term of the closed type `Π (A B : U₀), Id(A, B) → (El A ≃ El B)`
formed from `arrowCode` (`closedComparison_tp`). -/
def closedComparison : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  KanUniverseTower.Univalence.closedComparison ((K.kanUniverseTower D).truncate univMax) b

theorem closedComparison_tp :
    closedComparison K D b ≫ (D 1).model.tp = (L).closeType (E) (arrowCode K D) :=
  KanUniverseTower.Univalence.closedComparison_tp ((K.kanUniverseTower D).truncate univMax) b

/-- The interpretation of the two constants of `theory` in the simplicial tower, both at level 1:
`Symbol.comparison` by `closedComparison` and `Symbol.univalence` by the closed univalence term
`Cutoffs.uaTerm`. -/
def interpretation : Model.UnstructuredUniverse.Interpretation Symbol (S) :=
  KanUniverseTower.Univalence.interpretation ((K.kanUniverseTower D).truncate univMax) b

local notation "J" => interpretation K D b

theorem comparison_mem : closedComparison K D b ∈
    (J).ofTerm (S).nilCObj 1 comparison (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.comparison_mem ((K.kanUniverseTower D).truncate univMax) b

theorem applied_mem : (ρ) ≫ ((L).comparisonTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 applied (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.applied_mem ((K.kanUniverseTower D).truncate univMax) b

theorem claim_mem : K.uaBody D b ∈
    (J).ofType (Γ₂) 1 claim (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.claim_mem ((K.kanUniverseTower D).truncate univMax) b

theorem comparisonType_mem : (L).closeType (E) (arrowCode K D) ∈
    I.ofType (S).nilCObj 1 comparisonType (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.comparisonType_mem ((K.kanUniverseTower D).truncate univMax) I

theorem univalenceType_mem : (L).closedUnivalenceType (E) b ∈
    (J).ofType (S).nilCObj 1 univalenceType (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.univalenceType_mem ((K.kanUniverseTower D).truncate univMax) b

theorem wf : (J).Wf h₃ theory :=
  KanUniverseTower.Univalence.wf ((K.kanUniverseTower D).truncate univMax) b

theorem sound : Sound (J) theory :=
  KanUniverseTower.Univalence.sound ((K.kanUniverseTower D).truncate univMax) b

theorem witness_mem : K.uaTerm D b ∈
    (J).ofTerm (S).nilCObj 1 witness (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.witness_mem ((K.kanUniverseTower D).truncate univMax) b

/-- At the two code variables, the univalence section `Levels.univalenceTerm` interprets the
witness applied to them (`witnessAtPair`). -/
theorem witnessAtPair_mem : (ρ) ≫ ((L).univalenceTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 witnessAtPair (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.witnessAtPair_mem ((K.kanUniverseTower D).truncate univMax) b

/-- HoTTLean's total term interpreter applied to the typing derivation `witness_wf` of the
witness. -/
def evaluated : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  KanUniverseTower.Univalence.evaluated ((K.kanUniverseTower D).truncate univMax) b

theorem evaluated_eq : evaluated K D b = K.uaTerm D b :=
  KanUniverseTower.Univalence.evaluated_eq ((K.kanUniverseTower D).truncate univMax) b

theorem evaluated_tp :
    evaluated K D b ≫ (D 1).model.tp =
      (K.lowerPair D).closedUnivalenceType (K.embedding D) b :=
  KanUniverseTower.Univalence.evaluated_tp ((K.kanUniverseTower D).truncate univMax) b

/-- Evaluating the constant, opening both binders and substituting any pair
of lower codes gives exactly the mixed univalence section at those codes. -/
theorem evaluated_apply {Γ : Kan.{v}} (σ : Γ ⟶ (D 0).pairs) :
    (K.lowerPair D).instantiatePair (K.embedding D) σ ≫
      ((K.lowerPair D).openTerm (K.embedding D)
        ((K.lowerPair D).univalenceBody (K.embedding D) b)
        ⟨evaluated K D b, evaluated_tp K D b⟩).val =
      σ ≫ ((K.lowerPair D).univalenceTerm (K.embedding D) b).val :=
  KanUniverseTower.Univalence.evaluated_apply ((K.kanUniverseTower D).truncate univMax) b σ

/-- The closed univalence term also interprets the η-expansion `expansion` of the witness, by
soundness for the judgmental equality `eta`. -/
theorem eta_mem : K.uaTerm D b ∈
    (J).ofTerm (S).nilCObj 1 expansion (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.eta_mem ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.Univalence
