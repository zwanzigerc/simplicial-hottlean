import SimplicialHoTT.Interpretation.CodeVariables
import SimplicialHoTT.Interpretation.LowerEquiv

/-!
# Interpreting the expanded univalence statement

The comparison symbol denotes the two J applications of the simplicial
model. Both equivalence predicates are evaluated by HoTTLean itself.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen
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
  (((L).operations (E)).equivCode_subst (L).low.first (L).low.second (ρ)).symm

theorem target_mem :
    (ρ) ≫ (L).targetCode (E) ∈ I.ofType (Γ₂) 0 target (by change 0 < 4; decide) := by
  rw [target_eq]
  exact LowerEquiv.mem K D I (Γ := Γ₂) (a := (ρ) ≫ (D 0).first) (b := (ρ) ≫ (D 0).second)
    (first_el K D I) (second_el K D I)

abbrev arrowCode := (L).arrow ((L).sourceCode (E)) ((L).targetCode (E))

theorem function_mem :
    (ρ) ≫ arrowCode K D ∈ I.ofType (Γ₂) 1 functionType (by change 1 < 4; decide) := by
  have eq := (L).high.arr_subst (L).low (L).down ((L).sourceCode (E)) ((L).targetCode (E)) (ρ)
  unfold arrowCode Levels.arrow
  rw [← eq]
  exact MixedPredicate.arrow_mem K D I (Γ := Γ₂) (source_mem K D I) (target_mem K D I)

def closedComparison : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  ((L).closeTerm (E) (arrowCode K D) ((L).comparisonTerm (E) b)).val

theorem closedComparison_tp :
    closedComparison K D b ≫ (D 1).model.tp = (L).closeType (E) (arrowCode K D) :=
  ((L).closeTerm (E) (arrowCode K D) ((L).comparisonTerm (E) b)).property

def interpretation : Model.UnstructuredUniverse.Interpretation Symbol (S) :=
  ((Model.UnstructuredUniverse.Interpretation.empty Symbol (S)).snoc .comparison 1
    (by change 1 < 3; decide) (closedComparison K D b)).snoc .univalence 1
    (by change 1 < 3; decide) (K.uaTerm D b)

local notation "J" => interpretation K D b

theorem comparison_mem : closedComparison K D b ∈
    (J).ofTerm (S).nilCObj 1 comparison (by change 1 < 4; decide) := by
  refine (J).mem_ofTerm_ax.mpr ⟨closedComparison K D b, rfl, ?_⟩
  rw [show isTerminal.from (S).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

theorem applied_mem : (ρ) ≫ ((L).comparisonTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 applied (by change 1 < 4; decide) := by
  exact Binder.openPair_mem (S) h₃ (J) (C := functionType) (f := comparison)
    (c := (ρ) ≫ arrowCode K D) (function_mem K D (J)) ((ρ) ≫ ((L).comparisonTerm (E) b).val)
    ((Category.assoc ..).trans (congrArg (fun x => (ρ) ≫ x) ((L).comparisonTerm (E) b).property))
    (comparison_mem K D b)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
theorem claim_mem : K.uaBody D b ∈
    (J).ofType (Γ₂) 1 claim (by change 1 < 4; decide) := by
  unfold Cutoffs.uaBody Levels.univalenceBody
  rw [← Levels.isEquivCode_subst]
  exact MixedPredicate.mem K D (J) (Γ := Γ₂) (A := source) (B := target) (f := applied)
    (a := (ρ) ≫ (L).sourceCode (E)) (b := (ρ) ≫ (L).targetCode (E))
    ((L).forward.reindex (ρ) (p := ((L).sourceCode (E), (L).targetCode (E)))
      ((L).comparisonTerm (E) b)) (source_mem K D (J)) (target_mem K D (J)) (applied_mem K D b)

theorem comparisonType_mem : (L).closeType (E) (arrowCode K D) ∈
    I.ofType (S).nilCObj 1 comparisonType (by change 1 < 4; decide) :=
  Binder.close_mem (S) h₃ I (C := functionType) (c := (ρ) ≫ arrowCode K D)
    (function_mem K D I)

theorem univalenceType_mem : (L).closedUnivalenceType (E) b ∈
    (J).ofType (S).nilCObj 1 univalenceType (by change 1 < 4; decide) :=
  Binder.close_mem (S) h₃ (J) (C := claim) (c := K.uaBody D b) (claim_mem K D b)

theorem wf : (J).Wf h₃ theory where
  ax {c Al} eq := by
    cases c <;> cases eq
    · exact ⟨closedComparison K D b, rfl, _, comparisonType_mem K D (J), closedComparison_tp K D b⟩
    · exact ⟨K.uaTerm D b, rfl, _, univalenceType_mem K D b, K.uaTerm_tp D b⟩

theorem sound : Sound (J) theory :=
  sound_of_wf _ _ (wf K D b)

theorem witness_mem : K.uaTerm D b ∈
    (J).ofTerm (S).nilCObj 1 witness (by change 1 < 4; decide) := by
  refine (J).mem_ofTerm_ax.mpr ⟨K.uaTerm D b, rfl, ?_⟩
  rw [show isTerminal.from (S).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

/-- Interpret the two syntactic applications at the two variables. -/
theorem witnessAtPair_mem : (ρ) ≫ ((L).univalenceTerm (E) b).val ∈
    (J).ofTerm (Γ₂) 1 witnessAtPair (by change 1 < 4; decide) := by
  exact Binder.openPair_mem (S) h₃ (J) (C := claim) (f := witness)
    (c := K.uaBody D b) (claim_mem K D b) ((ρ) ≫ ((L).univalenceTerm (E) b).val)
    ((Category.assoc ..).trans (congrArg (fun x => (ρ) ≫ x) ((L).univalenceTerm (E) b).property))
    (witness_mem K D b)

/-- Run HoTTLean's total term interpreter on the derivation. -/
def evaluated : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  letI : Fact ((J).Wf h₃ theory) := ⟨wf K D b⟩
  Model.UnstructuredUniverse.Interpretation.interpTm (I := J) (slen := h₃) witness_wf

theorem evaluated_eq : evaluated K D b = K.uaTerm D b := by
  have : Fact ((J).Wf h₃ theory) := ⟨wf K D b⟩
  exact Part.mem_unique
    (Model.UnstructuredUniverse.Interpretation.interpTm_mem (I := J) (slen := h₃) witness_wf)
    (witness_mem K D b)

theorem evaluated_tp :
    evaluated K D b ≫ (D 1).model.tp =
      (K.lowerPair D).closedUnivalenceType (K.embedding D) b := by
  rw [evaluated_eq]
  exact K.uaTerm_tp D b

/-- Evaluating the constant, opening both binders and substituting any pair
of lower codes gives exactly the mixed univalence section at those codes. -/
theorem evaluated_apply {Γ : Kan.{v}} (σ : Γ ⟶ (D 0).pairs) :
    (K.lowerPair D).instantiatePair (K.embedding D) σ ≫
      ((K.lowerPair D).openTerm (K.embedding D)
        ((K.lowerPair D).univalenceBody (K.embedding D) b)
        ⟨evaluated K D b, evaluated_tp K D b⟩).val =
      σ ≫ ((K.lowerPair D).univalenceTerm (K.embedding D) b).val := by
  have eq : (⟨evaluated K D b, evaluated_tp K D b⟩ :
      (K.lowerPair D).high.Tm ((K.lowerPair D).closedUnivalenceType (K.embedding D) b)) =
      ⟨K.uaTerm D b, K.uaTerm_tp D b⟩ := Subtype.ext (evaluated_eq K D b)
  erw [eq]
  exact (K.lowerPair D).closedUnivalence_apply (K.embedding D) b σ

/-- Use soundness for an equality judgment involving the interpreted witness. -/
theorem eta_mem : K.uaTerm D b ∈
    (J).ofTerm (S).nilCObj 1 expansion (by change 1 < 4; decide) := by
  have ⟨Γ, hΓ, _, _, _, t, ht, ht', _⟩ := (sound K D b).2.2.2.2 eta
  have eq : Γ = (S).nilCObj := Part.mem_some_iff.mp hΓ
  subst Γ
  have e := Part.mem_unique ht (witness_mem K D b)
  subst t
  exact ht'

end SimplicialHoTT.Univalence
