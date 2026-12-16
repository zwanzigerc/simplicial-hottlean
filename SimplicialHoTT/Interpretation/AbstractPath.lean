import SimplicialHoTT.Interpretation.PathEvaluation

/-! # Abstracting first the path and then its two endpoints -/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Expanded
open MixedPredicate
universe v

variable {K : Cutoffs.{v}} {D : ∀ i, Classifier (K.κ i)}
    {χ : Type*} {I : Model.UnstructuredUniverse.Interpretation χ (K.seq D)}
    {Γ : (K.seq D).CObj} {x y p : Expr χ}

local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "M" => Levels.operations (K.lowerPair D) (K.embedding D)
local notation "V" => Classifier.model (D 1)
local notation "ok₀" => Nat.zero_lt_succ (UHomSeq.length (Cutoffs.seq K D))
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {C : Type*} [Category.{v} C] [ChosenTerminal C]
    {s : UHomSeq C} [s.PiSeq] [s.SigSeq] [s.IdSeq]
    {J : Model.UnstructuredUniverse.Interpretation χ s}
    {Δ : s.CObj} {i j : ℕ} {hi : i < s.length + 1} {hj : j < s.length + 1}
    {A t : Expr χ} {a : Δ.1 ⟶ s[i].Ty} {b : s[i].ext a ⟶ s[j].Ty}
    {u : s[i].ext a ⟶ s[j].Tm}

theorem abstract_mem (ha : a ∈ J.ofType Δ i A hi)
    (hu : u ∈ J.ofTerm (Δ.snoc hi a) j t hj) (ht : u ≫ s[j].tp = b) :
    (s.polyPi i j hi hj).lam b u ht ∈
      J.ofTerm Δ (max i j) (.lam i j A t) (max_lt hi hj) := by
  subst b
  exact J.mem_ofTerm_lam.mpr ⟨rfl, a, ha, u, hu, rfl⟩

theorem reindexed_mem {Ξ : C} (σ : Δ.1 ⟶ Ξ) (a' : Ξ ⟶ s[i].Ty)
    (b' : s[i].ext a' ⟶ s[j].Ty)
    (f : Ξ ⟶ s[max i j].Tm) (hf : f ≫ s[max i j].tp = (s.polyPi i j hi hj).Pi b')
    (ha : σ ≫ a' ∈ J.ofType Δ i A hi)
    (hu : s[i].substWk σ a' ≫ (s.polyPi i j hi hj).unLam b' f hf ∈
      J.ofTerm (Δ.snoc hi (σ ≫ a')) j t hj) :
    σ ≫ f ∈ J.ofTerm Δ (max i j) (.lam i j A t) (max_lt hi hj) := by
  let P := s.polyPi i j hi hj
  have h := abstract_mem ha hu (show _ = s[i].substWk σ a' ≫ b' by
    rw [Category.assoc, PolymorphicPi.unLam_tp])
  rw [P.lam_comp σ rfl _ _ (P.unLam_tp _ f hf), P.lam_unLam] at h
  exact h

end

variable (K D I)

local notation "h₃" => K.length_ok D
local notation "Γ₂" => FamilySyntax.pairCtx (K.seq D) (K.length_ok D)
local notation "ρ" => Levels.readPair (K.lowerPair D) (K.embedding D)

theorem paths_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 paths ok₁ := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← Univalence.first_code K D] at ha
  rw [← Univalence.second_code K D] at hb
  refine I.mem_ofType_Id.mpr ⟨_, FamilySyntax.low_mem (S) h₃ I _, _, ha, _, hb,
    (S).code_tp .., (S).code_tp .., ?_⟩
  unfold Levels.sourceCode
  rw [Classifier.higherId_subst]
  simp only [UHomSeq.code, Category.assoc]
  rfl

variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

set_option maxHeartbeats 1000000 in
theorem body_mem :
    (ρ) ≫ ((L).comparisonTerm (E) b).val ∈ I.ofTerm (Γ₂) 1 body ok₁ := by
  refine reindexed_mem (J := I) (Δ := Γ₂) (i := 1) (j := 0) (hi := ok₁) (hj := ok₀)
    (A := paths) (t := pair (.bvar 2) (.bvar 1) (.bvar 0))
    (ρ) ((L).sourceCode (E)) ((V).disp ((L).sourceCode (E)) ≫ (L).targetCode (E))
    _ ((L).comparisonTerm (E) b).property (paths_mem K D I) ?_
  have eq := (L).comparison_body (E) (ρ) b
  exact eq.symm ▸ (bound_inputs K D I).pair_mem

set_option maxHeartbeats 1000000 in
theorem normal_mem :
    Univalence.closedComparison K D b ∈ I.ofTerm (S).nilCObj 1 normal ok₁ := by
  let Δ := FamilySyntax.extend (S) h₃ (S).nilCObj
  have eq : ((ρ) ≫ ((L).comparisonTerm (E) b).val) ≫ (D 1).model.tp =
      (ρ) ≫ Univalence.arrowCode K D := by
    exact (Category.assoc ..).trans (congrArg (fun t => (ρ) ≫ t)
      ((L).comparisonTerm (E) b).property)
  have first := abstract_mem (FamilySyntax.low_mem (S) h₃ I Δ) (body_mem K D I b) eq
  exact abstract_mem (FamilySyntax.low_mem (S) h₃ I (S).nilCObj) first
    (PolymorphicPi.lam_tp ..)

end SimplicialHoTT.Expanded
