/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.PathEvaluation

/-!
# Abstracting first the path and then its two endpoints

The normal form `normal` of `Identity.toEquiv₀₀` abstracts two codes `A B : U₀` and a path
`p : Id(A, B)` over the pair `pair A B p` of transport and the proof that it is an equivalence.
`PathEvaluation` evaluates this pair at any interpreted path of codes, in particular at the bound
path variable (`bound_inputs`). This module evaluates the three abstractions in a tower `T` of Kan
levels of length `univMax` with a bridge `b` for the operations of its level 0: first the path
(`body_mem`), using the J-defined comparison `KanLevelPair.comparisonTerm` at the two code
variables, and then its two endpoints (`normal_mem`). In every interpretation, `normal` therefore
evaluates to the closed comparison `Univalence.closedComparison`.

The results in the namespace `KanUniverseTower.Expanded` are stated for any tower `T`. The results
`paths_mem`, `body_mem` and `normal_mem` in the namespace `Expanded` are stated for the simplicial
tower of a sequence of cutoffs `K` with classifiers `D`, where the comparison is
`Levels.comparisonTerm`; they are those for the tower `(K.kanUniverseTower D).truncate univMax`.

## Main results

* `Expanded.abstract_mem`, `Expanded.reindexed_mem`: on any sequence of universe embeddings with
  Π, Σ and identity types, the interpreter evaluates a λ-abstraction to the semantic abstraction of
  its evaluated body, also for a reindexed function `σ ≫ f`, from its reindexed body.
* `KanUniverseTower.Expanded.paths_mem`: the reindexed upper identity type interprets `paths` in
  the context of two codes.
* `KanUniverseTower.Expanded.body_mem`: the comparison at the two code variables interprets `body`.
* `KanUniverseTower.Expanded.normal_mem`: `KanUniverseTower.Univalence.closedComparison`
  interprets `normal`.
* `Expanded.paths_mem`, `Expanded.body_mem`, `Expanded.normal_mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Expanded
universe v

variable {χ : Type*} {C : Type*} [Category.{v} C] [ChosenTerminal C]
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

end SimplicialHoTT.Expanded

namespace SimplicialHoTT.KanUniverseTower.Expanded
open SimplicialHoTT.Expanded (abstract_mem body normal paths reindexed_mem)
universe v

variable (T : KanUniverseTower.{v} univMax)
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq)

local notation "S" => T.toUHomSeq
local notation "L" => T.lowerPair
local notation "E" => T.embedding
local notation "V" => FibrantDisplay.model (T.level 1)
local notation "ok₀" => Nat.zero_lt_succ (UHomSeq.length T.toUHomSeq)
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)
local notation "h₃" => T.length_ok
local notation "Γ₂" => FamilySyntax.pairCtx T.toUHomSeq T.length_ok
local notation "ρ" => KanLevelPair.readPair T.lowerPair T.embedding

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
/-- In the context `(A B : U₀)` of two codes, the upper identity type of the two code variables
interprets `paths`, that is, `Id(A, B)`. -/
theorem paths_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 paths ok₁ := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← Univalence.first_code T] at ha
  rw [← Univalence.second_code T] at hb
  refine I.mem_ofType_Id.mpr ⟨_, FamilySyntax.low_mem (S) h₃ I _, _, ha, _, hb,
    (S).code_tp .., (S).code_tp .., ?_⟩
  unfold KanLevelPair.sourceCode
  rw [FibrantDisplay.higherId_subst]
  simp only [UHomSeq.code, Category.assoc]
  rfl

variable (b : Bridge (T.ops 0))

/-- In the context `(A B : U₀)` of two codes, the J-defined comparison
`KanLevelPair.comparisonTerm` at the two code variables interprets `body`, the abstraction of the
path `p : Id(A, B)` over the pair `Expanded.pair A B p`. -/
theorem body_mem :
    (ρ) ≫ ((L).comparisonTerm (E) b).val ∈ I.ofTerm (Γ₂) 1 body ok₁ := by
  refine reindexed_mem (J := I) (Δ := Γ₂) (i := 1) (j := 0) (hi := ok₁) (hj := ok₀)
    (A := paths) (t := Expanded.pair (.bvar 2) (.bvar 1) (.bvar 0))
    (ρ) ((L).sourceCode (E)) ((V).disp ((L).sourceCode (E)) ≫ (L).targetCode (E))
    _ ((L).comparisonTerm (E) b).property (paths_mem T I) ?_
  have eq := (L).comparison_body (E) (ρ) b
  exact eq.symm ▸ (bound_inputs T I).pair_mem

/-- The closed J-defined comparison `KanUniverseTower.Univalence.closedComparison` interprets the
normal form `normal` of `Identity.toEquiv₀₀`. -/
theorem normal_mem :
    Univalence.closedComparison T b ∈ I.ofTerm (S).nilCObj 1 normal ok₁ := by
  let Δ := FamilySyntax.extend (S) h₃ (S).nilCObj
  have eq : ((ρ) ≫ ((L).comparisonTerm (E) b).val) ≫ (T.level 1).model.tp =
      (ρ) ≫ Univalence.arrowCode T := by
    exact (Category.assoc ..).trans (congrArg (fun t => (ρ) ≫ t)
      ((L).comparisonTerm (E) b).property)
  have first := abstract_mem (FamilySyntax.low_mem (S) h₃ I Δ) (body_mem T I b) eq
  exact abstract_mem (FamilySyntax.low_mem (S) h₃ I (S).nilCObj) first
    (PolymorphicPi.lam_tp ..)

end SimplicialHoTT.KanUniverseTower.Expanded

namespace SimplicialHoTT.Expanded
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))

local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)
local notation "Γ₂" => FamilySyntax.pairCtx (K.seq D) (K.length_ok D)
local notation "ρ" => Levels.readPair (K.lowerPair D) (K.embedding D)

theorem paths_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 paths ok₁ :=
  KanUniverseTower.Expanded.paths_mem ((K.kanUniverseTower D).truncate univMax) I

variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

theorem body_mem :
    (ρ) ≫ ((L).comparisonTerm (E) b).val ∈ I.ofTerm (Γ₂) 1 body ok₁ :=
  KanUniverseTower.Expanded.body_mem ((K.kanUniverseTower D).truncate univMax) I b

theorem normal_mem :
    Univalence.closedComparison K D b ∈ I.ofTerm (S).nilCObj 1 normal ok₁ :=
  KanUniverseTower.Expanded.normal_mem ((K.kanUniverseTower D).truncate univMax) I b

end SimplicialHoTT.Expanded
