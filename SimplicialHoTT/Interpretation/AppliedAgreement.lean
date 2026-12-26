/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.AbstractPath

/-!
# Substituting the frontend comparison into the univalence statement

The univalence statement of `UnivalenceSyntax` applies a comparison constant to two codes. Here the
comparison is an arbitrary expression `raw`: `applied raw` applies it to the two code variables,
`claim raw` is the expanded predicate `isEquiv` of the result, and
`univalenceType raw = Π (A B : U₀), claim raw` is univalence for `raw`. The signature `theory` has
univalence for `raw` as its only axiom.

Let `T` be a tower of Kan levels of length `univMax`, with a bridge `b` for the operations of its
level 0. In any interpretation on the tower in which the closed comparison
`Univalence.closedComparison` interprets `raw`, the closed univalence type interprets
`univalenceType raw` (`univalenceType_mem`). The interpretation `interpretation` interprets the
axiom of `theory` by the closed univalence term `KanUniverseTower.uaTerm`; if the closed comparison
interprets `raw` there, this interpretation is well formed and sound (`wf`, `sound`).
`FrontendUnivalence` takes for `raw` the elaborated value of `Identity.toEquiv₀₀`.

The declarations in the namespace `KanUniverseTower.Expanded` are stated for any tower `T`. Those
in the namespace `Expanded` that mention a tower are stated for the simplicial tower of a sequence
of cutoffs `K` with classifiers `D`, with the closed univalence term `Cutoffs.uaTerm`; they are
those for the tower `(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `Expanded.univalenceType`: univalence for a comparison `raw`.
* `Expanded.theory`: the signature with univalence for `raw` as its only axiom.
* `KanUniverseTower.Expanded.interpretation`: the interpretation of that axiom by the closed
  univalence term. `KanUniverseTower.interpretation` abbreviates it.
* `Expanded.interpretation`: the same for `Cutoffs`.

## Main results

* `KanUniverseTower.Expanded.univalenceType_mem`: if the closed comparison interprets `raw`, the
  closed univalence type interprets `univalenceType raw`.
* `KanUniverseTower.Expanded.wf`, `KanUniverseTower.Expanded.sound`: if the closed comparison
  interprets `raw` in `interpretation`, this interpretation is well formed and sound for `theory`.
* `Expanded.univalenceType_mem`, `Expanded.wf`, `Expanded.sound`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Expanded
open MixedPredicate

variable {χ : Type*}
/-- The type `El A ≃ El B` of equivalences between the decodings of the two code variables, an
expanded Σ-type at level 0. -/
def target : Expr χ := LowerEquiv.equiv (.el (.bvar 1)) (.el (.bvar 0))
/-- The level-1 type `Id(A, B) → (El A ≃ El B)` of a comparison at the two code variables. -/
def functionType : Expr χ := arrow 1 0 paths target
/-- The expression `raw` applied to the two code variables (`Binder.openPair`). -/
def applied (raw : Expr χ) := Binder.openPair functionType raw
/-- The expanded mixed-level predicate `isEquiv` of `applied raw`: the type of a left and a right
inverse with their section laws. -/
def claim (raw : Expr χ) := predicate paths target (applied raw)
/-- Univalence for the comparison `raw`: the type `Π (A B : U₀), claim raw`. -/
def univalenceType (raw : Expr χ) := Binder.close (claim raw)

/-- The signature whose only axiom is the constant `name` of type `univalenceType raw` at level 1,
univalence for the comparison `raw`. -/
def theory [DecidableEq χ] (name : χ) (raw : Expr χ) (closed : (univalenceType raw).isClosed) :
    Axioms χ :=
  fun c => if name = c then some ⟨(univalenceType raw, 1), closed, by change 1 ≤ 3; decide⟩ else
      none

end SimplicialHoTT.Expanded

namespace SimplicialHoTT.KanUniverseTower.Expanded
open SimplicialHoTT.Expanded (applied claim functionType paths target theory univalenceType)
open SimplicialHoTT.KanUniverseTower.MixedPredicate
universe v

variable {χ : Type*} (T : KanUniverseTower.{v} univMax)
    (I : Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq)
    (b : Bridge (T.ops 0))
local notation "S" => T.toUHomSeq
local notation "L" => T.lowerPair
local notation "E" => T.embedding
local notation "h₃" => T.length_ok
local notation "Γ₂" => FamilySyntax.pairCtx T.toUHomSeq T.length_ok
local notation "ρ" => KanLevelPair.readPair T.lowerPair T.embedding
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

/-- The lower type of equivalences between two lower codes, at the two code variables, interprets
`target`. -/
theorem target_mem :
    (ρ) ≫ (L).targetCode (E) ∈ I.ofType (Γ₂) 0 target (by change 0 < 4; decide) := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← Univalence.first_code T] at ha
  rw [← Univalence.second_code T] at hb
  rw [Univalence.target_eq]
  refine LowerEquiv.mem T I (Γ := Γ₂) (a := (ρ) ≫ (T.level 0).first)
    (b := (ρ) ≫ (T.level 0).second) ?_ ?_
  · exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, ha, (S).code_tp ..,
      ((S).el_code ..).symm⟩
  · exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, hb, (S).code_tp ..,
      ((S).el_code ..).symm⟩

section
variable {raw : Expr χ}
    (h : Univalence.closedComparison T b ∈ I.ofTerm T.toUHomSeq.nilCObj 1 raw
      (by change 1 < 4; decide))
include h

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- If the closed comparison interprets `raw`, then the J-defined comparison
`KanLevelPair.comparisonTerm` at the two code variables interprets `applied raw`. -/
theorem applied_mem : (ρ) ≫ ((L).comparisonTerm (E) b).val ∈ I.ofTerm (Γ₂) 1 (applied raw) ok₁ := by
  refine Binder.openPair_mem (S) h₃ I (C := functionType) (f := raw)
    (c := (ρ) ≫ Univalence.arrowCode T) ?_ ((ρ) ≫ ((L).comparisonTerm (E) b).val)
    ((Category.assoc ..).trans (congrArg (fun x => (ρ) ≫ x) ((L).comparisonTerm (E) b).property)) h
  unfold Univalence.arrowCode KanLevelPair.arrow
  rw [← (L).high.arr_subst (L).low (L).down ((L).sourceCode (E)) ((L).targetCode (E)) (ρ)]
  exact arrow_mem T I (Γ := Γ₂) (paths_mem T I) (target_mem T I)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- If the closed comparison interprets `raw`, then the type `KanUniverseTower.uaBody` of
bi-inverse data for the J-defined comparison at the two code variables interprets `claim raw`. -/
theorem claim_mem : T.uaBody b ∈ I.ofType (Γ₂) 1 (claim raw) ok₁ := by
  change (ρ) ≫ (L).univalenceBody (E) b ∈ _
  unfold KanLevelPair.univalenceBody
  rw [← KanLevelPair.isEquivCode_subst]
  exact MixedPredicate.mem T I (Γ := Γ₂) (A := paths) (B := target) (f := applied raw)
    (a := (ρ) ≫ (L).sourceCode (E)) (b := (ρ) ≫ (L).targetCode (E))
    ((L).forward.reindex (ρ) (p := ((L).sourceCode (E), (L).targetCode (E)))
      ((L).comparisonTerm (E) b)) (paths_mem T I) (target_mem T I) (applied_mem T I b h)

/-- If the closed comparison interprets `raw`, then the closed univalence type interprets
`univalenceType raw`. -/
theorem univalenceType_mem : (L).closedUnivalenceType (E) b ∈
    I.ofType (S).nilCObj 1 (univalenceType raw) ok₁ :=
  Binder.close_mem (S) h₃ I (C := claim raw) (c := T.uaBody b) (claim_mem T I b h)

end

variable [DecidableEq χ] (name : χ) (raw : Expr χ) (closed : (univalenceType raw).isClosed)

/-- The interpretation of the constant `name` at level 1 by the closed univalence term
`KanUniverseTower.uaTerm`; no other constant is interpreted. -/
def interpretation : Model.UnstructuredUniverse.Interpretation χ (S) :=
  (Model.UnstructuredUniverse.Interpretation.empty χ (S)).snoc name 1
    (by change 1 < 3; decide) (T.uaTerm b)

/-- If the closed comparison interprets `raw` in `interpretation`, then this interpretation is well
formed for `theory name raw`. -/
theorem wf (h : Univalence.closedComparison T b ∈
    (interpretation T b name).ofTerm (S).nilCObj 1 raw ok₁) :
    (interpretation T b name).Wf h₃ (theory name raw closed) where
  ax {c Al} eq := by
    unfold theory at eq
    split at eq
    · subst c
      cases eq
      refine ⟨T.uaTerm b, ?_, _, univalenceType_mem T _ b h, T.uaTerm_tp b⟩
      simp [interpretation, Model.UnstructuredUniverse.Interpretation.snoc]
    · cases eq

/-- If the closed comparison interprets `raw` in `interpretation`, then this interpretation is sound
for `theory name raw`. -/
theorem sound (h : Univalence.closedComparison T b ∈
    (interpretation T b name).ofTerm (S).nilCObj 1 raw ok₁) :
    Sound (interpretation T b name) (theory name raw closed) :=
  sound_of_wf _ _ (wf T b name raw closed h)

end SimplicialHoTT.KanUniverseTower.Expanded

namespace SimplicialHoTT.KanUniverseTower
universe v

/-- The interpretation on the levels 0 through 3 of the tower `T` that sends the constant `name`,
at level 1, to the closed univalence term `T.uaTerm b` (`KanUniverseTower.uaTerm`) and interprets
no other constant: `KanUniverseTower.Expanded.interpretation`. -/
abbrev interpretation {χ : Type*} [DecidableEq χ] (T : KanUniverseTower.{v} univMax)
    (b : Bridge (T.ops 0)) (name : χ) :
    Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq :=
  Expanded.interpretation T b name

end SimplicialHoTT.KanUniverseTower

namespace SimplicialHoTT.Expanded
universe v

variable {χ : Type*} (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "h₃" => K.length_ok D
local notation "Γ₂" => FamilySyntax.pairCtx (K.seq D) (K.length_ok D)
local notation "ρ" => Levels.readPair (K.lowerPair D) (K.embedding D)
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

theorem target_mem :
    (ρ) ≫ (L).targetCode (E) ∈ I.ofType (Γ₂) 0 target (by change 0 < 4; decide) :=
  KanUniverseTower.Expanded.target_mem ((K.kanUniverseTower D).truncate univMax) I

section
variable {raw : Expr χ}
    (h : Univalence.closedComparison K D b ∈ I.ofTerm (K.seq D).nilCObj 1 raw
      (by change 1 < 4; decide))
include h

theorem applied_mem : (ρ) ≫ ((L).comparisonTerm (E) b).val ∈ I.ofTerm (Γ₂) 1 (applied raw) ok₁ :=
  KanUniverseTower.Expanded.applied_mem ((K.kanUniverseTower D).truncate univMax) I b h

theorem claim_mem : K.uaBody D b ∈ I.ofType (Γ₂) 1 (claim raw) ok₁ :=
  KanUniverseTower.Expanded.claim_mem ((K.kanUniverseTower D).truncate univMax) I b h

theorem univalenceType_mem : (L).closedUnivalenceType (E) b ∈
    I.ofType (S).nilCObj 1 (univalenceType raw) ok₁ :=
  KanUniverseTower.Expanded.univalenceType_mem ((K.kanUniverseTower D).truncate univMax) I b h

end

variable [DecidableEq χ] (name : χ) (raw : Expr χ) (closed : (univalenceType raw).isClosed)

/-- The interpretation of the constant `name` at level 1 by the closed univalence term
`Cutoffs.uaTerm`; no other constant is interpreted. -/
def interpretation : Model.UnstructuredUniverse.Interpretation χ (S) :=
  KanUniverseTower.Expanded.interpretation ((K.kanUniverseTower D).truncate univMax) b name

theorem wf (h : Univalence.closedComparison K D b ∈
    (interpretation K D b name).ofTerm (S).nilCObj 1 raw ok₁) :
    (interpretation K D b name).Wf h₃ (theory name raw closed) :=
  KanUniverseTower.Expanded.wf ((K.kanUniverseTower D).truncate univMax) b name raw closed h

theorem sound (h : Univalence.closedComparison K D b ∈
    (interpretation K D b name).ofTerm (S).nilCObj 1 raw ok₁) :
    Sound (interpretation K D b name) (theory name raw closed) :=
  KanUniverseTower.Expanded.sound ((K.kanUniverseTower D).truncate univMax) b name raw closed h

end SimplicialHoTT.Expanded
