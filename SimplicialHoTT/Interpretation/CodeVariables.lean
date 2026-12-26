/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.UnivalenceSyntax
import SimplicialHoTT.Interpretation.SimplicialInterpretation

/-!
# The bound variables in the univalence statement

Let `T` be a tower of Kan levels of length `univMax`. In its sequence `T.toUHomSeq`, the map
`KanLevelPair.readPair` of the lower pair reads the two variables of the context of two codes,
`FamilySyntax.pairCtx`, as a map to the Kan complex `(T.level 0).pairs` of pairs of lower codes.
This module identifies the codes of its two components with the two variables used by HoTTLean's
interpreter (`first_code`, `second_code`). Hence the two components interpret `El A` and `El B`
(`first_el`, `second_el`), and the upper identity type of the two codes, reindexed along
`readPair`, interprets the identity type `source` of `A` and `B` in `U₀` from the univalence
statement (`source_mem`).

For the simplicial tower `K.seq D` of a sequence of cutoffs `K` with classifiers `D`, the map is
`Levels.readPair`, and the results in the namespace `Univalence` are those above for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main results

* `KanUniverseTower.Univalence.first_code`, `KanUniverseTower.Univalence.second_code`: the codes of
  the two components of `readPair` are the two variables.
* `KanUniverseTower.Univalence.first_el`, `KanUniverseTower.Univalence.second_el`: the two
  components of `readPair` interpret `El A` and `El B`.
* `KanUniverseTower.Univalence.source_mem`: the reindexed upper identity type interprets
  `source`.
* `Univalence.first_code`, `Univalence.second_code`, `Univalence.first_el`, `Univalence.second_el`,
  `Univalence.source_mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanUniverseTower.Univalence
open SimplicialHoTT.Univalence (Symbol source)
universe v

variable (T : KanUniverseTower.{v} univMax)
    (I : Model.UnstructuredUniverse.Interpretation Symbol T.toUHomSeq)

local notation "S" => T.toUHomSeq
local notation "L" => T.lowerPair
local notation "E" => T.embedding
local notation "h₃" => T.length_ok
local notation "Γ₂" => FamilySyntax.pairCtx T.toUHomSeq T.length_ok
local notation "ρ" => KanLevelPair.readPair T.lowerPair T.embedding

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the levels of the pair `T.lowerPair` with the levels 0 and 1 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- The code of the first component of `readPair` is the first variable of the context of two
codes. -/
theorem first_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (T.level 0).first) =
      (S).firstCode h₃ := by
  change ((ρ) ≫ (L).low.first) ≫ (E).asTm = _
  rw [KanLevelPair.readPair_first, Category.assoc, KanLevelPair.codeVar_asTm]
  rfl

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the levels of the pair `T.lowerPair` with the levels 0 and 1 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- The code of the second component of `readPair` is the second variable of the context of two
codes. -/
theorem second_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (T.level 0).second) =
      (S).secondCode h₃ := by
  change ((ρ) ≫ (L).low.second) ≫ (E).asTm = _
  rw [KanLevelPair.readPair_second, KanLevelPair.codeVar_asTm]
  rfl

/-- The first component of `readPair` interprets `El A`, the decoding of the first variable. -/
theorem first_el :
    (ρ) ≫ (T.level 0).first ∈ I.ofType (Γ₂) 0 (.el (.bvar 1)) (by change 0 < 4; decide) := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  rw [← first_code T] at ha
  exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, ha, (S).code_tp .., ((S).el_code ..).symm⟩

/-- The second component of `readPair` interprets `El B`, the decoding of the second
variable. -/
theorem second_el :
    (ρ) ≫ (T.level 0).second ∈ I.ofType (Γ₂) 0 (.el (.bvar 0)) (by change 0 < 4; decide) := by
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← second_code T] at hb
  exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, hb, (S).code_tp .., ((S).el_code ..).symm⟩

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the levels of the pair `T.lowerPair` with the levels 0 and 1 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- The upper identity type of the two lower codes, reindexed along `readPair`, interprets the
identity type `source` of the two variables in `U₀`. -/
theorem source_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 source (by change 1 < 4; decide) := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← first_code T] at ha
  rw [← second_code T] at hb
  refine I.mem_ofType_Id.mpr ⟨_, FamilySyntax.low_mem (S) h₃ I _, _, ha, _, hb,
    (S).code_tp .., (S).code_tp .., ?_⟩
  unfold KanLevelPair.sourceCode
  rw [FibrantDisplay.higherId_subst]
  simp only [UHomSeq.code, Category.assoc]
  rfl

end SimplicialHoTT.KanUniverseTower.Univalence

namespace SimplicialHoTT.Univalence
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (I : Model.UnstructuredUniverse.Interpretation Symbol (K.seq D))

local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "h₃" => K.length_ok D
local notation "Γ₂" => FamilySyntax.pairCtx (K.seq D) (K.length_ok D)
local notation "ρ" => Levels.readPair (K.lowerPair D) (K.embedding D)

theorem first_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (D 0).first) = (S).firstCode h₃ :=
  KanUniverseTower.Univalence.first_code ((K.kanUniverseTower D).truncate univMax)

theorem second_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (D 0).second) = (S).secondCode h₃ :=
  KanUniverseTower.Univalence.second_code ((K.kanUniverseTower D).truncate univMax)

theorem first_el :
    (ρ) ≫ (D 0).first ∈ I.ofType (Γ₂) 0 (.el (.bvar 1)) (by change 0 < 4; decide) :=
  KanUniverseTower.Univalence.first_el ((K.kanUniverseTower D).truncate univMax) I

theorem second_el :
    (ρ) ≫ (D 0).second ∈ I.ofType (Γ₂) 0 (.el (.bvar 0)) (by change 0 < 4; decide) :=
  KanUniverseTower.Univalence.second_el ((K.kanUniverseTower D).truncate univMax) I

theorem source_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 source (by change 1 < 4; decide) :=
  KanUniverseTower.Univalence.source_mem ((K.kanUniverseTower D).truncate univMax) I

end SimplicialHoTT.Univalence
