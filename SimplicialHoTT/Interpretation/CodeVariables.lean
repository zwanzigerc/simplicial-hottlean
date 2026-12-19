/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.UnivalenceSyntax
import SimplicialHoTT.Interpretation.SimplicialInterpretation

/-!
# The bound variables in the univalence statement

In the simplicial tower `K.seq D`, the map `Levels.readPair` reads the two variables of the context
of two codes, `FamilySyntax.pairCtx`, as a map to the Kan complex `(D 0).pairs` of pairs of lower
codes. This module identifies the codes of its two components with the two variables used by
HoTTLean's interpreter (`first_code`, `second_code`). Hence the two components interpret `El A`
and `El B` (`first_el`, `second_el`), and the upper identity type of the two codes, reindexed along
`readPair`, interprets the identity type `source` of `A` and `B` in `U₀` from the univalence
statement (`source_mem`).

## Main results

* `first_code`, `second_code`: the codes of the two components of `readPair` are the two variables.
* `first_el`, `second_el`: the two components of `readPair` interpret `El A` and `El B`.
* `source_mem`: the reindexed upper identity type interprets `source`.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen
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

-- Unifies implicit arguments at default transparency, as Lean did before this option. Most
-- declarations of this module need it, so it is set for the whole module.
set_option backward.isDefEq.respectTransparency false

theorem first_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (D 0).first) = (S).firstCode h₃ := by
  change ((ρ) ≫ (L).low.first) ≫ (E).asTm = _
  rw [Levels.readPair_first, Category.assoc, Levels.codeVar_asTm]
  rfl

theorem second_code :
    (S).code (i := 0) (by change 0 < 3; decide) ((ρ) ≫ (D 0).second) = (S).secondCode h₃ := by
  change ((ρ) ≫ (L).low.second) ≫ (E).asTm = _
  rw [Levels.readPair_second, Levels.codeVar_asTm]
  rfl

theorem first_el :
    (ρ) ≫ (D 0).first ∈ I.ofType (Γ₂) 0 (.el (.bvar 1)) (by change 0 < 4; decide) := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  rw [← first_code K D] at ha
  exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, ha, (S).code_tp .., ((S).el_code ..).symm⟩

theorem second_el :
    (ρ) ≫ (D 0).second ∈ I.ofType (Γ₂) 0 (.el (.bvar 0)) (by change 0 < 4; decide) := by
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← second_code K D] at hb
  exact I.mem_ofType_el.mpr ⟨by change 0 < 3; decide, _, hb, (S).code_tp .., ((S).el_code ..).symm⟩

theorem source_mem :
    (ρ) ≫ (L).sourceCode (E) ∈ I.ofType (Γ₂) 1 source (by change 1 < 4; decide) := by
  have ha := FamilySyntax.first_mem (S) h₃ I
  have hb := FamilySyntax.second_mem (S) h₃ I
  rw [← first_code K D] at ha
  rw [← second_code K D] at hb
  refine I.mem_ofType_Id.mpr ⟨_, FamilySyntax.low_mem (S) h₃ I _, _, ha, _, hb,
    (S).code_tp .., (S).code_tp .., ?_⟩
  unfold Levels.sourceCode
  rw [Classifier.higherId_subst]
  simp only [UHomSeq.code, Category.assoc]
  rfl

end SimplicialHoTT.Univalence
