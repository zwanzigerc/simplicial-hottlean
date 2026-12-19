/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.FrontendUnivalence

/-!
# The frontend comparison for labelled simplicial universes

Let `J` be the interpretation `Expanded.interpretation` of the signature `Expanded.signature`
(`FrontendUnivalence`) on the levels 0 through 3 of the simplicial tower (`Cutoffs.seq`), which
sends the univalence constant to the closed univalence term `Cutoffs.uaTerm`. By
`Expanded.agreement`, HoTTLean's interpreter sends the elaborated value of `Identity.toEquiv₀₀` to
the closed J-defined comparison `Univalence.closedComparison`. Hence the interpreted frontend
comparison has the closed type `Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the comparison
(`interpret_tp`), and, applied to the two codes of any generalized pair `σ` of lower codes, it is
the J-defined comparison `Levels.comparisonTerm` at `σ` (`agreement_at`). HoTTLean's interpreter,
applied to the typing derivation of the univalence constant in `Expanded.signature`, gives
`Cutoffs.uaTerm` (`witness_eq`).

## Main definitions

* `Expanded.witnessValue`: the interpreted univalence constant.

## Main results

* `Expanded.interpret_tp`: the type of the interpreted frontend comparison.
* `Expanded.agreement_at`: at every generalized pair of lower codes, the interpreted frontend
  comparison is the J-defined comparison.
* `Expanded.witness_eq`: the interpreted univalence constant is `Cutoffs.uaTerm`.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})

namespace Expanded
variable (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => interpretation K D b name
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "len" => K.length_ok D

/-- The interpreted frontend comparison has the closed type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the J-defined comparison. -/
theorem interpret_tp :
    interpret (J) len ≫ (D 1).model.tp = (L).closeType (E) (Univalence.arrowCode K D) := by
  rw [agreement K D (J) b]
  exact Univalence.closedComparison_tp K D b

/-- At every generalized pair of codes the two applications give the original J map: undoing
both abstractions of the interpreted frontend comparison (`Levels.openTerm`) and substituting a
pair `σ` of lower codes for the two code variables (`Levels.instantiatePair`) gives the J-defined
comparison `Levels.comparisonTerm` reindexed along `σ`. -/
theorem agreement_at {Γ : Kan.{v}} (σ : Γ ⟶ (D 0).pairs) :
    (L).instantiatePair (E) σ ≫
      ((L).openTerm (E) (Univalence.arrowCode K D)
        ⟨interpret (J) len, interpret_tp K D b⟩).val =
      σ ≫ ((L).comparisonTerm (E) b).val := by
  have eq : (⟨interpret (J) len, interpret_tp K D b⟩ :
      (L).high.Tm ((L).closeType (E) (Univalence.arrowCode K D))) =
      (L).closeTerm (E) (Univalence.arrowCode K D) ((L).comparisonTerm (E) b) :=
    Subtype.ext (agreement K D (J) b)
  erw [eq]
  exact (L).closeTerm_apply (E) _ _ σ

/-- The witness interpreted in the theory with only the univalence axiom: HoTTLean's total term
interpreter, under `interpretation`, applied to the typing derivation `witness_wf` of the
univalence constant in `signature`. It is `Cutoffs.uaTerm` (`witness_eq`). -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  letI : Fact ((J).Wf len signature) := ⟨wf K D b name raw _ (raw_mem K D _ b)⟩
  Model.UnstructuredUniverse.Interpretation.interpTm (I := J) (slen := len) witness_wf

/-- HoTTLean's interpreter evaluates the univalence constant to the closed univalence term
`Cutoffs.uaTerm`. -/
theorem witness_eq : witnessValue K D b = K.uaTerm D b := by
  have : Fact ((J).Wf len signature) := ⟨wf K D b name raw _ (raw_mem K D _ b)⟩
  refine Part.mem_unique
    (Model.UnstructuredUniverse.Interpretation.interpTm_mem (I := J) (slen := len) witness_wf)
    ((J).mem_ofTerm_ax.mpr ⟨K.uaTerm D b, rfl, ?_⟩)
  change K.uaTerm D b = isTerminal.from (K.seq D).nilCObj.1 ≫ K.uaTerm D b
  rw [show isTerminal.from (K.seq D).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

end Expanded

end SimplicialHoTT
