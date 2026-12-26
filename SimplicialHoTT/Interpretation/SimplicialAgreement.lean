/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.FrontendUnivalence

/-!
# The interpreted frontend comparison and the interpreted univalence constant

Let `T` be a tower of Kan levels of length `univMax`, with a bridge `b` for the operations of its
level 0, and let `J` be the interpretation `KanUniverseTower.interpretation` of the signature
`Expanded.signature` (`FrontendUnivalence`) on the levels 0 through 3 of `T`, which sends the
univalence constant to the closed univalence term `KanUniverseTower.uaTerm`. By
`KanUniverseTower.agreement`, HoTTLean's interpreter sends the elaborated value of
`Identity.toEquiv₀₀` to the closed J-defined comparison `Univalence.closedComparison` of the tower.
Hence the interpreted frontend comparison has the closed type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the comparison (`interpret_tp`), and, applied to the
two codes of any generalized pair `σ` of lower codes, it is the J-defined comparison
`KanLevelPair.comparisonTerm` at `σ` (`agreement_at`). HoTTLean's interpreter, applied to the typing
derivation of the univalence constant in `Expanded.signature`, gives `KanUniverseTower.uaTerm`
(`witness_eq`).

The declarations in the namespace `KanUniverseTower.Expanded` are stated for any tower `T`. Those
in the namespace `Expanded` are stated for the simplicial tower of a sequence of cutoffs `K` with
classifiers `D`, with `Levels.comparisonTerm` and `Cutoffs.uaTerm`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `KanUniverseTower.Expanded.witnessValue`: the interpreted univalence constant.
* `Expanded.witnessValue`: the same for `Cutoffs`.

## Main results

* `KanUniverseTower.Expanded.interpret_tp`: the type of the interpreted frontend comparison.
* `KanUniverseTower.Expanded.agreement_at`: at every generalized pair of lower codes, the
  interpreted frontend comparison is the J-defined comparison.
* `KanUniverseTower.witness_eq`, `KanUniverseTower.Expanded.witness_eq`: the interpreted univalence
  constant is `KanUniverseTower.uaTerm`.
* `Expanded.interpret_tp`, `Expanded.agreement_at`, `Expanded.witness_eq`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation SynthLean

namespace SimplicialHoTT.KanUniverseTower.Expanded
open SimplicialHoTT.Expanded (interpret name raw signature witness_wf)
universe v

variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))
local notation "J" => interpretation T b name
local notation "L" => T.lowerPair
local notation "E" => T.embedding
local notation "len" => T.length_ok

/-- The interpreted frontend comparison has the closed type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the J-defined comparison. -/
theorem interpret_tp :
    interpret (J) len ≫ (T.level 1).model.tp = (L).closeType (E) (Univalence.arrowCode T) := by
  rw [agreement T (J) b]
  exact Univalence.closedComparison_tp T b

/-- At every generalized pair of codes the two applications give the original J map: undoing
both abstractions of the interpreted frontend comparison (`KanLevelPair.openTerm`) and substituting
a pair `σ` of lower codes for the two code variables (`KanLevelPair.instantiatePair`) gives the
J-defined comparison `KanLevelPair.comparisonTerm` reindexed along `σ`. -/
theorem agreement_at {Γ : Kan.{v}} (σ : Γ ⟶ (T.level 0).pairs) :
    (L).instantiatePair (E) σ ≫
      ((L).openTerm (E) (Univalence.arrowCode T)
        ⟨interpret (J) len, interpret_tp T b⟩).val =
      σ ≫ ((L).comparisonTerm (E) b).val := by
  have eq : (⟨interpret (J) len, interpret_tp T b⟩ :
      (L).high.Tm ((L).closeType (E) (Univalence.arrowCode T))) =
      (L).closeTerm (E) (Univalence.arrowCode T) ((L).comparisonTerm (E) b) :=
    Subtype.ext (agreement T (J) b)
  erw [eq]
  exact (L).closeTerm_apply (E) _ _ σ

/-- The witness interpreted in the theory with only the univalence axiom: HoTTLean's total term
interpreter, under `interpretation`, applied to the typing derivation `witness_wf` of the
univalence constant in `signature`. It is `KanUniverseTower.uaTerm` (`witness_eq`). -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  letI : Fact ((J).Wf len signature) := ⟨wf T b name raw _ (raw_mem T _ b)⟩
  Model.UnstructuredUniverse.Interpretation.interpTm (I := J) (slen := len) witness_wf

/-- HoTTLean's interpreter evaluates the univalence constant to the closed univalence term
`KanUniverseTower.uaTerm` of the tower. -/
theorem witness_eq : witnessValue T b = T.uaTerm b := by
  have : Fact ((J).Wf len signature) := ⟨wf T b name raw _ (raw_mem T _ b)⟩
  refine Part.mem_unique
    (Model.UnstructuredUniverse.Interpretation.interpTm_mem (I := J) (slen := len) witness_wf)
    ((J).mem_ofTerm_ax.mpr ⟨T.uaTerm b, rfl, ?_⟩)
  change T.uaTerm b = isTerminal.from T.toUHomSeq.nilCObj.1 ≫ T.uaTerm b
  rw [show isTerminal.from T.toUHomSeq.nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

end SimplicialHoTT.KanUniverseTower.Expanded

namespace SimplicialHoTT.KanUniverseTower
universe v

/-- The value of the univalence constant, for any tower `T` of Kan levels of length `univMax` and
any bridge `b` for the operations of its level 0: under `T.interpretation b Expanded.name`,
HoTTLean's interpreter evaluates the univalence constant of `Expanded.signature`
(`Expanded.witnessValue`) to the closed univalence term `T.uaTerm b` of the tower. -/
theorem witness_eq (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    Expanded.witnessValue T b = T.uaTerm b :=
  Expanded.witness_eq T b

end SimplicialHoTT.KanUniverseTower

namespace SimplicialHoTT.Expanded
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => interpretation K D b name
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "len" => K.length_ok D

/-- The interpreted frontend comparison has the closed type
`Π (A B : U₀), Id(A, B) → (El A ≃ El B)` of the J-defined comparison. -/
theorem interpret_tp :
    interpret (J) len ≫ (D 1).model.tp = (L).closeType (E) (Univalence.arrowCode K D) :=
  KanUniverseTower.Expanded.interpret_tp ((K.kanUniverseTower D).truncate univMax) b

/-- At every generalized pair of codes the two applications give the original J map: undoing
both abstractions of the interpreted frontend comparison (`Levels.openTerm`) and substituting a
pair `σ` of lower codes for the two code variables (`Levels.instantiatePair`) gives the J-defined
comparison `Levels.comparisonTerm` reindexed along `σ`. -/
theorem agreement_at {Γ : Kan.{v}} (σ : Γ ⟶ (D 0).pairs) :
    (L).instantiatePair (E) σ ≫
      ((L).openTerm (E) (Univalence.arrowCode K D)
        ⟨interpret (J) len, interpret_tp K D b⟩).val =
      σ ≫ ((L).comparisonTerm (E) b).val :=
  KanUniverseTower.Expanded.agreement_at ((K.kanUniverseTower D).truncate univMax) b σ

/-- The witness interpreted in the theory with only the univalence axiom: HoTTLean's total term
interpreter, under `interpretation`, applied to the typing derivation `witness_wf` of the
univalence constant in `signature`. It is `Cutoffs.uaTerm` (`witness_eq`). -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  KanUniverseTower.Expanded.witnessValue ((K.kanUniverseTower D).truncate univMax) b

/-- HoTTLean's interpreter evaluates the univalence constant to the closed univalence term
`Cutoffs.uaTerm`. -/
theorem witness_eq : witnessValue K D b = K.uaTerm D b :=
  KanUniverseTower.Expanded.witness_eq ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.Expanded
