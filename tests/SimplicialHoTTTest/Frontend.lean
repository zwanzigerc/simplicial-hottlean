/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# The interpretation of the univalence statement at the classifiers

Tests for the interpretation of the univalence statement in the modules
`SimplicialInterpretation`, `CodeVariables`, `JBridge`, `MixedPredicate`, `JSubstitution`,
`LowerEquiv`, `InterpretUnivalence`, `JApplications` and `ReflBranch` of
`SimplicialHoTT.Interpretation`. Their constructions are made for any tower
`T : KanUniverseTower univMax` of Kan levels (`KanUniverseTower.uaTerm`,
`KanUniverseTower.FrontJ.run`, `KanUniverseTower.Univalence.interpretation`, …), and the library
states them for a sequence of cutoffs `K` with classifiers `D` at the tower
`(K.kanUniverseTower D).truncate univMax`, whose sequence of universe embeddings is `K.seq D`.

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that a
construction for a tower at this instance is definitionally the construction of the library for
`K` and `D`. Each `check_corollary` states the statement of a theorem of the library, with all its
arguments after `K` and `D`, proved by the theorem for a tower at the instance. The sections:

1. The sequence of the tower and the closed univalence term.
2. The bound variables of the univalence statement.
3. J on the paths of lower codes: the eliminator, its naturality, and the two uses of J in the
   comparison.
4. The interpreted mixed-level predicate, the lower type of equivalences and the reflexivity
   branch.
5. The interpretation of the two constants of the univalence statement.
-/

open CategoryTheory SimplicialHoTT SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SimplicialHoTTTest.Frontend

universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-! ## 1. The sequence of the tower and the closed univalence term -/

section
variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

check_corollary length_ok : K.length_ok D :=
  ((K.kanUniverseTower D).truncate univMax).length_ok
check_corollary core_sound : @Cutoffs.core_sound K D :=
  @KanUniverseTower.core_sound ((K.kanUniverseTower D).truncate univMax)
check_defeq uaBody : ((K.kanUniverseTower D).truncate univMax).uaBody b ≟ K.uaBody D b
check_defeq uaTerm : ((K.kanUniverseTower D).truncate univMax).uaTerm b ≟ K.uaTerm D b
check_corollary uaTerm_tp : K.uaTerm_tp D b :=
  ((K.kanUniverseTower D).truncate univMax).uaTerm_tp b

end

/-! ## 2. The bound variables of the univalence statement -/

check_corollary first_code : @Univalence.first_code K D :=
  @KanUniverseTower.Univalence.first_code ((K.kanUniverseTower D).truncate univMax)
check_corollary second_code : @Univalence.second_code K D :=
  @KanUniverseTower.Univalence.second_code ((K.kanUniverseTower D).truncate univMax)
check_corollary first_el : @Univalence.first_el K D :=
  @KanUniverseTower.Univalence.first_el ((K.kanUniverseTower D).truncate univMax)
check_corollary second_el : @Univalence.second_el K D :=
  @KanUniverseTower.Univalence.second_el ((K.kanUniverseTower D).truncate univMax)
check_corollary source_mem : @Univalence.source_mem K D :=
  @KanUniverseTower.Univalence.source_mem ((K.kanUniverseTower D).truncate univMax)

/-! ## 3. J on the paths of lower codes -/

section
variable {Θ : Kan.{v}} (z : Θ ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx)
  (d : ((K.lowerPair D).operations (K.embedding D)).pathCtx ⟶ (K.lowerPair D).low.model.Ty)
  (c : Θ ⟶ (K.lowerPair D).low.model.Tm)
  (hc : c ≫ (Levels.operations (K.lowerPair D) (K.embedding D)).U.tp =
    z ≫ (Levels.operations (K.lowerPair D) (K.embedding D)).src ≫
      (Levels.operations (K.lowerPair D) (K.embedding D)).diag ≫ d)
  {Γ : (K.seq D).CObj} (w : Γ.1 ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx)

check_defeq pathTerm :
  KanUniverseTower.FrontJ.pathTerm ((K.kanUniverseTower D).truncate univMax) ≟ FrontJ.pathTerm K D
check_defeq lower :
  KanUniverseTower.FrontJ.lower ((K.kanUniverseTower D).truncate univMax) Θ ≟ FrontJ.lower K D Θ
check_defeq left :
  KanUniverseTower.FrontJ.left ((K.kanUniverseTower D).truncate univMax) z ≟ FrontJ.left K D z
check_defeq right :
  KanUniverseTower.FrontJ.right ((K.kanUniverseTower D).truncate univMax) z ≟ FrontJ.right K D z
check_defeq paths :
  KanUniverseTower.FrontJ.paths ((K.kanUniverseTower D).truncate univMax) z ≟ FrontJ.paths K D z
check_defeq decode :
  KanUniverseTower.FrontJ.decode ((K.kanUniverseTower D).truncate univMax) z ≟
    FrontJ.decode K D z
check_defeq run :
  KanUniverseTower.FrontJ.run ((K.kanUniverseTower D).truncate univMax) z d c hc ≟
    FrontJ.run K D z d c hc
check_defeq motiveCtx :
  KanUniverseTower.FrontJ.motiveCtx ((K.kanUniverseTower D).truncate univMax) w ≟
    FrontJ.motiveCtx K D w

end

check_corollary left_tp : @FrontJ.left_tp K D :=
  @KanUniverseTower.FrontJ.left_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary right_tp : @FrontJ.right_tp K D :=
  @KanUniverseTower.FrontJ.right_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary decode_pathTerm : @FrontJ.decode_pathTerm K D :=
  @KanUniverseTower.FrontJ.decode_pathTerm ((K.kanUniverseTower D).truncate univMax)
check_corollary decode_src : @FrontJ.decode_src K D :=
  @KanUniverseTower.FrontJ.decode_src ((K.kanUniverseTower D).truncate univMax)
check_corollary decode_tgt : @FrontJ.decode_tgt K D :=
  @KanUniverseTower.FrontJ.decode_tgt ((K.kanUniverseTower D).truncate univMax)
check_corollary path_tp : @FrontJ.path_tp K D :=
  @KanUniverseTower.FrontJ.path_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary decode_refl : @FrontJ.decode_refl K D :=
  @KanUniverseTower.FrontJ.decode_refl ((K.kanUniverseTower D).truncate univMax)
check_corollary branch_tp : @FrontJ.branch_tp K D :=
  @KanUniverseTower.FrontJ.branch_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary rec_eq : @FrontJ.rec_eq K D :=
  @KanUniverseTower.FrontJ.rec_eq ((K.kanUniverseTower D).truncate univMax)
check_corollary mem : @FrontJ.mem K D :=
  @KanUniverseTower.FrontJ.mem ((K.kanUniverseTower D).truncate univMax)
check_corollary run_subst : @FrontJ.run_subst K D :=
  @KanUniverseTower.FrontJ.run_subst ((K.kanUniverseTower D).truncate univMax)
check_corollary transport_branch : @FrontJ.transport_branch K D :=
  @KanUniverseTower.FrontJ.transport_branch ((K.kanUniverseTower D).truncate univMax)
check_corollary transport_tp : @FrontJ.transport_tp K D :=
  @KanUniverseTower.FrontJ.transport_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary transport_eq : @FrontJ.transport_eq K D :=
  @KanUniverseTower.FrontJ.transport_eq ((K.kanUniverseTower D).truncate univMax)
check_corollary proof_branch : @FrontJ.proof_branch K D :=
  @KanUniverseTower.FrontJ.proof_branch ((K.kanUniverseTower D).truncate univMax)
check_corollary transportProof_eq : @FrontJ.transportProof_eq K D :=
  @KanUniverseTower.FrontJ.transportProof_eq ((K.kanUniverseTower D).truncate univMax)

/-! ## 4. The mixed-level predicate, the lower equivalences and the reflexivity branch -/

check_corollary var_mem : @MixedPredicate.var_mem K D :=
  @KanUniverseTower.MixedPredicate.var_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary applyAt_mem : @MixedPredicate.applyAt_mem K D :=
  @KanUniverseTower.MixedPredicate.applyAt_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary composite_mem : @MixedPredicate.composite_mem K D :=
  @KanUniverseTower.MixedPredicate.composite_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary sectionBody_mem : @MixedPredicate.sectionBody_mem K D :=
  @KanUniverseTower.MixedPredicate.sectionBody_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary mixed_arrow_mem : @MixedPredicate.arrow_mem K D :=
  @KanUniverseTower.MixedPredicate.arrow_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary back_mem : @MixedPredicate.back_mem K D :=
  @KanUniverseTower.MixedPredicate.back_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary leftLaw_mem : @MixedPredicate.leftLaw_mem K D :=
  @KanUniverseTower.MixedPredicate.leftLaw_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary rightLaw_mem : @MixedPredicate.rightLaw_mem K D :=
  @KanUniverseTower.MixedPredicate.rightLaw_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary mixed_laws_mem : @MixedPredicate.laws_mem K D :=
  @KanUniverseTower.MixedPredicate.laws_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary secondInverse_mem : @MixedPredicate.secondInverse_mem K D :=
  @KanUniverseTower.MixedPredicate.secondInverse_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary mixed_mem : @MixedPredicate.mem K D :=
  @KanUniverseTower.MixedPredicate.mem ((K.kanUniverseTower D).truncate univMax)

check_corollary lower_arrow_mem : @LowerEquiv.arrow_mem K D :=
  @KanUniverseTower.LowerEquiv.arrow_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary section_mem : @LowerEquiv.section_mem K D :=
  @KanUniverseTower.LowerEquiv.section_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary lower_laws_mem : @LowerEquiv.laws_mem K D :=
  @KanUniverseTower.LowerEquiv.laws_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary second_mem : @LowerEquiv.second_mem K D :=
  @KanUniverseTower.LowerEquiv.second_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary isEquiv_mem : @LowerEquiv.isEquiv_mem K D :=
  @KanUniverseTower.LowerEquiv.isEquiv_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary lower_mem : @LowerEquiv.mem K D :=
  @KanUniverseTower.LowerEquiv.mem ((K.kanUniverseTower D).truncate univMax)

check_corollary ident_mem : @ReflBranch.ident_mem K D :=
  @KanUniverseTower.ReflBranch.ident_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary refl_mem : @ReflBranch.refl_mem K D :=
  @KanUniverseTower.ReflBranch.refl_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary pair_mem : @ReflBranch.pair_mem K D :=
  @KanUniverseTower.ReflBranch.pair_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary equiv_mem : @ReflBranch.equiv_mem K D :=
  @KanUniverseTower.ReflBranch.equiv_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary proof_mem : @ReflBranch.proof_mem K D :=
  @KanUniverseTower.ReflBranch.proof_mem ((K.kanUniverseTower D).truncate univMax)

/-! ## 5. The interpretation of the two constants of the univalence statement -/

section
variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

check_defeq arrowCode :
  KanUniverseTower.Univalence.arrowCode ((K.kanUniverseTower D).truncate univMax) ≟
    Univalence.arrowCode K D
check_defeq closedComparison :
  KanUniverseTower.Univalence.closedComparison ((K.kanUniverseTower D).truncate univMax) b ≟
    Univalence.closedComparison K D b
check_defeq interpretation :
  KanUniverseTower.Univalence.interpretation ((K.kanUniverseTower D).truncate univMax) b ≟
    Univalence.interpretation K D b
check_defeq evaluated :
  KanUniverseTower.Univalence.evaluated ((K.kanUniverseTower D).truncate univMax) b ≟
    Univalence.evaluated K D b

end

check_corollary target_eq : @Univalence.target_eq K D :=
  @KanUniverseTower.Univalence.target_eq ((K.kanUniverseTower D).truncate univMax)
check_corollary target_mem : @Univalence.target_mem K D :=
  @KanUniverseTower.Univalence.target_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary function_mem : @Univalence.function_mem K D :=
  @KanUniverseTower.Univalence.function_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary closedComparison_tp : @Univalence.closedComparison_tp K D :=
  @KanUniverseTower.Univalence.closedComparison_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary comparison_mem : @Univalence.comparison_mem K D :=
  @KanUniverseTower.Univalence.comparison_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary applied_mem : @Univalence.applied_mem K D :=
  @KanUniverseTower.Univalence.applied_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary claim_mem : @Univalence.claim_mem K D :=
  @KanUniverseTower.Univalence.claim_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary comparisonType_mem : @Univalence.comparisonType_mem K D :=
  @KanUniverseTower.Univalence.comparisonType_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary univalenceType_mem : @Univalence.univalenceType_mem K D :=
  @KanUniverseTower.Univalence.univalenceType_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary wf : @Univalence.wf K D :=
  @KanUniverseTower.Univalence.wf ((K.kanUniverseTower D).truncate univMax)
check_corollary sound : @Univalence.sound K D :=
  @KanUniverseTower.Univalence.sound ((K.kanUniverseTower D).truncate univMax)
check_corollary witness_mem : @Univalence.witness_mem K D :=
  @KanUniverseTower.Univalence.witness_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary witnessAtPair_mem : @Univalence.witnessAtPair_mem K D :=
  @KanUniverseTower.Univalence.witnessAtPair_mem ((K.kanUniverseTower D).truncate univMax)
check_corollary evaluated_eq : @Univalence.evaluated_eq K D :=
  @KanUniverseTower.Univalence.evaluated_eq ((K.kanUniverseTower D).truncate univMax)
check_corollary evaluated_tp : @Univalence.evaluated_tp K D :=
  @KanUniverseTower.Univalence.evaluated_tp ((K.kanUniverseTower D).truncate univMax)
check_corollary evaluated_apply : @Univalence.evaluated_apply K D :=
  @KanUniverseTower.Univalence.evaluated_apply ((K.kanUniverseTower D).truncate univMax)
check_corollary eta_mem : @Univalence.eta_mem K D :=
  @KanUniverseTower.Univalence.eta_mem ((K.kanUniverseTower D).truncate univMax)

end SimplicialHoTTTest.Frontend

end
