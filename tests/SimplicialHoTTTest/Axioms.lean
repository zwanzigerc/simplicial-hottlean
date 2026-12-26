/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DiscreteTower
import SimplicialHoTTTest.DiscreteUniverse
import SimplicialHoTTTest.SameUniverse
import SimplicialHoTTTest.StandardAxioms

/-!
# The axioms of the named results

Results of the library, among them the main results that README.md lists, each checked against
the allowlist `SimplicialHoTTTest.standardAxioms` and grouped by the module that states it. The
audit of `scripts/check.py` checks every declaration of the package in the same way; these checks
name the results and run whenever the test library is built.
-/

-- SimplicialHoTT.Clan.ClanUniverses
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.PiClan.asUniverse
  SimplicialHoTT.ClanPresentation.PiClan.classified_iff

-- SimplicialHoTT.Clan.PiClan
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.PiClan.isTerminal
  SimplicialHoTT.ClanPresentation.PiClan.from_terminal
  SimplicialHoTT.ClanPresentation.PiClan.exists_pullback
  SimplicialHoTT.ClanPresentation.PiClan.stable
  SimplicialHoTT.ClanPresentation.PiClan.iso_mem
  SimplicialHoTT.ClanPresentation.PiClan.comp_mem
  SimplicialHoTT.ClanPresentation.PiClan.context_pullback
  SimplicialHoTT.ClanPresentation.PiClan.context_product
  SimplicialHoTT.ClanPresentation.PiClan.homEquiv
  SimplicialHoTT.ClanPresentation.PiClan.homEquiv_left
  SimplicialHoTT.ClanPresentation.PiClan.homEquiv_right
  SimplicialHoTT.ClanPresentation.ofAdjunction
  SimplicialHoTT.ClanPresentation.ofModel

-- SimplicialHoTT.Direct.Agreement
assert_standard_axioms
  SimplicialHoTT.Direct.toEquiv_agreement
  SimplicialHoTT.Direct.frontend_sound
  SimplicialHoTT.Direct.univalence_value

-- SimplicialHoTT.Direct.Closed
assert_standard_axioms
  SimplicialHoTT.Direct.univTower
  SimplicialHoTT.Direct.univBridge
  SimplicialHoTT.Direct.univ_core_sound
  SimplicialHoTT.Direct.univUaTerm
  SimplicialHoTT.Direct.univUaTerm_tp
  SimplicialHoTT.Direct.univFrontend
  SimplicialHoTT.Direct.univ_toEquiv_agreement
  SimplicialHoTT.Direct.univ_frontend_sound
  SimplicialHoTT.Direct.univ_univalence_value
  SimplicialHoTT.Direct.univFunext₀₀
  SimplicialHoTT.Direct.univFunext₀₀_mem
  SimplicialHoTT.Direct.univFunext₀₀_tp

-- SimplicialHoTT.Direct.Funext
assert_standard_axioms
  SimplicialHoTT.Direct.funextOf
  SimplicialHoTT.Direct.funextOf_mem
  SimplicialHoTT.Direct.funext₀₀
  SimplicialHoTT.Direct.funext₀₀_mem

-- SimplicialHoTT.Direct.Hierarchy
assert_standard_axioms
  SimplicialHoTT.Direct.successor
  SimplicialHoTT.Direct.tower
  SimplicialHoTT.Direct.formers
  SimplicialHoTT.Direct.univalenceTerm
  SimplicialHoTT.Direct.univalenceAt

-- SimplicialHoTT.Direct.Soundness
assert_standard_axioms
  SimplicialHoTT.Direct.core_sound
  SimplicialHoTT.Direct.interpretation_wf
  SimplicialHoTT.Direct.sound
  SimplicialHoTT.Direct.witness_eta

-- SimplicialHoTT.Direct.Univalence
assert_standard_axioms
  SimplicialHoTT.Direct.witnesses
  SimplicialHoTT.Direct.bridgeAt
  SimplicialHoTT.Direct.univalence

-- SimplicialHoTT.Interpretation.AbstractPath
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.paths_mem
  SimplicialHoTT.KanUniverseTower.Expanded.body_mem
  SimplicialHoTT.KanUniverseTower.Expanded.normal_mem

-- SimplicialHoTT.Interpretation.AppliedAgreement
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.target_mem
  SimplicialHoTT.KanUniverseTower.Expanded.applied_mem
  SimplicialHoTT.KanUniverseTower.Expanded.claim_mem
  SimplicialHoTT.KanUniverseTower.Expanded.univalenceType_mem
  SimplicialHoTT.KanUniverseTower.Expanded.interpretation
  SimplicialHoTT.KanUniverseTower.Expanded.wf
  SimplicialHoTT.KanUniverseTower.Expanded.sound
  SimplicialHoTT.KanUniverseTower.interpretation
  SimplicialHoTT.Expanded.sound

-- SimplicialHoTT.Interpretation.ClosedUnivalence
assert_standard_axioms
  SimplicialHoTT.KanLevelPair.codeVar_asTm
  SimplicialHoTT.KanLevelPair.readPair_first
  SimplicialHoTT.KanLevelPair.readPair_second
  SimplicialHoTT.KanLevelPair.extendCode_disp
  SimplicialHoTT.KanLevelPair.extendCode_var
  SimplicialHoTT.KanLevelPair.instantiatePair_readPair
  SimplicialHoTT.KanLevelPair.openTerm_closeTerm
  SimplicialHoTT.KanLevelPair.closeTerm_apply
  SimplicialHoTT.KanLevelPair.closedUnivalence
  SimplicialHoTT.KanLevelPair.closedUnivalence_tp
  SimplicialHoTT.KanLevelPair.closedUnivalence_apply
  SimplicialHoTT.Levels.closedUnivalence_tp
  SimplicialHoTT.Levels.closedUnivalence_apply

-- SimplicialHoTT.Interpretation.CodeVariables
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Univalence.first_code
  SimplicialHoTT.KanUniverseTower.Univalence.second_code
  SimplicialHoTT.KanUniverseTower.Univalence.first_el
  SimplicialHoTT.KanUniverseTower.Univalence.second_el
  SimplicialHoTT.KanUniverseTower.Univalence.source_mem

-- SimplicialHoTT.Interpretation.FrontendUnivalence
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.frontend_sound
  SimplicialHoTT.KanUniverseTower.frontend_sound
  SimplicialHoTT.Expanded.frontend_sound

-- SimplicialHoTT.Interpretation.InterpretFunext
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Funext.interpretedType
  SimplicialHoTT.KanUniverseTower.Funext.interpretedType_mem
  SimplicialHoTT.KanUniverseTower.Funext.interpret
  SimplicialHoTT.KanUniverseTower.Funext.interpret_mem
  SimplicialHoTT.KanUniverseTower.Funext.interpret_tp
  SimplicialHoTT.Funext.interpretedType
  SimplicialHoTT.Funext.interpretedType_mem
  SimplicialHoTT.Funext.interpret
  SimplicialHoTT.Funext.interpret_mem
  SimplicialHoTT.Funext.interpret_tp

-- SimplicialHoTT.Interpretation.InterpretUnivalence
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Univalence.target_eq
  SimplicialHoTT.KanUniverseTower.Univalence.target_mem
  SimplicialHoTT.KanUniverseTower.Univalence.function_mem
  SimplicialHoTT.KanUniverseTower.Univalence.closedComparison
  SimplicialHoTT.KanUniverseTower.Univalence.closedComparison_tp
  SimplicialHoTT.KanUniverseTower.Univalence.comparison_mem
  SimplicialHoTT.KanUniverseTower.Univalence.applied_mem
  SimplicialHoTT.KanUniverseTower.Univalence.claim_mem
  SimplicialHoTT.KanUniverseTower.Univalence.comparisonType_mem
  SimplicialHoTT.KanUniverseTower.Univalence.univalenceType_mem
  SimplicialHoTT.KanUniverseTower.Univalence.wf
  SimplicialHoTT.KanUniverseTower.Univalence.sound
  SimplicialHoTT.KanUniverseTower.Univalence.witness_mem
  SimplicialHoTT.KanUniverseTower.Univalence.witnessAtPair_mem
  SimplicialHoTT.KanUniverseTower.Univalence.evaluated_eq
  SimplicialHoTT.KanUniverseTower.Univalence.evaluated_tp
  SimplicialHoTT.KanUniverseTower.Univalence.evaluated_apply
  SimplicialHoTT.KanUniverseTower.Univalence.eta_mem

-- SimplicialHoTT.Interpretation.InterpretedFrontend
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.agreement
  SimplicialHoTT.KanUniverseTower.Expanded.raw_mem
  SimplicialHoTT.KanUniverseTower.agreement
  SimplicialHoTT.Expanded.agreement

-- SimplicialHoTT.Interpretation.JApplications
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.FrontJ.transport_branch
  SimplicialHoTT.KanUniverseTower.FrontJ.transport_tp
  SimplicialHoTT.KanUniverseTower.FrontJ.transport_eq
  SimplicialHoTT.KanUniverseTower.FrontJ.proof_branch
  SimplicialHoTT.KanUniverseTower.FrontJ.transportProof_eq
  SimplicialHoTT.FrontJ.transport_eq
  SimplicialHoTT.FrontJ.transportProof_eq

-- SimplicialHoTT.Interpretation.JBridge
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.FrontJ.left_tp
  SimplicialHoTT.KanUniverseTower.FrontJ.right_tp
  SimplicialHoTT.KanUniverseTower.FrontJ.decode_pathTerm
  SimplicialHoTT.KanUniverseTower.FrontJ.decode_src
  SimplicialHoTT.KanUniverseTower.FrontJ.decode_tgt
  SimplicialHoTT.KanUniverseTower.FrontJ.path_tp
  SimplicialHoTT.KanUniverseTower.FrontJ.decode_refl
  SimplicialHoTT.KanUniverseTower.FrontJ.branch_tp
  SimplicialHoTT.KanUniverseTower.FrontJ.mem

-- SimplicialHoTT.Interpretation.JSubstitution
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.FrontJ.run_subst

-- SimplicialHoTT.Interpretation.LowerEquiv
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.LowerEquiv.arrow_mem
  SimplicialHoTT.KanUniverseTower.LowerEquiv.section_mem
  SimplicialHoTT.KanUniverseTower.LowerEquiv.laws_mem
  SimplicialHoTT.KanUniverseTower.LowerEquiv.second_mem
  SimplicialHoTT.KanUniverseTower.LowerEquiv.isEquiv_mem
  SimplicialHoTT.KanUniverseTower.LowerEquiv.mem

-- SimplicialHoTT.Interpretation.MixedPredicate
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.MixedPredicate.var_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.applyAt_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.composite_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.sectionBody_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.arrow_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.back_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.leftLaw_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.rightLaw_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.laws_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.secondInverse_mem
  SimplicialHoTT.KanUniverseTower.MixedPredicate.mem
  SimplicialHoTT.MixedPredicate.mem

-- SimplicialHoTT.Interpretation.ModelFunext
assert_standard_axioms
  SimplicialHoTT.Funext.derived_wf
  SimplicialHoTT.KanUniverseTower.Funext.derived
  SimplicialHoTT.KanUniverseTower.Funext.derived_tp
  SimplicialHoTT.KanUniverseTower.funext
  SimplicialHoTT.KanUniverseTower.funext_mem
  SimplicialHoTT.KanUniverseTower.funext_tp
  SimplicialHoTT.Funext.derived
  SimplicialHoTT.Funext.derived_tp

-- SimplicialHoTT.Interpretation.PathArgument
assert_standard_axioms
  SimplicialHoTT.KanLevelPair.pathDomain
  SimplicialHoTT.KanLevelPair.pathArgument
  SimplicialHoTT.KanLevelPair.pathArgument_over
  SimplicialHoTT.KanLevelPair.pathArgument_src
  SimplicialHoTT.KanLevelPair.pathArgument_tgt
  SimplicialHoTT.KanLevelPair.pathArgument_var
  SimplicialHoTT.KanLevelPair.comparison_body

-- SimplicialHoTT.Interpretation.PathEvaluation
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.transport_mem
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.isEquiv_mem
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.proof_mem
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.pair_mem

-- SimplicialHoTT.Interpretation.PathInputs
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.src
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.tgt
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.wk
  SimplicialHoTT.KanUniverseTower.Expanded.Inputs.underJ
  SimplicialHoTT.KanUniverseTower.Expanded.bound_inputs

-- SimplicialHoTT.Interpretation.PredicateTyping
assert_standard_axioms
  SimplicialHoTT.MixedPredicate.isEquiv_wf
  SimplicialHoTT.MixedPredicate.wf
  SimplicialHoTT.LowerEquiv.wf

-- SimplicialHoTT.Interpretation.ReflBranch
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.ReflBranch.ident_mem
  SimplicialHoTT.KanUniverseTower.ReflBranch.refl_mem
  SimplicialHoTT.KanUniverseTower.ReflBranch.pair_mem
  SimplicialHoTT.KanUniverseTower.ReflBranch.equiv_mem
  SimplicialHoTT.KanUniverseTower.ReflBranch.proof_mem

-- SimplicialHoTT.Interpretation.SimplicialAgreement
assert_standard_axioms
  SimplicialHoTT.Expanded.raw_wf
  SimplicialHoTT.Expanded.signature_wf
  SimplicialHoTT.Expanded.witness_wf
  SimplicialHoTT.KanUniverseTower.Expanded.interpret_tp
  SimplicialHoTT.KanUniverseTower.Expanded.agreement_at
  SimplicialHoTT.KanUniverseTower.Expanded.witnessValue
  SimplicialHoTT.KanUniverseTower.Expanded.witness_eq
  SimplicialHoTT.KanUniverseTower.witness_eq
  SimplicialHoTT.Expanded.agreement_at

-- SimplicialHoTT.Interpretation.SimplicialInterpretation
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.length_ok
  SimplicialHoTT.KanUniverseTower.core_sound
  SimplicialHoTT.KanUniverseTower.uaTerm
  SimplicialHoTT.KanUniverseTower.uaTerm_tp

-- SimplicialHoTT.NaturalModel.FromSquares
assert_standard_axioms
  SimplicialHoTT.strictPi
  SimplicialHoTT.strictSigma

-- SimplicialHoTT.Proposals.Displays
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.display_iff

-- SimplicialHoTT.Proposals.GeneratorLifts
assert_standard_axioms
  SimplicialHoTT.SimplicialLifts.choices_iff
  SimplicialHoTT.SimplicialLifts.Equipped.restrict_forget
  SimplicialHoTT.SimplicialLifts.horns_iff
  SimplicialHoTT.SimplicialLifts.boundaries_iff
  SimplicialHoTT.SimplicialLifts.enlarged_iff
  SimplicialHoTT.SimplicialLifts.restrictToHorns
  SimplicialHoTT.SimplicialLifts.restrictToHorns_forget
  SimplicialHoTT.SimplicialLifts.restrictToHorns_filler

-- SimplicialHoTT.Simplicial.Clan.Frobenius
assert_standard_axioms
  SimplicialHoTT.anodyne_pullback

-- SimplicialHoTT.Simplicial.Clan.Kan
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.kan

-- SimplicialHoTT.Simplicial.Clan.KanPolynomial
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.KanPolynomial.pair
  SimplicialHoTT.ClanPresentation.KanPolynomial.map_eq

-- SimplicialHoTT.Simplicial.Clan.SimplicialPi
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.ssetPi_horn_pullback
  SimplicialHoTT.ClanPresentation.ssetPi
  SimplicialHoTT.ClanPresentation.ssetPiAdjunction
  SimplicialHoTT.ClanPresentation.ssetPi_map_fibration
  SimplicialHoTT.ClanPresentation.ssetPi_fibration

-- SimplicialHoTT.Simplicial.Clan.SmallMapPi
assert_standard_axioms
  SimplicialHoTT.ClanPresentation.bounded_over_lifts
  SimplicialHoTT.ClanPresentation.bounded_pi_map
  SimplicialHoTT.ClanPresentation.ssetPi_map_fibration
  SimplicialHoTT.ClanPresentation.smallKan_pi_map

-- SimplicialHoTT.Simplicial.Homotopy.Whitehead
assert_standard_axioms
  SimplicialHoTT.Labelled.nonempty_biInverse_iff_weakEquivalence

-- SimplicialHoTT.Simplicial.PathTypes.NormalLift
assert_standard_axioms
  SimplicialHoTT.Labelled.NormalLift.exists_generic
  SimplicialHoTT.Labelled.NormalLift.start
  SimplicialHoTT.Labelled.NormalLift.over
  SimplicialHoTT.Labelled.NormalLift.uniform
  SimplicialHoTT.Labelled.NormalLift.normal

-- SimplicialHoTT.Simplicial.PathTypes.PathTerms
assert_standard_axioms
  SimplicialHoTT.Presentation.pathTerms
  SimplicialHoTT.Presentation.pathTerms_refl
  SimplicialHoTT.Presentation.pathTerms_subst

-- SimplicialHoTT.Simplicial.PathTypes.Vertical
assert_standard_axioms
  SimplicialHoTT.Vertical.endpoints_lifts
  SimplicialHoTT.Vertical.endpoints_fibration
  SimplicialHoTT.Vertical.bounded_endpoints
  SimplicialHoTT.Vertical.small_endpoints

-- SimplicialHoTT.Simplicial.Univalence.Deformation
assert_standard_axioms
  SimplicialHoTT.equivalenceExtension

-- SimplicialHoTT.Simplicial.Univalence.Glue
assert_standard_axioms
  SimplicialHoTT.Glue.square
  SimplicialHoTT.Glue.lift_proj
  SimplicialHoTT.Glue.lift_incl
  SimplicialHoTT.Glue.hom_ext
  SimplicialHoTT.Glue.trivial
  SimplicialHoTT.Glue.small

-- SimplicialHoTT.Simplicial.Univalence.Maps
assert_standard_axioms
  SimplicialHoTT.MapObject.ofDisplay

-- SimplicialHoTT.Simplicial.Univalence.PairFibration
assert_standard_axioms
  SimplicialHoTT.WitnessObject.pair_fibration

-- SimplicialHoTT.Simplicial.Univalence.Univalence
assert_standard_axioms
  SimplicialHoTT.WitnessObject.refl_weak

-- SimplicialHoTT.Simplicial.Univalence.UniverseKan
assert_standard_axioms
  SimplicialHoTT.Direct.universe_kan

-- SimplicialHoTT.Simplicial.Univalence.Witnesses
assert_standard_axioms
  SimplicialHoTT.WitnessObject.ofDisplay

-- SimplicialHoTT.Simplicial.Universe.Classification
assert_standard_axioms
  SimplicialHoTT.Labelled.universal_iff

-- SimplicialHoTT.Simplicial.Universe.Realignment
assert_standard_axioms
  SimplicialHoTT.Labelled.realign

-- SimplicialHoTT.Syntax.FrontendAgreement
assert_standard_axioms
  SimplicialHoTT.Expanded.type_eq
  SimplicialHoTT.Expanded.value_eq

-- SimplicialHoTT.Syntax.Funext.DerivedFunext
assert_standard_axioms
  SimplicialHoTT.Funext.Derivation.value_wf

-- SimplicialHoTT.Syntax.Funext.Formation
assert_standard_axioms
  SimplicialHoTT.Funext.happly_type_eq
  SimplicialHoTT.Funext.happly_eq
  SimplicialHoTT.Funext.funext_type_eq
  SimplicialHoTT.Funext.happly_type_wf
  SimplicialHoTT.Funext.happly_wf
  SimplicialHoTT.Funext.funext_type_wf

-- SimplicialHoTT.Syntax.Funext.UnivalenceInput
assert_standard_axioms
  SimplicialHoTT.Funext.Input.conversion
  SimplicialHoTT.Funext.Input.witness_wf

-- SimplicialHoTT.Univalence.CardinalFormers
assert_standard_axioms
  SimplicialHoTT.Classifier.kanFormers
  SimplicialHoTT.Classifier.pi_square
  SimplicialHoTT.Classifier.sigma_square

-- SimplicialHoTT.Univalence.CardinalIdentity
assert_standard_axioms
  SimplicialHoTT.Classifier.toKanLevel
  SimplicialHoTT.Classifier.small_endpoints

-- SimplicialHoTT.Univalence.EquivContract
assert_standard_axioms
  SimplicialHoTT.Operations.readIsEquiv
  SimplicialHoTT.Operations.readEquiv
  SimplicialHoTT.Operations.read_identityPair
  SimplicialHoTT.Operations.toEquiv_decode
  SimplicialHoTT.Operations.toEquiv_refl
  SimplicialHoTT.Operations.toEquiv'_refl
  SimplicialHoTT.Operations.comparison_commutes
  SimplicialHoTT.Operations.comparison_commutes'
  SimplicialHoTT.Operations.comparison_genericIso'_refl
  SimplicialHoTT.Bridge.isEquivFibre
  SimplicialHoTT.Bridge.classifies
  SimplicialHoTT.Bridge.comparison_weak

-- SimplicialHoTT.Univalence.EquivalenceInduction
assert_standard_axioms
  SimplicialHoTT.Operations.identityEquivalence_term
  SimplicialHoTT.Operations.identityEquivalence_anodyne
  SimplicialHoTT.Operations.identityEquivalence_parameters_anodyne
  SimplicialHoTT.Operations.equivalenceInduction
  SimplicialHoTT.Operations.equivalenceInduction_over
  SimplicialHoTT.Operations.equivalenceInduction_id
  SimplicialHoTT.Operations.equivalenceInductionWith
  SimplicialHoTT.Operations.equivalenceInductionWith_over
  SimplicialHoTT.Operations.equivalenceInductionWith_id

-- SimplicialHoTT.Univalence.EquivalenceNaturality
assert_standard_axioms
  SimplicialHoTT.Operations.interpretation

-- SimplicialHoTT.Univalence.HierarchyContract
assert_standard_axioms
  SimplicialHoTT.KanLevel.j_subst
  SimplicialHoTT.KanLevel.j_refl

-- SimplicialHoTT.Univalence.HigherCodePaths
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.ambient_codes
  SimplicialHoTT.FibrantDisplay.asTerm_tp
  SimplicialHoTT.FibrantDisplay.higherId_square
  SimplicialHoTT.FibrantDisplay.pathTerm_refl
  SimplicialHoTT.FibrantDisplay.higherId_subst

-- SimplicialHoTT.Univalence.HigherComparison
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.identityIso
  SimplicialHoTT.FibrantDisplay.identityIso_over
  SimplicialHoTT.FibrantDisplay.identityIso_refl
  SimplicialHoTT.KanLevelPair.bridge
  SimplicialHoTT.KanLevelPair.higherUnivalence
  SimplicialHoTT.Classifier.witnesses_small
  SimplicialHoTT.Levels.higherUnivalence

-- SimplicialHoTT.Univalence.HigherRec
assert_standard_axioms
  SimplicialHoTT.Classifier.higherRecursor

-- SimplicialHoTT.Univalence.JTransport
assert_standard_axioms
  SimplicialHoTT.UniverseJ.transported
  SimplicialHoTT.UniverseJ.transported_refl
  SimplicialHoTT.UniverseJ.codeTransport_refl
  SimplicialHoTT.Operations.transportTerm
  SimplicialHoTT.Operations.read_transport
  SimplicialHoTT.Operations.transportTerm_refl

-- SimplicialHoTT.Univalence.KanLevel
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.closed
  SimplicialHoTT.FibrantDisplay.instIsUniformSSetLiftTp
  SimplicialHoTT.FibrantDisplay.instIsNormalSSetLiftTp
  SimplicialHoTT.KanLevel.ops

-- SimplicialHoTT.Univalence.KanTower
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.toUHomSeq_length
  SimplicialHoTT.KanUniverseTower.Infinite.formers_self
  SimplicialHoTT.KanUniverseTower.formers_self

-- SimplicialHoTT.Univalence.MixedApplication
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.applyAt_eq
  SimplicialHoTT.FibrantDisplay.sectionValue_apply

-- SimplicialHoTT.Univalence.MixedEquivalence
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.composite_subst
  SimplicialHoTT.KanLevelPair.isEquivCode_subst

-- SimplicialHoTT.Univalence.MixedMaps
assert_standard_axioms
  SimplicialHoTT.FibrantDisplay.square
  SimplicialHoTT.FibrantDisplay.wk_x
  SimplicialHoTT.FibrantDisplay.wk_p
  SimplicialHoTT.FibrantDisplay.arr_subst
  SimplicialHoTT.FibrantDisplay.bodies_subst
  SimplicialHoTT.FibrantDisplay.readMap_x
  SimplicialHoTT.FibrantDisplay.readMap_subst

-- SimplicialHoTT.Univalence.MixedSections
assert_standard_axioms
  SimplicialHoTT.KanLevel.sectionCode_subst

-- SimplicialHoTT.Univalence.MixedUnivalence
assert_standard_axioms
  SimplicialHoTT.KanLevelPair.decode_terms
  SimplicialHoTT.KanLevelPair.univalenceTerm
  SimplicialHoTT.KanLevelPair.univalenceTerm_decode
  SimplicialHoTT.KanUniverseTower.Infinite.univalenceAt
  SimplicialHoTT.Levels.univalenceTerm_decode

-- SimplicialHoTT.Univalence.SimplicialTower
assert_standard_axioms
  SimplicialHoTT.KanUniverseTower.ofClassifiers
  SimplicialHoTT.Cutoffs.kanUniverseTower

-- SimplicialHoTT.Univalence.SimplicialUnivalence
assert_standard_axioms
  SimplicialHoTT.Bridge.ofFibrant_toWitnessObject
  SimplicialHoTT.Bridge.univalence
  SimplicialHoTT.Operations.weakEquivalence_refl_iff_comparison
  SimplicialHoTT.Operations.weakEquivalence_refl_iff
  SimplicialHoTT.Bridge.weakEquivalence_refl
  SimplicialHoTT.Bridge.ofFibrant
  SimplicialHoTT.Operations.nonempty_bridge_iff

-- SimplicialHoTT.Univalence.Successor
assert_standard_axioms
  SimplicialHoTT.Classifier.kanSuccessor

-- SimplicialHoTT.Univalence.TermEquations
assert_standard_axioms
  SimplicialHoTT.Operations.sectionValue_apply
  SimplicialHoTT.Operations.transportTerm_lam
  SimplicialHoTT.Operations.toEquiv_components

-- SimplicialHoTT.Univalence.UniverseCutoffs
assert_standard_axioms
  SimplicialHoTT.univCutoff_inaccessible
  SimplicialHoTT.univCutoff_strictMonoOn

-- SimplicialHoTT.Univalence.WitnessComparison
assert_standard_axioms
  SimplicialHoTT.Interpretation.compare'_decode
  SimplicialHoTT.Interpretation.toWitness'_over
  SimplicialHoTT.Interpretation.toWitness'_apply
  SimplicialHoTT.Interpretation.compare_natural
  SimplicialHoTT.Interpretation.compare'_natural
  SimplicialHoTT.Interpretation.compare_refl
  SimplicialHoTT.Interpretation.compare'_refl
  SimplicialHoTT.Interpretation.toWitness_isPullback
  SimplicialHoTT.Interpretation.toWitness'_isPullback
  SimplicialHoTT.Interpretation.genericIso'
  SimplicialHoTT.Interpretation.totalIso_natural
  SimplicialHoTT.Interpretation.genericIso
  SimplicialHoTT.Interpretation.classify_witness

-- SimplicialHoTTTest.DiscreteSets
assert_standard_axioms
  SimplicialHoTT.IsDiscreteSSet.of_adjunction
  SimplicialHoTT.IsDiscreteSSet.paths
  SimplicialHoTT.IsDiscreteSSet.fibration
  SimplicialHoTT.IsDiscreteSSet.isPullback_toVertices

-- SimplicialHoTTTest.DiscreteTower
assert_standard_axioms
  SimplicialHoTT.DiscreteTower.exists_isPullback
  SimplicialHoTT.DiscreteTower.level
  SimplicialHoTT.DiscreteTower.kanFormers
  SimplicialHoTT.DiscreteTower.kanSuccessor
  SimplicialHoTT.DiscreteTower.tower
  SimplicialHoTT.DiscreteTower.infiniteTower
  SimplicialHoTT.DiscreteTower.isEmpty_bridge
  SimplicialHoTT.DiscreteTower.isEmpty_bridge_infinite
  SimplicialHoTT.DiscreteTower.isEmpty_univalence
  SimplicialHoTT.DiscreteTower.exists_isEmpty_bridge
  SimplicialHoTT.DiscreteTower.bridge_independent
  SimplicialHoTT.DiscreteTower.univTower_sound

-- SimplicialHoTTTest.DiscreteUniverse
assert_standard_axioms
  SimplicialHoTT.DiscreteUniverse.isEmpty_witnessSemantics_of_not_injective
  SimplicialHoTT.DiscreteUniverse.isEmpty_witnessSemantics

-- SimplicialHoTTTest.SameUniverse
assert_standard_axioms
  SimplicialHoTT.SizeCheck.sameCtx
