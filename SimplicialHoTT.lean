/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Clan.ClanUniverses
import SimplicialHoTT.Clan.PiClan
import SimplicialHoTT.Direct.Agreement
import SimplicialHoTT.Direct.Closed
import SimplicialHoTT.Direct.Funext
import SimplicialHoTT.Direct.Hierarchy
import SimplicialHoTT.Direct.Soundness
import SimplicialHoTT.Direct.Univalence
import SimplicialHoTT.Interpretation.AbstractPath
import SimplicialHoTT.Interpretation.AppliedAgreement
import SimplicialHoTT.Interpretation.ClosedUnivalence
import SimplicialHoTT.Interpretation.CodeBinders
import SimplicialHoTT.Interpretation.CodeVariables
import SimplicialHoTT.Interpretation.FrontendUnivalence
import SimplicialHoTT.Interpretation.InterpretFunext
import SimplicialHoTT.Interpretation.InterpretUnivalence
import SimplicialHoTT.Interpretation.InterpretedFrontend
import SimplicialHoTT.Interpretation.JApplications
import SimplicialHoTT.Interpretation.JBridge
import SimplicialHoTT.Interpretation.JSubstitution
import SimplicialHoTT.Interpretation.LowerEquiv
import SimplicialHoTT.Interpretation.MixedPredicate
import SimplicialHoTT.Interpretation.ModelFunext
import SimplicialHoTT.Interpretation.OpenBinder
import SimplicialHoTT.Interpretation.PathArgument
import SimplicialHoTT.Interpretation.PathEvaluation
import SimplicialHoTT.Interpretation.PathInputs
import SimplicialHoTT.Interpretation.PredicateTyping
import SimplicialHoTT.Interpretation.ReflBranch
import SimplicialHoTT.Interpretation.ReflSubst
import SimplicialHoTT.Interpretation.SimplicialAgreement
import SimplicialHoTT.Interpretation.SimplicialInterpretation
import SimplicialHoTT.Interpretation.UnivalenceSyntax
import SimplicialHoTT.NaturalModel.Adapters
import SimplicialHoTT.NaturalModel.Composition
import SimplicialHoTT.NaturalModel.FromSquares
import SimplicialHoTT.NaturalModel.FromSuccessorSquares
import SimplicialHoTT.NaturalModel.Hurewicz
import SimplicialHoTT.NaturalModel.PolynomialCore
import SimplicialHoTT.NaturalModel.RestrictId
import SimplicialHoTT.NaturalModel.RestrictedRec
import SimplicialHoTT.NaturalModel.TowerFormers
import SimplicialHoTT.NaturalModel.UniverseTower
import SimplicialHoTT.Proposals.Displays
import SimplicialHoTT.Proposals.GeneratorLifts
import SimplicialHoTT.Simplicial.Clan.CardinalBounds
import SimplicialHoTT.Simplicial.Clan.CardinalPi
import SimplicialHoTT.Simplicial.Clan.Frobenius
import SimplicialHoTT.Simplicial.Clan.Kan
import SimplicialHoTT.Simplicial.Clan.KanPolynomial
import SimplicialHoTT.Simplicial.Clan.SimplicialFormers
import SimplicialHoTT.Simplicial.Clan.SimplicialPi
import SimplicialHoTT.Simplicial.Clan.SmallMapPi
import SimplicialHoTT.Simplicial.Clan.SmallPi
import SimplicialHoTT.Simplicial.Homotopy.Basic
import SimplicialHoTT.Simplicial.Homotopy.BiInverse
import SimplicialHoTT.Simplicial.Homotopy.Extension
import SimplicialHoTT.Simplicial.Homotopy.Frames
import SimplicialHoTT.Simplicial.Homotopy.InverseChange
import SimplicialHoTT.Simplicial.Homotopy.InverseData
import SimplicialHoTT.Simplicial.Homotopy.LeftExtension
import SimplicialHoTT.Simplicial.Homotopy.RightExtension
import SimplicialHoTT.Simplicial.Homotopy.TestFamily
import SimplicialHoTT.Simplicial.Homotopy.Whitehead
import SimplicialHoTT.Simplicial.Homotopy.WitnessComparison
import SimplicialHoTT.Simplicial.Homotopy.WitnessFibration
import SimplicialHoTT.Simplicial.Homotopy.WitnessSemantics
import SimplicialHoTT.Simplicial.Homotopy.WitnessSpace
import SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath
import SimplicialHoTT.Simplicial.PathTypes.NormalLift
import SimplicialHoTT.Simplicial.PathTypes.PathTerms
import SimplicialHoTT.Simplicial.PathTypes.SimplicialCylinder
import SimplicialHoTT.Simplicial.PathTypes.SimplicialIdentity
import SimplicialHoTT.Simplicial.PathTypes.Vertical
import SimplicialHoTT.Simplicial.PathTypes.VerticalFibration
import SimplicialHoTT.Simplicial.Univalence.Deformation
import SimplicialHoTT.Simplicial.Univalence.Glue
import SimplicialHoTT.Simplicial.Univalence.Horn
import SimplicialHoTT.Simplicial.Univalence.Maps
import SimplicialHoTT.Simplicial.Univalence.PairFibration
import SimplicialHoTT.Simplicial.Univalence.Univalence
import SimplicialHoTT.Simplicial.Univalence.UniverseKan
import SimplicialHoTT.Simplicial.Univalence.WitnessExtension
import SimplicialHoTT.Simplicial.Univalence.Witnesses
import SimplicialHoTT.Simplicial.Universe.Classification
import SimplicialHoTT.Simplicial.Universe.CodeBound
import SimplicialHoTT.Simplicial.Universe.LabelNames
import SimplicialHoTT.Simplicial.Universe.Presentation
import SimplicialHoTT.Simplicial.Universe.Pullback
import SimplicialHoTT.Simplicial.Universe.Realignment
import SimplicialHoTT.Simplicial.Universe.Unique
import SimplicialHoTT.Simplicial.Universe.Universe
import SimplicialHoTT.Syntax.FrontendAgreement
import SimplicialHoTT.Syntax.Funext.DerivedFunext
import SimplicialHoTT.Syntax.Funext.Formation
import SimplicialHoTT.Syntax.Funext.RawFunext
import SimplicialHoTT.Syntax.Funext.UnivalenceInput
import SimplicialHoTT.Syntax.Judgments
import SimplicialHoTT.Syntax.LowerSyntax
import SimplicialHoTT.Syntax.NormalForm
import SimplicialHoTT.Syntax.PredicateSyntax
import SimplicialHoTT.Syntax.RawFrontend
import SimplicialHoTT.Syntax.ReflSyntax
import SimplicialHoTT.Univalence.CardinalClassifier
import SimplicialHoTT.Univalence.CardinalFormers
import SimplicialHoTT.Univalence.CardinalIdentity
import SimplicialHoTT.Univalence.CodeEliminator
import SimplicialHoTT.Univalence.CodePathSquare
import SimplicialHoTT.Univalence.CodeRec
import SimplicialHoTT.Univalence.EquivContract
import SimplicialHoTT.Univalence.EquivalenceCode
import SimplicialHoTT.Univalence.EquivalenceInduction
import SimplicialHoTT.Univalence.EquivalenceNaturality
import SimplicialHoTT.Univalence.FamilyFormers
import SimplicialHoTT.Univalence.FunctionPairs
import SimplicialHoTT.Univalence.HierarchyContract
import SimplicialHoTT.Univalence.HigherCodePaths
import SimplicialHoTT.Univalence.HigherComparison
import SimplicialHoTT.Univalence.HigherRec
import SimplicialHoTT.Univalence.IdentityEquivalence
import SimplicialHoTT.Univalence.InterpretedComparison
import SimplicialHoTT.Univalence.JTransport
import SimplicialHoTT.Univalence.KanLevel
import SimplicialHoTT.Univalence.KanTower
import SimplicialHoTT.Univalence.MixedApplication
import SimplicialHoTT.Univalence.MixedEquivalence
import SimplicialHoTT.Univalence.MixedMaps
import SimplicialHoTT.Univalence.MixedSections
import SimplicialHoTT.Univalence.MixedUnivalence
import SimplicialHoTT.Univalence.RussellPaths
import SimplicialHoTT.Univalence.SimplicialFunctions
import SimplicialHoTT.Univalence.SimplicialSections
import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.SimplicialUnivalence
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.TermEquations
import SimplicialHoTT.Univalence.TermFamilies
import SimplicialHoTT.Univalence.ToEquiv
import SimplicialHoTT.Univalence.UniverseCutoffs
import SimplicialHoTT.Univalence.UniverseJ
import SimplicialHoTT.Univalence.WitnessComparison
import SimplicialHoTT.Univalence.WitnessFibre

/-!
# The univalent simplicial interpretation of HoTTLean

This file imports every module of the library `SimplicialHoTT`, a simplicial model of the type
theory of HoTTLean. Contexts are Kan complexes and displays are the Kan fibrations between them.
For each inaccessible cardinal κ, a labelled universe, itself a Kan complex, classifies the Kan
fibrations whose fibres in every simplicial degree have cardinality less than κ. Given a strictly
increasing sequence of inaccessible cardinals (`Cutoffs`), these universes form a tower with Π, Σ
and identity types, and HoTTLean's interpreter evaluates its syntax in the first four levels. The
interpretation is sound for the signature with one constant, which asserts univalence of the
bottom universe for the comparison `Identity.toEquiv₀₀` of HoTTLean's frontend. The constant
denotes a witness obtained by proving that the comparison, defined by identity elimination, has a
left and a right inverse up to homotopy over pairs of codes. Function extensionality, derived in
the syntax from this constant, is interpreted as well.

The results for this tower are quantified over the sequence of cardinals; the existence of such a
sequence is not asserted, and Lean does not provide one. The interpreter needs only four of the
cardinals, and Lean provides four inaccessible cardinals in `Cardinal.{4}`: the results for the
tower at these cutoffs have no hypotheses (`Direct.Closed`). Both are cases of theorems over towers
of universe levels in Kan complexes (`KanUniverseTower`), whose explicit hypothesis is a univalence
criterion for the bottom level (`Bridge`).

Module and declaration names are relative to `SimplicialHoTT`.

## Organization

* `Clan`: Π-clans presented in an ambient category, and their universes.
* `Simplicial`: the Π-clan of Kan complexes; the labelled universe, its classification and
  realignment; path types; bi-invertible maps over a base; Kan fibrancy and univalence of the
  labelled universe.
* `NaturalModel`: towers of HoTTLean universes, and Π, Σ and identity types from polynomial and
  Hurewicz data.
* `Univalence`: universe levels and towers of levels in Kan complexes, without size conditions;
  classifiers at variable cutoffs as instances of them, the tower and its type formers, and the
  comparison defined by identity elimination with its inverses; four inaccessible cutoffs in one
  universe, which need no hypothesis.
* `Syntax`: HoTTLean expressions for the frontend comparison and for function extensionality,
  their judgmental normal forms, and the statement of soundness.
* `Interpretation`: HoTTLean's interpretation on the tower and its agreement with the semantic
  constructions.
* `Direct`: the results for the classifiers given by the labelled universes themselves, at any
  sequence of cutoffs and, with no hypotheses, at the four cutoffs that Lean provides.
* `Proposals`: discrete lifting data against the Kan–Quillen generators, part of a proposal; no
  module outside `Proposals` uses them.

## Main results

* `Labelled.universal_iff`, `Labelled.realign`: classification and strict realignment of small
  Kan fibrations.
* `ClanPresentation.ssetPi_map_fibration`: the dependent product along a Kan fibration preserves
  fibrations in the slice.
* `equivalenceExtension`, `Direct.universe_kan`: equivalence extension, and the labelled universe
  is a Kan complex.
* `WitnessObject.pair_fibration`, `WitnessObject.refl_weak`: the object of bi-inverse data over
  pairs of codes is a Kan fibration over them, and its reflexivity section is a weak equivalence.
* `Direct.univalence`: the comparison defined by identity elimination is bi-invertible over pairs
  of codes.
* `KanUniverseTower.frontend_sound`: soundness for the univalence signature over any tower of
  universe levels in Kan complexes of the length that the syntax needs. The explicit hypothesis is
  the univalence criterion at level 0 (`Bridge`): the object of bi-inverse data over the pairs of
  codes exists, is a Kan fibration over them, and its reflexivity section is a weak equivalence.
* `Direct.toEquiv_agreement`, `Direct.frontend_sound`, `Direct.univalence_value`: for the labelled
  universes at any sequence of cutoffs, the interpreted frontend comparison is the semantic one,
  the interpretation is sound for the univalence signature, and the univalence constant denotes the
  semantic witness.
* `Direct.funext₀₀`: for the same universes, the interpretation of the function extensionality term
  derived from univalence.
* `Direct.univ_toEquiv_agreement`, `Direct.univ_frontend_sound`, `Direct.univ_univalence_value`,
  `Direct.univFunext₀₀`: the results of the two preceding items with no hypotheses, for the labelled
  universes at the inaccessible cardinals `Cardinal.univ.{i, 4}`, `i < 4`.

## References

The model uses Google DeepMind's PaperLib for the Kan–Quillen model structure and dependent
products of presheaves. It also uses Tau Ceti, Mathlib and the syntax and semantics of HoTTLean.
`THIRD_PARTY.md` gives the revisions, modifications and license texts.
-/
