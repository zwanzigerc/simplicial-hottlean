/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.SimplicialFunctions
import SimplicialHoTT.Simplicial.Clan.KanPolynomial
import SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath
import SimplicialHoTT.Simplicial.PathTypes.VerticalFibration
import SimplicialHoTT.NaturalModel.FromSquares
import SimplicialHoTT.NaturalModel.FromSuccessorSquares

/-!
# Fibrant displays, Kan levels and their formers

The interfaces of one universe level in simplicial sets, of the type formers between levels, of a
successor level and of a pair of levels. No size condition enters: the displays are Kan fibrations
onto Kan complexes, and each further structure is a square that classifies a generic map.

Every square is a proposition, and every choice is made once, inside a generic construction
(`classifiedPath` for path types, `piOfSquare` and `sigmaOfSquare` for Π and Σ,
`ofSuccessorSquares` for Russell embeddings). A path type, a former or an embedding is therefore a
function of the displays alone: two levels with definitionally equal displays have definitionally
equal operations, whatever proofs of their squares are given.

## Main definitions

* `kanTerminal`: the terminal simplicial set as the chosen terminal Kan context.
* `FibrantDisplay`: a Kan fibration onto a Kan complex. It gives HoTTLean's universe on all
  simplicial sets (`ambient`), its restriction to Kan contexts (`universeOf`, `model`) and the
  Hurewicz cleavage of the display (`liftTp`).
* `KanFormers L M N`: the squares that classify the generic maps of Π and Σ with domains in `L`,
  families in `M` and results in `N`; `KanFormers.pi`, `KanFormers.sigma`.
* `KanSuccessor L M`: the display of `L` is a pullback of the display of `M`, and the codes of `L`
  are the terms of a closed type of `M`; `KanSuccessor.toUHom` is the Russell embedding of the
  chosen squares.
* `KanLevel`: a fibrant display with the square that classifies the endpoint map of its vertical
  paths. Its path type (`pathType`), identity types (`idIntro`) and J (`ambientElim`, `idElim`) are
  defined from that square. With formers into itself it gives `Operations` (`KanLevel.ops`).
* `KanLevelPair`: two levels with the four `KanFormers` that a pair of levels uses, without Russell
  squares: every lemma about a pair takes the embedding of the lower universe into the higher one
  as a parameter.

## Main results

* `FibrantDisplay.closed`: the ambient universe of a fibrant display restricts to Kan contexts.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- Choose the ambient terminal simplicial set as a Kan context. -/
scoped instance kanTerminal : ChosenTerminal Kan.{v} where
  terminal := ⟨⊤_ SSet, kan.terminalObj⟩
  isTerminal := IsTerminal.ofUniqueHom
    (fun X => ObjectProperty.homMk (terminal.from X.obj))
    (fun _ _ => ObjectProperty.hom_ext _ (terminalIsTerminal.hom_ext _ _))

/-- A Kan fibration onto a Kan complex: the display of a universe level, without size
condition. -/
structure FibrantDisplay where
  /-- The simplicial set of codes. -/
  base : SSet.{v}
  /-- The simplicial set of terms. -/
  total : SSet.{v}
  /-- The display, sending a term to its code. -/
  p : total ⟶ base
  /-- The codes form a Kan complex. -/
  fibrant : SSet.KanComplex base
  /-- The display is a Kan fibration. -/
  fibration : Fibration p

attribute [instance] FibrantDisplay.fibration

namespace FibrantDisplay
variable (D : FibrantDisplay.{v})

/-- The display as an algebraic universe for the Π-clan of Kan complexes presented by
`ClanPresentation.kan`: its display is `p`, and its context extensions are the chosen pullbacks of
simplicial sets. -/
def family : AlgebraicUniverse KanDisplay.{v} :=
  kan.asUniverse D.p D.fibrant ((fibration_iff _).mp D.fibration)

/-- HoTTLean's unstructured universe on all simplicial sets with display `p`, whose context
extensions are the chosen pullbacks. -/
def ambient := displayOf D.p

/-- The ambient universe restricts to Kan contexts: its types and terms are Kan complexes, and so
are its context extensions of Kan complexes. -/
theorem closed : D.ambient.Closed fibrantContexts where
  terms := D.family.Tm.property
  types := D.family.Ty.property
  extension h A := kan.domain h
    (kan.baseChange (D.ambient.disp_pullback A) D.family.display)

/-- The structured universe on Kan complexes obtained by restricting `ambient` to Kan contexts;
its display `p` is a Kan fibration. -/
def universeOf : StructuredUniverse KanDisplay.{v} where
  toUnstructuredUniverse := D.closed.restrict
  morphismProperty := D.family.display

/-- The unstructured universe on Kan complexes underlying `universeOf`. -/
abbrev model := D.universeOf.toUnstructuredUniverse

/-- The cleavage `cleavage` of the Kan fibration `p` for the simplicial cylinder: chosen lifts of
homotopies into the base with a given lift at time 0. -/
def liftTp : cylinder.Hurewicz D.ambient.tp :=
  cleavage D.p

/-- The lifts of `liftTp` are stable under reindexing of the context. -/
instance instIsUniformSSetLiftTp : D.liftTp.IsUniform :=
  cleavage_uniform D.p

/-- Under `liftTp`, constant homotopies lift to constant ones. -/
instance instIsNormalSSetLiftTp : D.liftTp.IsNormal :=
  cleavage_normal D.p

end FibrantDisplay

open Model.StructuredUniverse in
/-- Π- and Σ-types with domains in `L`, families in `M` and results in `N`: the generic maps of Π
and of Σ are classified by `N`. In a tower, `L`, `M` and `N` are levels `i`, `j` and any `k` with
`i, j ≤ k`. Only the existence of the squares is asserted; `polynomialPi` and `polynomialSigma`
choose them. -/
structure KanFormers (L M N : FibrantDisplay.{v}) : Prop where
  /-- The generic map of Π is classified by `N`. -/
  pi_square : ClassifiedBy (L.universeOf.Ptp.map M.universeOf.tp) N.universeOf
  /-- The generic map of Σ is classified by `N`. -/
  sigma_square : ClassifiedBy (L.universeOf.compP M.universeOf) N.universeOf

namespace KanFormers
variable {L M N : FibrantDisplay.{v}} (F : KanFormers L M N)

/-- The polynomial Π-structure of the chosen classifying square (`piOfSquare`). -/
def polynomialPi : StructuredUniverse.PolymorphicPi L.universeOf M.universeOf N.universeOf :=
  piOfSquare _ _ _ F.pi_square

/-- The polynomial Σ-structure of the chosen classifying square (`sigmaOfSquare`). -/
def polynomialSigma :
    StructuredUniverse.PolymorphicSigma L.universeOf M.universeOf N.universeOf :=
  sigmaOfSquare _ _ _ F.sigma_square

/-- The Π-former on the unstructured universes given by `polynomialPi`. -/
def pi : UnstructuredUniverse.PolymorphicPi L.model M.model N.model :=
  F.polynomialPi.toUnstructured

/-- The Σ-former on the unstructured universes given by `polynomialSigma`. -/
def sigma : UnstructuredUniverse.PolymorphicSigma L.model M.model N.model :=
  F.polynomialSigma.toUnstructured

end KanFormers

/-- `M` is a successor of `L`: the display of `L` is a pullback of the display of `M`, and the
codes of `L` are the terms of a closed type of `M`. Only the existence of the squares is asserted;
`toUHom` chooses them. -/
structure KanSuccessor (L M : FibrantDisplay.{v}) : Prop where
  /-- The display of `L` is classified by `M`. -/
  type_square : ClassifiedBy L.model.tp M.universeOf
  /-- The codes of `L`, over the point, are classified by `M`. -/
  code_square : ClassifiedBy (ChosenTerminal.isTerminal.from L.model.Ty) M.universeOf

/-- The Russell embedding of the chosen successor squares (`ofSuccessorSquares`). -/
def KanSuccessor.toUHom {L M : FibrantDisplay.{v}} (h : KanSuccessor L M) :
    UnstructuredUniverse.UHom L.model M.model :=
  ofSuccessorSquares _ _ h.type_square h.code_square

/-- A universe level in Kan complexes: a fibrant display that classifies the endpoint map of its
own vertical paths. Only the existence of the square is asserted; `pathType` chooses it. -/
structure KanLevel extends FibrantDisplay.{v} where
  /-- The endpoint map of the vertical paths of `p` is a pullback of `p`. -/
  endpoints_square : ∃ (χ : pullback p p ⟶ base) (t : Vertical.paths p ⟶ total),
    IsPullback t (Vertical.endpoints p) p χ

attribute [coe] KanLevel.toFibrantDisplay

/-- A level is a fibrant display. -/
instance : CoeOut KanLevel.{v} FibrantDisplay.{v} := ⟨KanLevel.toFibrantDisplay⟩

namespace KanLevel
open Model.UnstructuredUniverse
variable (L : KanLevel.{v}) (M : FibrantDisplay.{v})

/-- HoTTLean's path type for `ambient`: the path type of `a` and `b` is the classifying map of the
endpoint square at `(a, b)` (`classifiedPath`). -/
def pathType : PathType cylinder L.ambient :=
  let sq := L.endpoints_square
  classifiedPath L.ambient sq.choose sq.choose_spec.choose sq.choose_spec.choose_spec

/-- Identity types and reflexivity on Kan contexts: the restriction of those of `pathType`. -/
def idIntro : PolymorphicIdIntro L.model L.model :=
  L.closed.introOn L.pathType.polymorphicIdIntro

/-- J on all simplicial contexts for the identity types of `pathType`, with motives in the ambient
universe of `M`, from the cleavages of both displays. -/
def ambientElim : PolymorphicIdElim L.pathType.polymorphicIdIntro M.ambient :=
  L.pathType.polymorphicIdElim L.liftTp M.ambient M.liftTp

/-- J on Kan contexts for `idIntro`, with motives in `M`: the restriction of `ambientElim`. The
motive can lie at a smaller or larger level. -/
def idElim : PolymorphicIdElim L.idIntro M.model :=
  L.closed.elimOn M.closed L.pathType.polymorphicIdIntro (L.ambientElim M)

/-- The level as a display with path types. -/
def toPathDisplay : PathDisplay.{v} :=
  ⟨L.total, L.base, L.p, L.fibration, L.closed, L.pathType⟩

/-- The operations of a level with Π and Σ into itself: its path display, the formers `F`, and
path induction on codes by `UniverseJ.standard`. -/
def ops (F : KanFormers L L L) : Operations.{v} where
  D := L.toPathDisplay
  pi := F.pi
  sigma := F.sigma
  recursor := @UniverseJ.standard _ L.ambient L.fibration

end KanLevel

/-- Two levels with the Π- and Σ-types used between them: within each level, and with domains or
families in the lower level and results in the higher one. No Russell embedding is part of the
data: every lemma about a pair takes the embedding `e : P.low.model.UHom P.high.model` as a
parameter. -/
structure KanLevelPair where
  /-- The lower level. -/
  low : KanLevel.{v}
  /-- The higher level. -/
  high : KanLevel.{v}
  /-- Π and Σ within the lower level. -/
  low_formers : KanFormers low low low
  /-- Π and Σ within the higher level. -/
  high_formers : KanFormers high high high
  /-- Π and Σ with domains in the higher level and families in the lower one, in the higher. -/
  down_formers : KanFormers high low high
  /-- Π and Σ with domains in the lower level and families in the higher one, in the higher. -/
  up_formers : KanFormers low high high

namespace KanLevelPair
variable (P : KanLevelPair.{v})

/-- Π-types from a higher type to a lower family, in the higher universe. -/
abbrev down := P.down_formers.pi
/-- Π-types from a lower type to a higher family, in the higher universe. -/
abbrev up := P.up_formers.pi
/-- Σ-types of a higher type and a lower family, in the higher universe. -/
abbrev mixed := P.down_formers.sigma
/-- Σ-types within the higher universe. -/
abbrev same := P.high_formers.sigma
/-- Π-types within the higher universe. -/
abbrev upperPi := P.high_formers.pi
/-- The operations of the lower level. -/
abbrev lowOps : Operations.{v} := P.low.ops P.low_formers
/-- The operations of the higher level. -/
abbrev highOps : Operations.{v} := P.high.ops P.high_formers

end KanLevelPair

end SimplicialHoTT
