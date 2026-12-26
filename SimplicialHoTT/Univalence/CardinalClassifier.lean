/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.CardinalPi
import SimplicialHoTT.Simplicial.Universe.CodeBound
import SimplicialHoTT.Univalence.KanLevel

/-!
# Labelled simplicial classifiers at variable cutoffs

A classifier at a cardinal κ (`Classifier κ`) is a map of simplicial sets `p : total ⟶ base`,
with `base` a Kan complex, whose pullbacks are exactly the Kan fibrations with fewer than κ
simplices over each simplex of their base (`KanBelow κ`), together with an isomorphism of
`base` with the simplicial set `Labelled.universeSet κ κ.ord.ToType` of κ-small labelled Kan
fibrations over standard simplices. `Direct.classifier` constructs one at each inaccessible
cardinal from the labelled universe. At an inaccessible cardinal, a classifier is a Kan level
(`Classifier.toKanLevel`) with squares for Π, Σ and the next universe (`Classifier.kanFormers`,
`Classifier.kanSuccessor`), and its type formers, identity types and hierarchy of universes are
those defined for Kan levels.

A classifier gives HoTTLean's unstructured universe on all simplicial sets with display `p` and
the chosen pullbacks as context extensions (`Classifier.ambient`). It restricts to Kan contexts
(`Classifier.closed`), which gives a structured universe on Kan complexes whose display is a Kan
fibration (`Classifier.universeOf`). These are the constructions of `FibrantDisplay` for the
classifying map (`Classifier.toFibrantDisplay`). The classifier classifies exactly the κ-small Kan
fibrations between Kan complexes (`Classifier.principal`).

## Main definitions

* `Classifier κ`: a classifier of κ-small Kan fibrations whose simplicial set of codes is
  isomorphic to the labelled universe at κ.
* `Classifier.toFibrantDisplay`: the classifying map as a fibrant display.
* `Classifier.family`: the classifier as an `AlgebraicUniverse` for the Π-clan of Kan complexes
  presented by `ClanPresentation.kan`.
* `Classifier.ambient`: the unstructured universe on all simplicial sets with display `p`.
* `Classifier.universeOf`, `Classifier.model`: the structured universe on Kan complexes, and its
  underlying unstructured universe.

## Main results

* `Classifier.small`: the classifying map is itself a κ-small Kan fibration.
* `Classifier.principal`: a map of Kan complexes is classified by `Classifier.universeOf` if and
  only if it is a κ-small Kan fibration.
* `Classifier.codes_lt`: for inaccessible cardinals κ < μ, the simplicial set of codes has fewer
  than μ simplices in each degree.
* `KanBelow.mono`: κ-small Kan fibrations are μ-small for κ ≤ μ.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v
/-- A classifier of κ-small Kan fibrations: a map `p` into a Kan complex whose pullbacks are
exactly the Kan fibrations with fewer than κ simplices over each simplex of their base, together
with an isomorphism of its base with the labelled universe at κ. -/
structure Classifier (κ : Cardinal.{v}) where
  /-- The base of the classifying map: the simplicial set of codes. -/
  base : SSet.{v}
  /-- The total space of the classifying map. -/
  total : SSet.{v}
  /-- The classifying map. -/
  p : total ⟶ base
  /-- The simplicial set of codes is a Kan complex. -/
  fibrant : SSet.KanComplex base
  /-- A map of simplicial sets is a κ-small Kan fibration if and only if it is a pullback of
  `p`. -/
  classify {X Y : SSet.{v}} (f : X ⟶ Y) :
    KanBelow κ f ↔ ∃ (a : Y ⟶ base) (b : X ⟶ total), IsPullback b f p a
  /-- An isomorphism of the simplicial set of codes with the simplicial set of κ-small labelled
  Kan fibrations over standard simplices, labelled in a type of cardinality κ. -/
  codesIso : base ≅ Labelled.universeSet κ κ.ord.ToType

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ)

theorem small : KanBelow κ D.p :=
  (D.classify D.p).mpr ⟨_, _, IsPullback.id_horiz _⟩

/-- The classifying map as a fibrant display: a Kan fibration by `small`, onto a Kan complex. -/
abbrev toFibrantDisplay : FibrantDisplay.{v} where
  base := D.base
  total := D.total
  p := D.p
  fibrant := D.fibrant
  fibration := D.small.1

/-- The classifier as an `AlgebraicUniverse` for the Π-clan of Kan complexes and Kan fibrations
presented in simplicial sets by `ClanPresentation.kan`: its display is `p`, and its context
extensions are the chosen pullbacks of simplicial sets. -/
def family : AlgebraicUniverse KanDisplay.{v} :=
  D.toFibrantDisplay.family

/-- HoTTLean's unstructured universe on all simplicial sets with display `p`, whose context
extensions are the chosen pullbacks. -/
def ambient := displayOf D.p

theorem closed : D.ambient.Closed fibrantContexts :=
  D.toFibrantDisplay.closed

/-- The structured universe on Kan complexes obtained by restricting `ambient` to Kan contexts;
its display `p` is a Kan fibration. -/
def universeOf : StructuredUniverse KanDisplay.{v} :=
  D.toFibrantDisplay.universeOf

/-- The unstructured universe on Kan complexes underlying `universeOf`. -/
abbrev model := D.universeOf.toUnstructuredUniverse

theorem principal {X Y : Kan.{v}} (f : X ⟶ Y) :
    ClassifiedBy f D.universeOf ↔ KanBelow κ f.hom :=
  (kan.classified_iff D.p D.fibrant ((fibration_iff _).mp D.small.1) f).trans
    (D.classify f.hom).symm

theorem codes_lt (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)
    (n : SimplexCategoryᵒᵖ) : Cardinal.mk (D.base.obj n) < μ := by
  rw [Cardinal.mk_congr (D.codesIso.app n).toEquiv]
  exact Labelled.code_lt hκ hμ lt (Cardinal.mk_ord_toType κ) n

end Classifier

theorem KanBelow.mono {κ μ : Cardinal.{v}} {X Y : SSet.{v}} {p : X ⟶ Y}
    (h : KanBelow κ p) (le : κ ≤ μ) : KanBelow μ p :=
  ⟨h.1, fun n b => (h.2 n b).trans_le le⟩

end SimplicialHoTT
