/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Univalence.Univalence
import SimplicialHoTT.Simplicial.Univalence.PairFibration
import SimplicialHoTT.Univalence.CardinalClassifier
import SimplicialHoTT.Univalence.HigherComparison

/-!
# The direct presentation: classifiers, witnesses and univalence at an inaccessible

The type formers and the interpretation of HoTTLean are defined for any tower of Kan levels
(`KanUniverseTower`), the interpretation of the univalence constant with a `Bridge` at level 0.
Classifiers at the cutoffs (`Classifier`), whose code spaces need only be isomorphic to the labelled
universe, give such towers (`Cutoffs.kanUniverseTower` and its truncations). The direct presentation
takes the labelled universe itself. For an inaccessible cardinal κ, the classifier
`Direct.classifier κ` has as code space the labelled universe `Labelled.universeSet κ κ.ord.ToType`,
whose n-simplices are κ-small Kan fibrations over `Δ[n]` presented as families of labels, the labels
being the elements of the initial ordinal of κ, and as display its universal family. The object of
bi-inverse data between the families classified by two codes is a Kan fibration over the pairs of
codes, and its reflexivity section is a weak equivalence (`Direct.witnesses`). By the univalence
criterion of `Bridge`, the comparison defined by identity elimination is then bi-invertible over the
pairs of codes (`Direct.univalence`).

## Main definitions

* `Direct.classifier`: the direct classifier at an inaccessible cardinal.
* `Direct.witnesses`: the object of bi-inverse data with its two geometric properties.
* `Direct.bridgeAt`: the resulting bridge for the operations of the direct classifier.

## Main results

* `Direct.univalence`: bi-inverse data over the pairs of codes for the comparison defined by
  identity elimination.
-/

noncomputable section

section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Direct

/-- The object representing bi-invertible maps between the families classified by two codes of
the labelled universe at an inaccessible κ (`WitnessObject.ofDisplay`), with its two geometric
properties: its projection to the pairs of codes is a Kan fibration
(`WitnessObject.pair_fibration`), and its reflexivity section is a weak equivalence
(`WitnessObject.refl_weak`). -/
def witnesses {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    WitnessSemantics (Labelled.universal κ).proj where
  toWitnessObject := WitnessObject.ofDisplay _
  fibration := by
    have := Labelled.kan_projection κ κ.ord.ToType
    exact WitnessObject.pair_fibration _
  weak := (WitnessObject.ofDisplay _).refl_weak hκ

end Direct
end SimplicialHoTT
end

section
open CategoryTheory Limits HomotopicalAlgebra Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Direct

/-- The direct classifier at an inaccessible κ: the labelled universe with labels in the initial
ordinal of κ, and its universal family. Its code space is a Kan complex by `universe_kan`, it
classifies exactly the degreewise κ-small Kan fibrations by `Labelled.universal_iff`, and its
isomorphism with the labelled universe is the identity. -/
def classifier (κ : Cardinal.{v}) (h : κ.IsInaccessible) : Classifier κ where
  base := Labelled.universeSet κ κ.ord.ToType
  total := (Labelled.universal κ).total
  p := (Labelled.universal κ).proj
  fibrant := universe_kan h
  classify f := Labelled.universal_iff κ f
  codesIso := Iso.refl _

end Direct
end SimplicialHoTT
end

section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)

namespace Direct

/-- The bridge at an inaccessible κ: the object of bi-inverse data `witnesses hκ`, used by the
univalence criterion for the operations of the direct classifier. -/
def bridgeAt : Bridge ((classifier κ hκ).ops hκ) where
  witnesses := witnesses hκ

/-- The actual J comparison is bi-invertible over the pair of codes. The comparison is the map
from the path space of the code space to the total space of the interpreted family of
equivalences over the pairs of codes, given by the two identity eliminations of
`Identity.toEquiv₀₀`. It has a left and a right inverse over the pairs of codes, with homotopies
over them from the two composites to the identities. -/
def univalence : BiInverse (classifier κ hκ |>.ops hκ).codePaths.p
    ((classifier κ hκ |>.ops hκ).p (classifier κ hκ |>.ops hκ).interpretation.equivCode)
    (classifier κ hκ |>.ops hκ).comparison.hom :=
  (bridgeAt hκ).univalence

end Direct

end SimplicialHoTT
end
