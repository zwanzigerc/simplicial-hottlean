/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CardinalClassifier

/-!
# Polynomial Π and Σ with independent source levels

Let `D`, `F` and `G` be classifiers at cutoffs κ, μ and ν. In HoTTLean's polynomial formulation,
a Π-structure with domains in `D`, families in `F` and products in `G` is a pullback square
exhibiting the image of the display of `F` under the polynomial functor of `D` as a pullback of
the display of `G`; a Σ-structure is such a square for the composite of the two displays at the
generic pair of codes. With the polynomial functors of
`ClanPresentation.KanPolynomial.polynomials`, given by the dependent product of simplicial sets,
both generic maps are Kan fibrations with fewer than ν simplices over each simplex of their base
whenever ν is inaccessible, κ ≤ ν and μ ≤ ν. Hence `G` classifies them (`Classifier.pi_square`,
`Classifier.sigma_square`) at any inaccessible upper bound of the two cutoffs. The squares give
the polynomial structures, and HoTTLean's conversions give the unstructured formers used by the
hierarchy of universes. Both are the formers of `KanFormers` for the displays of the three
classifiers (`Classifier.kanFormers`).

## Main definitions

* `Classifier.polynomialPi`, `Classifier.polynomialSigma`: the polynomial Π- and Σ-structures on
  the structured universes of `D`, `F` and `G`.
* `Classifier.pi`, `Classifier.sigma`: the corresponding formers on the unstructured universes.

## Main results

* `Classifier.small_disp`: the display maps of the context extensions of the universe of `D` are
  κ-small Kan fibrations.
* `Classifier.pi_square`, `Classifier.sigma_square`: `G` classifies the generic maps for Π and Σ.
* `Classifier.kanFormers`: the two squares as `KanFormers` of the displays of `D`, `F` and `G`.
-/

noncomputable section
open CategoryTheory Model Model.StructuredUniverse
open SimplicialHoTT.ClanPresentation SimplicialHoTT.ClanPresentation.KanPolynomial
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Classifier
universe v
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) (G : Classifier ν)

lemma small_disp {Γ : Kan.{v}} (A : Γ ⟶ D.model.Ty) :
    KanBelow κ (D.model.disp A).hom :=
  KanBelow.baseChange (KanPolynomial.ambient D.universeOf A) D.small

variable (hν : ν.IsInaccessible) (l : κ ≤ ν) (r : μ ≤ ν)
include hν l r

theorem pi_square :
    ClassifiedBy (D.universeOf.Ptp.map F.universeOf.tp) G.universeOf := by
  rw [G.principal, map_eq]
  exact KanBelow.pi_map hν _ _ (D.small.mono l)
    (KanBelow.baseChange (constantMap_cartesian _ _) (F.small.mono r))

theorem sigma_square :
    ClassifiedBy (D.universeOf.compP F.universeOf) G.universeOf :=
  (G.principal _).mpr (KanBelow.comp hν _ _
    ((F.small_disp (D.universeOf.compB F.universeOf)).mono r)
    ((D.small_disp (D.universeOf.compA F.universeOf)).mono l))

/-- The squares of `pi_square` and `sigma_square`: Π and Σ from the displays of `D` and `F` into
the display of `G`, for ν inaccessible with κ ≤ ν and μ ≤ ν. -/
theorem kanFormers : KanFormers D.toFibrantDisplay F.toFibrantDisplay G.toFibrantDisplay :=
  ⟨D.pi_square F G hν l r, D.sigma_square F G hν l r⟩

/-- The polynomial Π-structure with domains in `D`, families in `F` and products in `G`, for ν
inaccessible with κ ≤ ν and μ ≤ ν, given by a choice of the classifying square whose existence is
`pi_square`. -/
def polynomialPi : StructuredUniverse.PolymorphicPi D.universeOf F.universeOf G.universeOf :=
  (D.kanFormers F G hν l r).polynomialPi

/-- The polynomial Σ-structure with first components in `D`, second components in `F` and sums
in `G`, for ν inaccessible with κ ≤ ν and μ ≤ ν, given by a choice of the classifying square whose
existence is `sigma_square`. -/
def polynomialSigma : StructuredUniverse.PolymorphicSigma D.universeOf F.universeOf G.universeOf :=
  (D.kanFormers F G hν l r).polynomialSigma

/-- The Π-former on the unstructured universes of `D`, `F` and `G` given by `polynomialPi`. -/
def pi : UnstructuredUniverse.PolymorphicPi D.model F.model G.model :=
  (D.kanFormers F G hν l r).pi

/-- The Σ-former on the unstructured universes of `D`, `F` and `G` given by
`polynomialSigma`. -/
def sigma : UnstructuredUniverse.PolymorphicSigma D.model F.model G.model :=
  (D.kanFormers F G hν l r).sigma

end SimplicialHoTT.Classifier
