/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.FromSquares
import SimplicialHoTT.Simplicial.Clan.KanPolynomial
import SimplicialHoTT.Simplicial.Clan.SmallMapPi

/-!
# Polynomial Π and Σ for a small-map classifier

A `Presentation` is a universe on the Kan complexes of `SSet.{v + 1}` whose classified maps are
exactly the small Kan fibrations, the Kan fibrations with `v`-small fibres (`SmallKan`). For
presentations `D`, `F` and `G`, we build HoTTLean's polymorphic Π- and Σ-types with domains in
`D`, families in `F` and values in `G`. Use the chosen extensions of the universal families.
Choose the classifier of each generic projection once: by `pi_square`, `G` classifies the
polynomial functor of `D` applied to the projection of `F`, which
`SimplicialHoTT.Simplicial.Clan.KanPolynomial` computes as a simplicial dependent product, and by
`sigma_square` it classifies the composite of the two generic displays. HoTTLean then supplies
substitution and computation for every particular context.

## Main definitions

* `Presentation`: a universe on Kan complexes whose classified maps are the small Kan fibrations.
* `Presentation.universeOf`: its universe as a HoTTLean `StructuredUniverse`.
* `Presentation.polynomialPi`, `Presentation.polynomialSigma`: structured polymorphic Π and Σ.
* `Presentation.pi`, `Presentation.sigma`: the corresponding unstructured Π and Σ.

## Main results

* `Presentation.pi_square`, `Presentation.sigma_square`: the generic Π and Σ arrows are classified
  by the target presentation.

## Implementation notes

The universe of a presentation is an `AlgebraicUniverse`, the notion of Hua–Xu, Definition 4.1:
a display with chosen pullbacks. It carries no further algebra structure.

## References

* J. Hua, Y. Xu, *Polynomial functors in π-clans for the semantics of type theory*,
  arXiv:2602.05689.
-/

noncomputable section
open CategoryTheory Model Model.StructuredUniverse
open SimplicialHoTT.ClanPresentation SimplicialHoTT.ClanPresentation.KanPolynomial
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

/-- A universe on the Kan complexes of `SSet.{v + 1}` whose classified maps are exactly the small
Kan fibrations, those with `v`-small fibres. Any two presentations therefore have precisely the
same principal class of displays. -/
structure Presentation where
  /-- The universe: a Kan fibration between Kan complexes, with chosen pullbacks. -/
  family : AlgebraicUniverse KanDisplay.{v + 1}
  /-- A map of Kan complexes is a pullback of the universal family `family.tp` exactly when its
  underlying map is a small Kan fibration. -/
  principal {E B : Kan.{v + 1}} (p : E ⟶ B) : Classified family p ↔ SmallKan p.hom

namespace Presentation

variable (D F G : Presentation.{v})

/-- The universe of the presentation as a HoTTLean `StructuredUniverse` on Kan contexts, with the
same chosen pullbacks. -/
def universeOf : StructuredUniverse KanDisplay.{v + 1} where
  Tm := D.family.Tm
  Ty := D.family.Ty
  tp := D.family.tp
  ext := D.family.ext
  var := D.family.var
  disp := D.family.disp
  disp_pullback := D.family.cartesian
  morphismProperty := D.family.display

/-- The maps classified by `universeOf` are exactly the small Kan fibrations. -/
theorem classifies {E B : Kan.{v + 1}} (p : E ⟶ B) :
    ClassifiedBy p D.universeOf ↔ SmallKan p.hom := D.principal p

/-- The universal family is a small Kan fibration. -/
lemma small_tp : SmallKan D.universeOf.tp.hom :=
  (D.classifies _).mp ⟨_, _, IsPullback.id_horiz _⟩

/-- Each display map `disp A` of the universe is a small Kan fibration. -/
theorem small_disp {Γ : Kan.{v + 1}} (A : Γ ⟶ D.universeOf.Ty) :
    SmallKan (D.universeOf.disp A).hom :=
  smallKan_baseChange (ambient _ A) D.small_tp

/-- The presentation `G` classifies the arrow `D.universeOf.Ptp.map F.universeOf.tp` that
HoTTLean's `PolymorphicPi` uses. By `map_eq`, this arrow is the dependent product along the
projection of `D` of a change of base of the projection of `F`, as a morphism in the slice. -/
theorem pi_square :
    ClassifiedBy (D.universeOf.Ptp.map F.universeOf.tp) G.universeOf := by
  rw [G.classifies, map_eq]
  exact smallKan_pi_map _ _ D.small_tp
    (smallKan_baseChange (constantMap_cartesian _ _) F.small_tp)

/-- The presentation `G` classifies the arrow `D.universeOf.compP F.universeOf` that HoTTLean's
`PolymorphicSigma` uses. This arrow is a composite of the two displays obtained by extending the
context of dependent codes. -/
theorem sigma_square :
    ClassifiedBy (D.universeOf.compP F.universeOf) G.universeOf := by
  apply (G.classifies _).mpr
  exact smallKan_comp _ _ (F.small_disp (D.universeOf.compB F.universeOf))
    (D.small_disp (D.universeOf.compA F.universeOf))

/-- HoTTLean's structured polymorphic Π-types with domains in `D`, families in `F` and values in
`G`, from a chosen classifying square for `pi_square`. -/
def polynomialPi : StructuredUniverse.PolymorphicPi D.universeOf F.universeOf G.universeOf :=
  piOfSquare _ _ _ (D.pi_square F G)

/-- HoTTLean's structured polymorphic Σ-types with first components in `D`, second components in
`F` and values in `G`, from a chosen classifying square for `sigma_square`. -/
def polynomialSigma : StructuredUniverse.PolymorphicSigma D.universeOf F.universeOf G.universeOf :=
  sigmaOfSquare _ _ _ (D.sigma_square F G)

/-- The unstructured polymorphic Π-types of `polynomialPi` (see `pi_adapter`). -/
def pi : UnstructuredUniverse.PolymorphicPi D.universeOf.toUnstructuredUniverse
    F.universeOf.toUnstructuredUniverse G.universeOf.toUnstructuredUniverse :=
  strictPi _ _ _ (D.pi_square F G)

/-- The unstructured polymorphic Σ-types of `polynomialSigma` (see `sigma_adapter`). -/
def sigma : UnstructuredUniverse.PolymorphicSigma D.universeOf.toUnstructuredUniverse
    F.universeOf.toUnstructuredUniverse G.universeOf.toUnstructuredUniverse :=
  strictSigma _ _ _ (D.sigma_square F G)

/-- By definition, `pi` is the unstructured form of `polynomialPi`. -/
theorem pi_adapter : D.pi F G = (D.polynomialPi F G).toUnstructured := rfl
/-- By definition, `sigma` is the unstructured form of `polynomialSigma`. -/
theorem sigma_adapter : D.sigma F G = (D.polynomialSigma F G).toUnstructured := rfl

end Presentation

end SimplicialHoTT
