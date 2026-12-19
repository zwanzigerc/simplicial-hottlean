/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.HigherRec
import SimplicialHoTT.Univalence.MixedEquivalence
import SimplicialHoTT.Univalence.EquivContract

/-!
# Change the domain of the J-defined comparison to the higher identity type

The upper universe decodes the identity of two lower codes as an object isomorphic over the pair
of codes to the ordinary simplicial path object (`FibrantDisplay.identityIso`). We use that
isomorphism to move both inverse maps and both homotopies (`FibrantDisplay.transferSource`).

For a pair of Kan levels `L` and a Russell universe embedding `e` of the lower universe into the
upper one, `KanLevelPair.operations` takes both path inductions of the comparison of identities
with equivalences from the upper identity eliminator. Its comparison, with domain changed to the
total space of the higher identity type, is `KanLevelPair.higherMap`. A `Bridge` for the
operations of the lower level gives bi-inverse data for it over pairs of codes
(`KanLevelPair.higherUnivalence`). For classifiers, and for `L : Levels`, classifiers at
inaccessible cutoffs κ ≤ μ, these are the constructions at their displays, levels and pair of
levels.

## Main definitions

* `FibrantDisplay.identitySpace`, `FibrantDisplay.identityPair`: the total space of the higher
  identity type of pairs of lower codes, and its projection to the pairs of codes.
* `FibrantDisplay.identityIso`: the isomorphism of this total space with the path object of the
  simplicial set of lower codes.
* `FibrantDisplay.transferSource`: the transport of bi-inverse data along this isomorphism.
* `KanLevelPair.sourceCode`, `KanLevelPair.targetCode`: the higher identity type and the lower
  type of equivalences, over pairs of lower codes.
* `KanLevelPair.higherMap`, `KanLevelPair.higherUnivalence`: the comparison on the higher identity
  type and its bi-inverse data.
* `Classifier.identitySpace`, `Classifier.identityPair`, `Classifier.identityIso`,
  `Classifier.transferSource`, `Levels.sourceCode`, `Levels.targetCode`, `Levels.higherMap`,
  `Levels.higherUnivalence`: the same for classifiers and for `Levels`.

## Main results

* `FibrantDisplay.identityIso_over`, `FibrantDisplay.identityIso_refl`: the isomorphism lies over
  the pairs of codes, and its inverse takes constant paths to reflexivity.
* `Classifier.identityIso_over`, `Classifier.identityIso_refl`: the same for classifiers.
* `Classifier.witnesses_small`: the pair map of the witness object of a bridge is a κ-small Kan
  fibration.
-/

noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation
open SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace FibrantDisplay
open UniverseJ
variable (D : FibrantDisplay.{v}) (F : KanLevel.{v}) (e : D.model.UHom F.model)

/-- The total space of the higher identity type `higherId` over the pairs of codes of `D`. -/
abbrev identitySpace := (F.model.ext (D.higherId F e)).obj
/-- The projection of the total space of the higher identity type to the pairs of codes of
`D`. -/
abbrev identityPair := (F.model.disp (D.higherId F e)).hom

/-- The isomorphism of the total space of the higher identity type with the ordinary path object
of the simplicial set of codes of `D`, from the pullback square `higherId_square`; it lies over
the pairs of codes (`identityIso_over`). -/
def identityIso : D.identitySpace F e ≅ P D.base :=
  (KanPolynomial.ambient F.universeOf (D.higherId F e)).isoIsPullback _ _
    (D.higherId_square F e)

/-- The isomorphism `identityIso` lies over the pairs of codes. -/
theorem identityIso_over :
    (D.identityIso F e).hom ≫ prod.lift (p₀ D.base) (p₁ D.base) =
      D.identityPair F e :=
  (KanPolynomial.ambient F.universeOf (D.higherId F e)).isoIsPullback_hom_snd _ _
    (D.higherId_square F e)

/-- The inverse of `identityIso` takes constant paths to reflexivity. -/
theorem identityIso_refl :
    refl D.base ≫ (D.identityIso F e).inv ≫ (F.model.var (D.higherId F e)).hom =
      (F.idIntro.refl e.asTm e.U_pb.w).hom := by
  have w : (D.identityIso F e).hom ≫ D.pathTerm F e =
      (F.model.var (D.higherId F e)).hom :=
    (KanPolynomial.ambient F.universeOf (D.higherId F e)).isoIsPullback_hom_fst _ _
      (D.higherId_square F e)
  erw [← w, Iso.inv_hom_id_assoc, pathTerm_refl]

variable {Y : SSet.{v}} (q : Y ⟶ D.base ⨯ D.base) (j : P D.base ⟶ Y)

/-- Bi-inverse data for a map `j` out of the path object of the codes of `D`, over the pairs of
codes, correspond to bi-inverse data for its composite with `identityIso`, out of the total space
of the higher identity type. -/
def transferSource :
    BiInverse (prod.lift (p₀ D.base) (p₁ D.base)) q j ≃
    BiInverse (D.identityPair F e) q ((D.identityIso F e).hom ≫ j) :=
  (biInverseCongr (D.identityIso F e) (Iso.refl _) (D.identityIso_over F e)
    (Category.id_comp _) (Category.comp_id _).symm).symm

end FibrantDisplay

namespace KanLevelPair

variable (L : KanLevelPair.{v}) (e : L.low.model.UHom L.high.model)

/-- The higher identity type of two lower codes, a type of the upper universe over the pairs of
lower codes. -/
abbrev sourceCode := L.low.higherId L.high e
/-- The projection of the total space of the higher identity type to the pairs of lower codes. -/
abbrev higherSource := L.low.identityPair L.high e

/-- The operations of the lower level (`KanLevelPair.lowOps`), with path induction on codes given
by `FibrantDisplay.higherRecursor`: both recursions use the upper identity eliminator with a lower
motive. -/
def operations : Operations.{v} :=
  { L.lowOps with recursor := L.low.higherRecursor L.high e }

/-- The interpreted type of equivalences between two lower codes, a type of the lower universe
over the pairs of lower codes. -/
abbrev targetCode := (L.operations e).interpretation.equivCode

/-- A bridge for the operations of the lower level is one for `operations`, with the same witness
object: the lower witness family and the semantic criterion are independent of J. -/
def bridge (b : Bridge L.lowOps) : Bridge (L.operations e) :=
  ⟨b.witnesses⟩

/-- The comparison of `operations` with its domain changed by `FibrantDisplay.identityIso`: a map
from the total space of the higher identity type to the total space of the interpreted type of
equivalences. -/
def higherMap := (L.low.identityIso L.high e).hom ≫ (L.operations e).comparison.hom

/-- Bi-inverse data over the pairs of lower codes for `higherMap`, from a bridge for the
operations of the lower level. -/
def higherUnivalence (b : Bridge L.lowOps) :
    BiInverse (L.higherSource e) (L.low.pairMap (L.targetCode e)) (L.higherMap e) :=
  L.low.transferSource L.high e _ _ (L.bridge e b).univalence

end KanLevelPair

namespace Classifier
open UniverseJ
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
  (e : D.model.UHom F.model) (hμ : μ.IsInaccessible)

/-- The total space of the higher identity type `higherId` over the pairs of codes of `D`. -/
abbrev identitySpace := (F.model.ext (D.higherId F e hμ)).obj
/-- The projection of the total space of the higher identity type to the pairs of codes of
`D`. -/
abbrev identityPair := (F.model.disp (D.higherId F e hμ)).hom

/-- The isomorphism of the total space of the higher identity type with the ordinary path object
of the simplicial set of codes of `D`, from the pullback square `higherId_square`; it lies over
the pairs of codes (`identityIso_over`). -/
def identityIso : D.identitySpace F e hμ ≅ P D.base :=
  D.toFibrantDisplay.identityIso (F.toKanLevel hμ) e

theorem identityIso_over :
    (D.identityIso F e hμ).hom ≫ prod.lift (p₀ D.base) (p₁ D.base) =
      D.identityPair F e hμ :=
  D.toFibrantDisplay.identityIso_over (F.toKanLevel hμ) e

theorem identityIso_refl :
    refl D.base ≫ (D.identityIso F e hμ).inv ≫ (F.model.var (D.higherId F e hμ)).hom =
      ((F.idIntro hμ).refl e.asTm e.U_pb.w).hom :=
  D.toFibrantDisplay.identityIso_refl (F.toKanLevel hμ) e

variable {Y : SSet.{v}} (q : Y ⟶ D.base ⨯ D.base) (j : P D.base ⟶ Y)

/-- Bi-inverse data for a map `j` out of the path object of the codes of `D`, over the pairs of
codes, correspond to bi-inverse data for its composite with `identityIso`, out of the total space
of the higher identity type. -/
def transferSource :
    BiInverse (prod.lift (p₀ D.base) (p₁ D.base)) q j ≃
    BiInverse (D.identityPair F e hμ) q ((D.identityIso F e hμ).hom ≫ j) :=
  D.toFibrantDisplay.transferSource (F.toKanLevel hμ) e q j

end Classifier

theorem Classifier.witnesses_small {κ : Cardinal.{v}} (D : Classifier κ)
    (hκ : κ.IsInaccessible) (b : Bridge (D.ops hκ)) : KanBelow κ b.witnesses.pair :=
  (D.classify _).mpr ⟨_, _, b.classifies⟩

namespace Levels

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)

/-- The higher identity type of two lower codes, a type of the upper universe over the pairs of
lower codes. -/
abbrev sourceCode := L.low.higherId L.high e L.hμ
/-- The projection of the total space of the higher identity type to the pairs of lower codes. -/
abbrev higherSource := L.low.identityPair L.high e L.hμ

/-- The operations of the lower classifier (`Classifier.ops`), with path induction on codes given
by `Classifier.higherRecursor`: both recursions use the upper identity eliminator with a lower
motive. -/
def operations : Operations.{v} :=
  L.toKanLevelPair.operations e

/-- The interpreted type of equivalences between two lower codes, a type of the lower universe
over the pairs of lower codes. -/
abbrev targetCode := (L.operations e).interpretation.equivCode

/-- A bridge for the operations of the lower classifier is one for `operations`, with the same
witness object: the lower witness family and the semantic criterion are independent of J. -/
def bridge (b : Bridge (L.low.ops L.hκ)) : Bridge (L.operations e) :=
  L.toKanLevelPair.bridge e b

/-- The comparison of `operations` with its domain changed by `Classifier.identityIso`: a map from
the total space of the higher identity type to the total space of the interpreted type of
equivalences. -/
def higherMap := (L.low.identityIso L.high e L.hμ).hom ≫ (L.operations e).comparison.hom

/-- Bi-inverse data over the pairs of lower codes for `higherMap`, from a bridge for the
operations of the lower classifier. -/
def higherUnivalence (b : Bridge (L.low.ops L.hκ)) :
    BiInverse (L.higherSource e) (L.low.pairMap (L.targetCode e)) (L.higherMap e) :=
  L.toKanLevelPair.higherUnivalence e b

end Levels

end SimplicialHoTT
