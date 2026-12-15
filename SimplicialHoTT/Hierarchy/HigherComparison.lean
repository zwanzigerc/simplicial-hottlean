import SimplicialHoTT.Geometry.Univalence
import SimplicialHoTT.Hierarchy.HigherRec
import SimplicialHoTT.Hierarchy.MixedEquivalence
import SimplicialHoTT.Equiv.EquivContract

/-!
# Change the domain of the J-defined comparison to the higher identity type

The upper universe decodes the identity of two lower codes as an object
isomorphic over the pair of codes to the ordinary simplicial path object.
Use that isomorphism to move both inverse maps and both homotopies.
-/

noncomputable section
open CategoryTheory Limits ClanPresentation
open Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
namespace Classifier
open UniverseJ
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
  (e : D.model.UHom F.model) (hμ : μ.IsInaccessible)

abbrev identitySpace := (F.model.ext (D.higherId F e hμ)).obj
abbrev identityPair := (F.model.disp (D.higherId F e hμ)).hom

def identityIso : D.identitySpace F e hμ ≅ P D.base :=
  (KanPolynomial.ambient F.universeOf (D.higherId F e hμ)).isoIsPullback _ _
    (D.higherId_square F e hμ)

theorem identityIso_over :
    (D.identityIso F e hμ).hom ≫ prod.lift (p₀ D.base) (p₁ D.base) =
      D.identityPair F e hμ :=
  (KanPolynomial.ambient F.universeOf (D.higherId F e hμ)).isoIsPullback_hom_snd _ _
    (D.higherId_square F e hμ)

theorem identityIso_refl :
    refl D.base ≫ (D.identityIso F e hμ).inv ≫ (F.model.var (D.higherId F e hμ)).hom =
      ((F.idIntro hμ).refl e.asTm e.U_pb.w).hom := by
  have w : (D.identityIso F e hμ).hom ≫ D.pathTerm F e hμ =
      (F.model.var (D.higherId F e hμ)).hom :=
    (KanPolynomial.ambient F.universeOf (D.higherId F e hμ)).isoIsPullback_hom_fst _ _
      (D.higherId_square F e hμ)
  erw [← w, Iso.inv_hom_id_assoc, pathTerm_refl]

variable {Y : SSet.{v}} (q : Y ⟶ D.base ⨯ D.base) (j : P D.base ⟶ Y)

def transferSource :
    BiInverse (prod.lift (p₀ D.base) (p₁ D.base)) q j ≃
    BiInverse (D.identityPair F e hμ) q ((D.identityIso F e hμ).hom ≫ j) :=
  (biInverseCongr (D.identityIso F e hμ) (Iso.refl _) (D.identityIso_over F e hμ)
    (Category.id_comp _) (Category.comp_id _).symm).symm

end Classifier

theorem Classifier.witnesses_small {κ : Cardinal.{v}} (D : Classifier κ)
    (hκ : κ.IsInaccessible) (b : Bridge (D.ops hκ)) : KanBelow κ b.witnesses.pair :=
  (D.classify _).mpr ⟨_, _, b.classifies⟩

variable {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)

namespace Direct

def bridgeAt : Bridge ((classifier κ hκ).ops hκ) where
  witnesses := witnesses hκ

/-- The actual J comparison is bi-invertible over the pair of codes. -/
def univalence : BiInverse (classifier κ hκ |>.ops hκ).codePaths.p
    ((classifier κ hκ |>.ops hκ).p (classifier κ hκ |>.ops hκ).interpretation.equivCode)
    (classifier κ hκ |>.ops hκ).comparison.hom :=
  (bridgeAt hκ).univalence

end Direct

namespace Levels

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)

abbrev sourceCode := L.low.higherId L.high e L.hμ
abbrev higherSource := L.low.identityPair L.high e L.hμ

/-- Both recursions use the upper identity eliminator with a lower motive. -/
def operations : Operations.{v} :=
  { L.low.ops L.hκ with recursor := L.low.higherRecursor L.high e L.hμ }

abbrev targetCode := (L.operations e).interpretation.equivCode

/-- The lower witness family and the semantic criterion are independent of J. -/
def bridge (b : Bridge (L.low.ops L.hκ)) : Bridge (L.operations e) :=
  ⟨b.witnesses⟩

def higherMap := (L.low.identityIso L.high e L.hμ).hom ≫ (L.operations e).comparison.hom

def higherUnivalence (b : Bridge (L.low.ops L.hκ)) :
    BiInverse (L.higherSource e) (L.low.pairMap (L.targetCode e)) (L.higherMap e) :=
  L.low.transferSource L.high e L.hμ _ _ (L.bridge e b).univalence

end Levels

#print axioms Classifier.witnesses_small
#print axioms Direct.bridgeAt
#print axioms Direct.univalence
#print axioms Levels.higherUnivalence

end SimplicialHoTT
