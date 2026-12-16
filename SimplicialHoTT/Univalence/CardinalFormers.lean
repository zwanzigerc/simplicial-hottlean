import SimplicialHoTT.Univalence.CardinalClassifier

/-!
# Polynomial Π and Σ with independent source levels

Use the previous slice polynomial and HoTTLean's conversions. Classify
the two generic maps at any inaccessible upper bound of the input sizes.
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

def polynomialPi : StructuredUniverse.PolymorphicPi D.universeOf F.universeOf G.universeOf :=
  piOfSquare _ _ _ (D.pi_square F G hν l r)

def polynomialSigma : StructuredUniverse.PolymorphicSigma D.universeOf F.universeOf G.universeOf :=
  sigmaOfSquare _ _ _ (D.sigma_square F G hν l r)

def pi : UnstructuredUniverse.PolymorphicPi D.model F.model G.model :=
  (D.polynomialPi F G hν l r).toUnstructured

def sigma : UnstructuredUniverse.PolymorphicSigma D.model F.model G.model :=
  (D.polynomialSigma F G hν l r).toUnstructured

end SimplicialHoTT.Classifier
