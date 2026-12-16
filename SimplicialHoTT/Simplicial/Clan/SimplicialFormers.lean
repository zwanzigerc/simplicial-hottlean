import SimplicialHoTT.NaturalModel.FromSquares
import SimplicialHoTT.Simplicial.Clan.KanPolynomial
import SimplicialHoTT.Simplicial.Clan.SmallMapPi

/-!
# Polynomial Π and Σ for a small-map classifier

Use the chosen extensions of the universal families.
Choose the classifier of each generic projection once. HoTTLean then
supplies substitution and computation for every particular context.
-/

noncomputable section
open CategoryTheory Model Model.StructuredUniverse
open SimplicialHoTT.ClanPresentation SimplicialHoTT.ClanPresentation.KanPolynomial
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

/-- Both presentations have precisely this principal class of displays. -/
structure Presentation where
  family : AlgebraicUniverse KanDisplay.{v+1}
  principal {E B : Kan.{v+1}} (p : E ⟶ B) : Classified family p ↔ SmallKan p.hom

namespace Presentation

variable (D F G : Presentation.{v})

def universeOf : StructuredUniverse KanDisplay.{v+1} where
  Tm := D.family.Tm
  Ty := D.family.Ty
  tp := D.family.tp
  ext := D.family.ext
  var := D.family.var
  disp := D.family.disp
  disp_pullback := D.family.cartesian
  morphismProperty := D.family.display

theorem classifies {E B : Kan.{v+1}} (p : E ⟶ B) :
    ClassifiedBy p D.universeOf ↔ SmallKan p.hom := D.principal p

lemma small_tp : SmallKan D.universeOf.tp.hom :=
  (D.classifies _).mp ⟨_, _, IsPullback.id_horiz _⟩

theorem small_disp {Γ : Kan.{v+1}} (A : Γ ⟶ D.universeOf.Ty) :
    SmallKan (D.universeOf.disp A).hom :=
  smallKan_baseChange (ambient _ A) D.small_tp

/-- The actual arrow used by PolymorphicPi is the dependent product of
a change of base of the second projection, as a morphism in the slice. -/
theorem pi_square :
    ClassifiedBy (D.universeOf.Ptp.map F.universeOf.tp) G.universeOf := by
  rw [G.classifies, map_eq]
  exact smallKan_pi_map _ _ D.small_tp
    (smallKan_baseChange (constantMap_cartesian _ _) F.small_tp)

/-- The actual arrow used by PolymorphicSigma is a composite of the
two displays obtained by extending the context of dependent codes. -/
theorem sigma_square :
    ClassifiedBy (D.universeOf.compP F.universeOf) G.universeOf := by
  apply (G.classifies _).mpr
  exact smallKan_comp _ _ (F.small_disp (D.universeOf.compB F.universeOf))
    (D.small_disp (D.universeOf.compA F.universeOf))

def polynomialPi : StructuredUniverse.PolymorphicPi D.universeOf F.universeOf G.universeOf :=
  piOfSquare _ _ _ (D.pi_square F G)

def polynomialSigma : StructuredUniverse.PolymorphicSigma D.universeOf F.universeOf G.universeOf :=
  sigmaOfSquare _ _ _ (D.sigma_square F G)

def pi : UnstructuredUniverse.PolymorphicPi D.universeOf.toUnstructuredUniverse
    F.universeOf.toUnstructuredUniverse G.universeOf.toUnstructuredUniverse :=
  strictPi _ _ _ (D.pi_square F G)

def sigma : UnstructuredUniverse.PolymorphicSigma D.universeOf.toUnstructuredUniverse
    F.universeOf.toUnstructuredUniverse G.universeOf.toUnstructuredUniverse :=
  strictSigma _ _ _ (D.sigma_square F G)

theorem pi_adapter : D.pi F G = (D.polynomialPi F G).toUnstructured := rfl
theorem sigma_adapter : D.sigma F G = (D.polynomialSigma F G).toUnstructured := rfl

end Presentation

end SimplicialHoTT
