import SimplicialHoTT.NaturalModel.Adapters

/-!
# Interpret generic classifying squares in HoTTLean

Only the imports and ambient polynomial assumptions depend on the Lean
version. Everything after the marked line uses HoTTLean's public interface.
-/
noncomputable section
open CategoryTheory Model
namespace SimplicialHoTT
variable {Ctx : Type*} [Category Ctx] {R : MorphismProperty Ctx}
  [StructuredUniverse.HasPolynomials R]

-- Shared with upstream
variable (M N T : StructuredUniverse R)

/-- A generic family is classified by the target universe. -/
def ClassifiedBy {E B : Ctx} (p : E ⟶ B) (T : StructuredUniverse R) : Prop :=
  ∃ (χ : B ⟶ T.Ty) (t : E ⟶ T.Tm), IsPullback t p T.tp χ

def piOfSquare (h : ClassifiedBy (M.Ptp.map N.tp) T) :
    StructuredUniverse.PolymorphicPi M N T where
  Pi := h.choose
  lam := h.choose_spec.choose
  Pi_pullback := h.choose_spec.choose_spec

def sigmaOfSquare (h : ClassifiedBy (M.compP N) T) :
    StructuredUniverse.PolymorphicSigma M N T where
  Sig := h.choose
  pair := h.choose_spec.choose
  Sig_pullback := h.choose_spec.choose_spec

def strictPi (h : ClassifiedBy (M.Ptp.map N.tp) T) :
    UnstructuredUniverse.PolymorphicPi M.toUnstructuredUniverse
      N.toUnstructuredUniverse T.toUnstructuredUniverse :=
  (piOfSquare M N T h).toUnstructured

def strictSigma (h : ClassifiedBy (M.compP N) T) :
    UnstructuredUniverse.PolymorphicSigma M.toUnstructuredUniverse
      N.toUnstructuredUniverse T.toUnstructuredUniverse :=
  (sigmaOfSquare M N T h).toUnstructured

#print axioms strictPi
#print axioms strictSigma
end SimplicialHoTT
