import SimplicialHoTT.Soundness.PredicateSyntax

/-! # The four components of the reflexivity branch in isEquiv₀₀_transport₀ -/

open SynthLean
namespace SimplicialHoTT.ReflBranch
open MixedPredicate
variable {χ : Type*}

def ident (A : Expr χ) : Expr χ := .lam 0 0 A (.bvar 0)
def refl (A : Expr χ) : Expr χ := .lam 0 0 A (.refl 0 (.bvar 0))

/-- The parameter f in the pair annotations is transport along reflexivity. -/
def proof (A f : Expr χ) : Expr χ :=
  .pair 0 0 (secondInverse 0 0 (shift A) (shift A) (shift f) (.bvar 0)) (ident A)
    (.pair 0 0 (laws 0 0 (shift A) (shift A) (shift f) (shift (ident A)) (.bvar 0)) (ident A)
      (.pair 0 0 (shift (sectionLaw 0 0 A A (ident A) f)) (refl A) (refl A)))

end SimplicialHoTT.ReflBranch
