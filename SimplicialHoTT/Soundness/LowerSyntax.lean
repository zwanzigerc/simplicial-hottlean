import SimplicialHoTT.Soundness.PredicateSyntax

/-! # The dependent sum of functions equipped with both inverse witnesses -/

open SynthLean SimplicialHoTT.MixedPredicate

namespace SimplicialHoTT.LowerEquiv

def equiv {χ : Type*} (A B : Expr χ) : Expr χ :=
  .sigma 0 0 (arrow 0 0 A B) (isEquiv 0 0 (shift A) (shift B) (.bvar 0))

end SimplicialHoTT.LowerEquiv
