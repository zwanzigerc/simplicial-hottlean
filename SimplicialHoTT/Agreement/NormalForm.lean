import SimplicialHoTT.Agreement.ReflSyntax
import SimplicialHoTT.Soundness.LowerSyntax

/-! # The two nested identity eliminations in the frontend comparison -/

open SynthLean
namespace SimplicialHoTT.Expanded
open MixedPredicate
variable {χ : Type*}

def transport (x y p : Expr χ) : Expr χ :=
  .lam 0 0 (.el x) (.idRec 1 0 (shift x) (.el (.bvar 1)) (.bvar 0) (shift y) (shift p))

def motive (x : Expr χ) : Expr χ :=
  isEquiv 0 0 (.el (shift (shift x))) (.el (.bvar 1))
    (transport (shift (shift x)) (.bvar 1) (.bvar 0))

def transportProof (x y p : Expr χ) : Expr χ :=
  .idRec 1 0 x (motive x) (ReflBranch.proof (.el x) (ReflBranch.ident (.el x))) y p

def pair (x y p : Expr χ) : Expr χ :=
  .pair 0 0 (isEquiv 0 0 (shift (.el x)) (shift (.el y)) (.bvar 0))
    (transport x y p) (transportProof x y p)

def paths : Expr χ := .Id 1 (.univ 0) (.bvar 1) (.bvar 0)
def body : Expr χ := .lam 1 0 paths (pair (.bvar 2) (.bvar 1) (.bvar 0))

def normal : Expr χ :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) body)

def normalType : Expr χ :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0)
    (arrow 1 0 paths (LowerEquiv.equiv (.el (.bvar 1)) (.el (.bvar 0)))))

end SimplicialHoTT.Expanded
