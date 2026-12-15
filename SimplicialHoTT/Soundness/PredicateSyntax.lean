import HoTTLean.Model.Unstructured.Interpretation

/-!
# The isEquiv predicate in HoTTLean syntax

The two inverse functions are bound separately. The left section law
quantifies over the source, the right over the target.
-/

open SynthLean

namespace SimplicialHoTT.MixedPredicate
variable {χ : Type*}

def shift (t : Expr χ) : Expr χ := t.subst Expr.wk

def arrow (i j : Nat) (A B : Expr χ) : Expr χ :=
  .pi i j A (shift B)

/-- In the context extended by x, each app annotation lives under a further binder. -/
def sectionLaw (i j : Nat) (A B f g : Expr χ) : Expr χ :=
  .pi i i A (.Id i (shift A)
    (.app j i (shift (shift A)) (shift g)
      (.app i j (shift (shift B)) (shift f) (.bvar 0)))
    (.bvar 0))

def laws (i j : Nat) (A B f g h : Expr χ) : Expr χ :=
  .sigma i j (sectionLaw i j A B f g) (shift (sectionLaw j i B A h f))

def secondInverse (i j : Nat) (A B f g : Expr χ) : Expr χ :=
  .sigma (max j i) (max i j) (arrow j i B A)
    (laws i j (shift A) (shift B) (shift f) (shift g) (.bvar 0))

def isEquiv (i j : Nat) (A B f : Expr χ) : Expr χ :=
  .sigma (max j i) (max (max j i) (max i j)) (arrow j i B A)
    (secondInverse i j (shift A) (shift B) (shift f) (.bvar 0))

def predicate (A B f : Expr χ) : Expr χ := isEquiv 1 0 A B f

end SimplicialHoTT.MixedPredicate
