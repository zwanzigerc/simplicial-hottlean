/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.Interpretation

/-!
# The `isEquiv` predicate in HoTTLean syntax

HoTTLean expressions for the bi-invertibility of a function `f : A → B`, with `A` of level `i`
and `B` of level `j`:
`isEquiv i j A B f = Σ (g : B → A) (h : B → A), (Π x, g (f x) = x) × (Π y, f (h y) = y)`.
The two inverse functions are bound separately. The left section law quantifies over the source,
the right over the target. The levels `i` and `j` may differ. The expressions use only Π, Σ and
identity types, with no constant standing for the predicate.

## Main definitions

* `MixedPredicate.shift`: weakening by one variable.
* `MixedPredicate.arrow`: the non-dependent function type.
* `MixedPredicate.sectionLaw`, `MixedPredicate.laws`: one section law, and both.
* `MixedPredicate.secondInverse`: the right inverse with both section laws, given `f` and a
  candidate left inverse.
* `MixedPredicate.isEquiv`: the predicate.
* `MixedPredicate.predicate`: the predicate with source of level 1 and target of level 0, as in
  the univalence statement.

## Implementation notes

Variables are de Bruijn indices, and `shift` moves an expression under one more binder. HoTTLean
annotates every application with its codomain family and every pair with the family of its second
component; these annotations are written out.
-/

open SynthLean

namespace SimplicialHoTT.MixedPredicate
variable {χ : Type*}

/-- Weakening by one variable: the expression `t` moved under one more binder, with every free
de Bruijn index increased by one. -/
def shift (t : Expr χ) : Expr χ := t.subst Expr.wk

/-- The non-dependent function type `A → B`, with `A` of level `i` and `B` of level `j`. -/
def arrow (i j : Nat) (A B : Expr χ) : Expr χ :=
  .pi i j A (shift B)

/-- The section law `Π (x : A), g (f x) = x` for `f : A → B` and `g : B → A`, with `A` of level
`i` and `B` of level `j`. In the context extended by `x`, each application annotation lives under
a further binder. -/
def sectionLaw (i j : Nat) (A B f g : Expr χ) : Expr χ :=
  .pi i i A (.Id i (shift A)
    (.app j i (shift (shift A)) (shift g)
      (.app i j (shift (shift B)) (shift f) (.bvar 0)))
    (.bvar 0))

/-- Both section laws for `f : A → B` and `g h : B → A`: the product type
`(Π x, g (f x) = x) × (Π y, f (h y) = y)`, a non-dependent Σ-type. -/
def laws (i j : Nat) (A B f g h : Expr χ) : Expr χ :=
  .sigma i j (sectionLaw i j A B f g) (shift (sectionLaw j i B A h f))

/-- Given `f : A → B` and `g : B → A`, the type `Σ (h : B → A), laws f g h`: a second inverse `h`
together with both section laws. -/
def secondInverse (i j : Nat) (A B f g : Expr χ) : Expr χ :=
  .sigma (max j i) (max i j) (arrow j i B A)
    (laws i j (shift A) (shift B) (shift f) (shift g) (.bvar 0))

/-- Bi-invertibility of `f : A → B`, with `A` of level `i` and `B` of level `j`: the type
`Σ (g : B → A) (h : B → A), (Π x, g (f x) = x) × (Π y, f (h y) = y)`. -/
def isEquiv (i j : Nat) (A B f : Expr χ) : Expr χ :=
  .sigma (max j i) (max (max j i) (max i j)) (arrow j i B A)
    (secondInverse i j (shift A) (shift B) (shift f) (.bvar 0))

/-- The predicate `isEquiv` with source of level 1 and target of level 0. In the univalence
statement the source is the identity type of two codes of the bottom universe and the target is
the type of equivalences between their decodings. -/
def predicate (A B f : Expr χ) : Expr χ := isEquiv 1 0 A B f

end SimplicialHoTT.MixedPredicate
