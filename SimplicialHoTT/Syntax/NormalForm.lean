/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.ReflSyntax
import SimplicialHoTT.Syntax.LowerSyntax

/-!
# The two nested identity eliminations in the frontend comparison

HoTTLean expressions for the comparison of paths with equivalences and for its type. With `U₀`
the universe of types of level 0 (`.univ 0`) and `El` the decoding of codes (`.el`), the comparison
`Expanded.normal` is `λ (A B : U₀) (p : A = B), (transport p, t p)`, where `t p` proves that
`transport p : El A → El B` is an equivalence, and its type `Expanded.normalType` is
`Π (A B : U₀), A = B → El A ≃ El B`. Both components are defined by identity elimination on `p`,
and the two eliminations are nested: the motive of the second, `isEquiv (transport q)`, contains
the first. `SimplicialHoTT.Syntax.FrontendAgreement` proves that the elaborated value and type of
HoTTLean's `Identity.toEquiv₀₀` (`Expanded.raw`, `Expanded.rawType`) are judgmentally equal to
`Expanded.normal` and `Expanded.normalType`.

## Main definitions

* `Expanded.transport`: transport along a path between codes.
* `Expanded.transportProof`: the proof, by identity elimination, that transport is an equivalence.
* `Expanded.pair`: the equivalence induced by a path.
* `Expanded.normal`, `Expanded.normalType`: the comparison and its type.
-/

open SynthLean
namespace SimplicialHoTT.Expanded
open MixedPredicate
variable {χ : Type*}

/-- Transport along a path `p : x = y` between codes in `U₀`: the function `El x → El y` that
sends `a` to the identity elimination on `p` with motive `El` and reflexivity case `a`. -/
def transport (x y p : Expr χ) : Expr χ :=
  .lam 0 0 (.el x) (.idRec 1 0 (shift x) (.el (.bvar 1)) (.bvar 0) (shift y) (shift p))

/-- The motive `isEquiv (transport x z q)` of the second identity elimination, in the context
extended by a code `z` and a path `q : x = z`. -/
def motive (x : Expr χ) : Expr χ :=
  isEquiv 0 0 (.el (shift (shift x))) (.el (.bvar 1))
    (transport (shift (shift x)) (.bvar 1) (.bvar 0))

/-- The proof that `transport x y p` is an equivalence, by identity elimination on `p` with motive
`motive x` and reflexivity case `ReflBranch.proof`, whose two inverses are identities. -/
def transportProof (x y p : Expr χ) : Expr χ :=
  .idRec 1 0 x (motive x) (ReflBranch.proof (.el x) (ReflBranch.ident (.el x))) y p

/-- The equivalence `El x ≃ El y` induced by a path `p : x = y`: transport along `p` paired with
`transportProof x y p`. -/
def pair (x y p : Expr χ) : Expr χ :=
  .pair 0 0 (isEquiv 0 0 (shift (.el x)) (shift (.el y)) (.bvar 0))
    (transport x y p) (transportProof x y p)

/-- In the context of two codes `A` and `B` in `U₀`, their identity type `A = B`, a type of
level 1. -/
def paths : Expr χ := .Id 1 (.univ 0) (.bvar 1) (.bvar 0)
/-- In the context of two codes `A` and `B` in `U₀`, the function `λ (p : A = B), pair A B p`. -/
def body : Expr χ := .lam 1 0 paths (pair (.bvar 2) (.bvar 1) (.bvar 0))

/-- The comparison `λ (A B : U₀) (p : A = B), pair A B p` of paths with equivalences, judgmentally
equal to the elaborated value of `Identity.toEquiv₀₀` (`Expanded.value_eq`). -/
def normal : Expr χ :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) body)

/-- The type `Π (A B : U₀), A = B → El A ≃ El B` of the comparison, judgmentally equal to the
elaborated type of `Identity.toEquiv₀₀` (`Expanded.type_eq`). -/
def normalType : Expr χ :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0)
    (arrow 1 0 paths (LowerEquiv.equiv (.el (.bvar 1)) (.el (.bvar 0)))))

end SimplicialHoTT.Expanded
