/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.PredicateSyntax

/-!
# The four components of the reflexivity branch in `isEquiv₀₀_transport₀`

HoTTLean's `isEquiv₀₀_transport₀` proves by identity elimination that transport along a path is
an equivalence. In the reflexivity case transport computes to the identity function, and the
proof has four components: the identity as left inverse and as right inverse, and reflexivity for
both section laws. This module writes them as HoTTLean expressions at level 0; they form the
reflexivity case of `Expanded.transportProof` in `SimplicialHoTT.Syntax.NormalForm`.

## Main definitions

* `ReflBranch.ident`: the identity function.
* `ReflBranch.refl`: pointwise reflexivity, which proves both section laws.
* `ReflBranch.proof`: the four components assembled into a proof of `isEquiv`.
-/

open SynthLean
namespace SimplicialHoTT.ReflBranch
open MixedPredicate
variable {χ : Type*}

/-- The identity function `λ (x : A), x` on a type `A` of level 0. -/
def ident (A : Expr χ) : Expr χ := .lam 0 0 A (.bvar 0)
/-- Pointwise reflexivity `λ (x : A), refl x`, which proves a section law whose composite computes
to the identity. -/
def refl (A : Expr χ) : Expr χ := .lam 0 0 A (.refl 0 (.bvar 0))

/-- The term `⟨ident A, ident A, refl A, refl A⟩` proving `isEquiv 0 0 A A f` when `f` computes to
the identity: both inverses are the identity and both section laws hold by reflexivity. The
parameter `f` occurs only in the pair annotations; in the reflexivity case of
`isEquiv₀₀_transport₀` it is transport along reflexivity. -/
def proof (A f : Expr χ) : Expr χ :=
  .pair 0 0 (secondInverse 0 0 (shift A) (shift A) (shift f) (.bvar 0)) (ident A)
    (.pair 0 0 (laws 0 0 (shift A) (shift A) (shift f) (shift (ident A)) (.bvar 0)) (ident A)
      (.pair 0 0 (shift (sectionLaw 0 0 A A (ident A) f)) (refl A) (refl A)))

end SimplicialHoTT.ReflBranch
