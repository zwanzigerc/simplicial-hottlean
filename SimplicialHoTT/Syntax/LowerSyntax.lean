/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.PredicateSyntax

/-!
# The dependent sum of functions equipped with both inverse witnesses

The HoTTLean expression for the type `Σ (f : A → B), isEquiv f` of equivalences between two types
`A` and `B` of level 0, where `isEquiv` is the bi-invertibility predicate `MixedPredicate.isEquiv`:
both inverse functions with their section laws. It is the codomain of the comparison of paths
with equivalences in the univalence statement.

## Main definitions

* `LowerEquiv.equiv`: the type of equivalences between two types of level 0.
-/

open SynthLean SimplicialHoTT.MixedPredicate

namespace SimplicialHoTT.LowerEquiv

/-- The type `Σ (f : A → B), isEquiv f` of equivalences between types `A` and `B` of level 0. -/
def equiv {χ : Type*} (A B : Expr χ) : Expr χ :=
  .sigma 0 0 (arrow 0 0 A B) (isEquiv 0 0 (shift A) (shift B) (.bvar 0))

end SimplicialHoTT.LowerEquiv
