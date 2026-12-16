/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
/-
Modified from Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 for Lean 4.34.1 and
Mathlib d13f23b7: an extract of Mathlib/AlgebraicTopology/Quasicategory/CompStruct.lean with only
`SSet.Edge.comp` and `SSet.Edge.compStruct` (the homotopy relations `HomotopyL` and `HomotopyR`,
`assoc`, `assoc'` and the uniqueness lemmas are omitted), under a module name of this package
because the Mathlib name belongs to the pinned Mathlib. Released under the Apache 2.0 license
included in LICENSES/TauCeti-Mathlib.txt.
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-! Edge composition, extracted from a later revision of Mathlib (see the notice above). -/

@[expose] public section

universe u

open HomotopicalAlgebra CategoryTheory Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace Edge

variable {x₀ x₁ x₂ : X _⦋0⦌}

variable [Quasicategory X]

/-- The composition of two edges in a quasicategory. -/
@[no_expose]
noncomputable def comp (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) :
    Edge x₀ x₂ :=
  Truncated.Edge.comp e₀₁ e₁₂

/-- If `e₀₁ : Edge x₀ x₁` and `e₁₂ : Edge x₁ x₂` are edges in a quasicategory,
this is a structure exhibiting the fact that `e₀₁.comp e₁₂` is a composition
of `e₀₁` and `e₁₂`. -/
@[no_expose]
noncomputable def compStruct (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) :
    CompStruct e₀₁ e₁₂ (e₀₁.comp e₁₂) :=
  Truncated.Edge.compStruct e₀₁ e₁₂

end Edge
end SSet
