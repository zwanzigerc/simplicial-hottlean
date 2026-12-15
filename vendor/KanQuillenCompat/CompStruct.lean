/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-! Edge composition extracted from Mathlib 4.36 for Lean 4.35. -/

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
