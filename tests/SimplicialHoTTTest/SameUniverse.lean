/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.Interpretation

/-!
# The original interpretation of contexts at equal object and hom levels

The original `ofCtx` equation specialized to equal object and hom levels. The definition
`originalCtx` reproduces `Interpretation.ofCtx` of HoTTLean at
31133dd5b25226ea897f8aa5e2e43b61392459eb (`HoTTLean/Model/Unstructured/Interpretation.lean`,
Apache 2.0) as it was before this package's size patch, which separates the universe of the
morphisms of the category of contexts from that of its objects. When the objects and morphisms
live in the same universe, `originalCtx` is the patched `Interpretation.ofCtx` (`sameCtx`).

## Main definitions

* `SizeCheck.originalCtx`: the original interpretation of contexts.

## Main results

* `SizeCheck.sameCtx`: it equals the patched `Interpretation.ofCtx`.
-/
noncomputable section
open CategoryTheory SynthLean Model.UnstructuredUniverse
universe u w

namespace SimplicialHoTT.SizeCheck

variable {𝒞 : Type u} [Category.{u} 𝒞] [ChosenTerminal 𝒞]
    {χ : Type w} {s : UHomSeq 𝒞} (I : Interpretation χ s)
    [s.PiSeq] [s.SigSeq] [s.IdSeq]

/-- HoTTLean's original interpretation of contexts: the empty context is `nilCObj`, and
`(A, l) :: Γ`, for a level `l` of the sequence, is interpreted by interpreting `Γ`, then `A` at
level `l` in it, and extending by the result. -/
def originalCtx : Ctx χ → Part s.CObj
  | [] => return s.nilCObj
  | (A, l) :: Γ => do
    Part.assert (l < s.length + 1) fun llen => do
    let sΓ ← originalCtx Γ
    let sA ← I.ofType sΓ l A
    return sΓ.snoc llen sA

/-- The original and the patched interpretations of contexts agree. -/
theorem sameCtx : originalCtx I = I.ofCtx := by
  funext Γ
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    obtain ⟨A, l⟩ := p
    rw [originalCtx, Interpretation.ofCtx, ih]
    rfl

end SimplicialHoTT.SizeCheck
