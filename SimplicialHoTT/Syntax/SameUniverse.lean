import HoTTLean.Model.Unstructured.Interpretation

/-! The original `ofCtx` equation specialized to equal object and hom levels.

`originalCtx` reproduces `Interpretation.ofCtx` of HoTTLean at
31133dd5b25226ea897f8aa5e2e43b61392459eb (`HoTTLean/Model/Unstructured/Interpretation.lean`,
Apache 2.0) as it was before this package's size patch. -/
noncomputable section
open CategoryTheory SynthLean Model.UnstructuredUniverse
universe u w

namespace SimplicialHoTT.SizeCheck

variable {𝒞 : Type u} [Category.{u} 𝒞] [ChosenTerminal 𝒞]
    {χ : Type w} {s : UHomSeq 𝒞} (I : Interpretation χ s)
    [s.PiSeq] [s.SigSeq] [s.IdSeq]

def originalCtx : Ctx χ → Part s.CObj
  | [] => return s.nilCObj
  | (A,l) :: Γ => do
    Part.assert (l < s.length + 1) fun llen => do
    let sΓ ← originalCtx Γ
    let sA ← I.ofType sΓ l A
    return sΓ.snoc llen sA

theorem sameCtx : originalCtx I = I.ofCtx := by
  funext Γ
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    obtain ⟨A,l⟩ := p
    rw [originalCtx, Interpretation.ofCtx, ih]
    rfl

#print axioms sameCtx
end SimplicialHoTT.SizeCheck
