import SimplicialHoTT.Interpretation.CodeBinders

/-!
# Opening a syntactic and semantic binder at the last variable

Use the same application and motive as the body's η-expansion in HoTTLean.
We only need the case where both levels are 1.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SynthLean
open Model.UnstructuredUniverse.Interpretation

namespace SimplicialHoTT
namespace Binder
universe u v
variable {χ : Type*}

def body (B f : Expr χ) : Expr χ :=
  .app 1 1 (B.subst (Expr.up Expr.wk)) (f.subst Expr.wk) (.bvar 0)

def close (C : Expr χ) : Expr χ :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) C)

def openPair (C f : Expr χ) : Expr χ :=
  body C (body (.pi 1 1 (.univ 0) C) f)

variable {X : Type u} [Category.{v} X] [ChosenTerminal X]
    (s : UHomSeq X) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : 3 ≤ s.length) (I : Model.UnstructuredUniverse.Interpretation χ s)
open FamilySyntax

theorem body_mem (Γ : s.CObj) (B f : Expr χ)
    (b : (extend s h Γ).1 ⟶ s[1].Ty)
    (t : (extend s h Γ).1 ⟶ s[1].Tm) (ht : t ≫ s[1].tp = b)
    (hb : b ∈ I.ofType (extend s h Γ) 1 B)
    (hf : (s.polyPi 1 1).lam (A := s.lowU h Γ.1) b t ht ∈ I.ofTerm Γ 1 f) :
    t ∈ I.ofTerm (extend s h Γ) 1 (body B f) := by
  let A := s.lowU h Γ.1
  have hb' := (I.mem_ofType_ofTerm_subst _
    (.up (.wk _ A) _ A _ rfl) (CSb.up_toSb _)).1 hb
  have hv : s[1].var A ∈ I.ofTerm (extend s h Γ) 1 (.bvar 0) := by
    rw [Interpretation.ofTerm_bvar]
    exact UHomSeq.CObj.mem_var_zero.mpr ⟨rfl, rfl⟩
  refine I.mem_ofTerm_app.mpr ⟨by omega, _, I.mem_ofTerm_wk (X := A) _ hf,
    _, hv, _, s[1].var_tp A, _, hb', ?_, ?_⟩
  · exact (s.polyPi 1 1).weakened_lam_tp (s[1].disp A) rfl rfl t ht
  · symm
    exact ((s.polyPi 1 1).weakened_lam_app (s[1].disp A) rfl rfl t ht _ _
      (𝟙 _) (Category.id_comp _) (Category.id_comp _)).trans (Category.id_comp _)

variable {C f : Expr χ} {c : s.twoCodes h ⟶ s[1].Ty}
  (hc : c ∈ I.ofType (pairCtx s h) 1 C)
include hc

theorem close_mem : witnessCode s h c ∈ I.ofType s.nilCObj 1 (close C) :=
  I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I s.nilCObj, _,
    I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I (extend s h s.nilCObj), _, hc, rfl⟩, rfl⟩

omit hc in
def abstractPair (c : s.twoCodes h ⟶ s[1].Ty) (t : s.twoCodes h ⟶ s[1].Tm)
    (ht : t ≫ s[1].tp = c) : (𝟭_ X) ⟶ s[1].Tm :=
  (s.polyPi 1 1).lam ((s.polyPi 1 1).Pi c)
    ((s.polyPi 1 1).lam c t ht) ((s.polyPi 1 1).lam_tp ..)

theorem openPair_mem (t : s.twoCodes h ⟶ s[1].Tm) (ht : t ≫ s[1].tp = c)
    (hf : abstractPair s h c t ht ∈ I.ofTerm s.nilCObj 1 f) :
    t ∈ I.ofTerm (pairCtx s h) 1 (openPair C f) := by
  apply body_mem s h I (extend s h s.nilCObj) _ _ c t ht hc
  exact body_mem s h I s.nilCObj _ _ ((s.polyPi 1 1).Pi c)
    ((s.polyPi 1 1).lam c t ht) ((s.polyPi 1 1).lam_tp ..)
    (I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I _, _, hc, rfl⟩) hf

end Binder
end SimplicialHoTT
