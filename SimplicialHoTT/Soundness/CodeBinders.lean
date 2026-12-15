import SimplicialHoTT.Soundness.Judgments

/-! # Two bound codes and the variable equations for dependent application -/

noncomputable section
open CategoryTheory ChosenTerminal

namespace Model.UnstructuredUniverse
universe u v
variable {Ctx : Type u} [Category.{v} Ctx]

namespace PolymorphicPi

variable {V W Z : UnstructuredUniverse Ctx} (P : PolymorphicPi V W Z)
    {Γ Δ : Ctx} (σ : Δ ⟶ Γ) {A : Γ ⟶ V.Ty} {A' : Δ ⟶ V.Ty}
    (eq : σ ≫ A = A') {B : V.ext A ⟶ W.Ty} {B' : V.ext A' ⟶ W.Ty}
    (eq' : V.substWk σ A A' eq ≫ B = B') (t : V.ext A ⟶ W.Tm) (ht : t ≫ W.tp = B)

include eq' in
theorem weakened_lam_tp : (σ ≫ P.lam B t ht) ≫ Z.tp = P.Pi B' := by
  rw [Category.assoc, P.lam_tp, ← eq', P.Pi_comp]

theorem weakened_lam_app (a : Δ ⟶ V.Tm) (ha : a ≫ V.tp = A')
    (τ : Δ ⟶ V.ext A) (p : τ ≫ V.disp A = σ) (q : τ ≫ V.var A = a) :
    P.app B' (σ ≫ P.lam B t ht) (P.weakened_lam_tp σ eq eq' t ht) a ha = τ ≫ t := by
  subst B'
  rw! [← P.lam_comp σ eq B t ht, P.app_lam]
  rw [← Category.assoc]
  congr 1
  apply (V.disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, q]
  · rw [Category.assoc, substWk_disp, sec_disp_assoc, p]

end PolymorphicPi

namespace UHomSeq

variable [ChosenTerminal Ctx] (s : UHomSeq Ctx) [s.PiSeq] (h : 3 ≤ s.length)

abbrev lowU (Γ : Ctx) := (s.homSucc 0 (by omega)).wkU Γ

abbrev oneCode := s[1].ext (s.lowU h (𝟭_ Ctx))
abbrev twoCodes := s[1].ext (s.lowU h (s.oneCode h))

abbrev dropCode := s[1].disp (s.lowU h (s.oneCode h))
abbrev firstCode := s.dropCode h ≫ s[1].var (s.lowU h (𝟭_ Ctx))
abbrev secondCode := s[1].var (s.lowU h (s.oneCode h))

end UHomSeq
end Model.UnstructuredUniverse

end
noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SynthLean

namespace SimplicialHoTT.FamilySyntax
universe u v
variable {X : Type u} [Category.{v} X] [ChosenTerminal X]
    (s : UHomSeq X) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : 3 ≤ s.length)

abbrev witnessCode (C : s.twoCodes h ⟶ s[1].Ty) := (s.polyPi 1 1).Pi ((s.polyPi 1 1).Pi C)

abbrev extend (Γ : s.CObj) : s.CObj := Γ.snoc (l := 1) (by omega) (s.lowU h Γ.1)
abbrev pairCtx := extend s h (extend s h s.nilCObj)

variable {χ : Type*} (I : Interpretation χ s)

theorem low_mem (Γ : s.CObj) : s.lowU h Γ.1 ∈ I.ofType Γ 1 (.univ 0) :=
  I.mem_ofType_univ.mpr ⟨rfl, rfl⟩

theorem first_mem : s.firstCode h ∈ I.ofTerm (pairCtx s h) 1 (.bvar 1) := by
  rw [Interpretation.ofTerm_bvar]
  exact UHomSeq.CObj.mem_var_succ.mpr ⟨_, UHomSeq.CObj.mem_var_zero.mpr ⟨rfl, rfl⟩, rfl⟩

theorem second_mem : s.secondCode h ∈ I.ofTerm (pairCtx s h) 1 (.bvar 0) := by
  rw [Interpretation.ofTerm_bvar]
  exact UHomSeq.CObj.mem_var_zero.mpr ⟨rfl, rfl⟩

end SimplicialHoTT.FamilySyntax
