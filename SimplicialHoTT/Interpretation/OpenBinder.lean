/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.CodeBinders

/-!
# Opening a syntactic and semantic binder at the last variable

For an expression `f` of a Π-type `Π (x : A), B` at levels 1 and 1, `Binder.body B f` applies `f`,
weakened, to the last variable `x`, with the same application and codomain annotation as the body
of the η-expansion `λ x, f x` in HoTTLean's rule `lam_app'`. Applying it twice,
`Binder.openPair C f` applies `f : Π (A B : U₀), C` to two new code variables, where `U₀` is the
universe of level-0 types, and `Binder.close C` is the type `Π (A B : U₀), C`. The univalence
statement of `UnivalenceSyntax` applies its comparison and its witness to the two codes in this
form, and `AppliedAgreement` so applies an arbitrary comparison `raw`. Only the case where both
levels are 1 is needed.

Let `s` be a sequence of Russell universe embeddings of length at least three, with Π-, Σ- and
identity types. HoTTLean's interpreter evaluates `body B f`, in the extension of a context `Γ` by
a variable of type `U₀`, to `t` whenever it evaluates `B` there to the type `b` of `t` and `f`, in
`Γ`, to the λ-abstraction of `t` (`body_mem`). Hence it evaluates `openPair C f`, over the
context of two codes, to `t` whenever it evaluates `C` there to the type of `t` and `f` to the
closed term `λ A B, t` (`abstractPair`, `openPair_mem`), and it evaluates `close C` to the closed
type `Π (A B : U₀), c` whenever it evaluates `C` over the context of two codes to `c`
(`close_mem`).

## Main definitions

* `Binder.body`: the application of a weakened function to the last variable.
* `Binder.close`, `Binder.openPair`: the Π-type over two codes, and the application to two code
  variables.
* `Binder.abstractPair`: the semantic abstraction `λ A B, t` over two codes.

## Main results

* `Binder.body_mem`: HoTTLean's interpreter evaluates `body B f` by β-reduction.
* `Binder.close_mem`, `Binder.openPair_mem`: the interpretations of `close C` and `openPair C f`.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SynthLean
open Model.UnstructuredUniverse.Interpretation

namespace SimplicialHoTT
namespace Binder
universe u v
variable {χ : Type*}

/-- The application `f x` of `f : Π (x : A), B`, weakened, to the last variable `x`, with the
codomain annotation `B` weakened under its own binder: the body of the η-expansion `λ x, f x` in
HoTTLean's rule `lam_app'`, at levels 1 and 1. -/
def body (B f : Expr χ) : Expr χ :=
  .app 1 1 (B.subst (Expr.up Expr.wk)) (f.subst Expr.wk) (.bvar 0)

/-- The type `Π (A : U₀), Π (B : U₀), C` of level 1, binding two codes of level 0 in a type `C`
of level 1. -/
def close (C : Expr χ) : Expr χ :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) C)

/-- The application `f A B` of `f : Π (A B : U₀), C` to two new code variables `A` and `B`:
`body` applied twice, with codomains `Π (B : U₀), C` and `C`. -/
def openPair (C f : Expr χ) : Expr χ :=
  body C (body (.pi 1 1 (.univ 0) C) f)

variable {X : Type u} [Category.{v} X] [ChosenTerminal X]
    (s : UHomSeq X) [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (h : 3 ≤ s.length) (I : Model.UnstructuredUniverse.Interpretation χ s)
open FamilySyntax

/-- HoTTLean's interpreter evaluates `body B f` by β-reduction: in the extension of `Γ` by a
variable of type `U₀`, it evaluates `body B f` to `t` whenever it evaluates `B` there to the type
`b` of `t` and `f`, in `Γ`, to the λ-abstraction of `t`. -/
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

/-- If `c` interprets `C` over the context of two codes, the closed type `Π (A B : U₀), c`
(`FamilySyntax.witnessCode`) interprets `close C`. -/
theorem close_mem : witnessCode s h c ∈ I.ofType s.nilCObj 1 (close C) :=
  I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I s.nilCObj, _,
    I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I (extend s h s.nilCObj), _, hc, rfl⟩, rfl⟩

omit hc in
/-- The closed term `λ A B, t` of level 1 of the closed type `Π (A B : U₀), c`, given by a term `t`
of a type `c` of level 1 over the context `UHomSeq.twoCodes` of two codes. -/
def abstractPair (c : s.twoCodes h ⟶ s[1].Ty) (t : s.twoCodes h ⟶ s[1].Tm)
    (ht : t ≫ s[1].tp = c) : (𝟭_ X) ⟶ s[1].Tm :=
  (s.polyPi 1 1).lam ((s.polyPi 1 1).Pi c)
    ((s.polyPi 1 1).lam c t ht) ((s.polyPi 1 1).lam_tp ..)

/-- If `c` interprets `C` over the context of two codes and the closed term `λ A B, t`
(`abstractPair`) interprets `f`, then `t` interprets `openPair C f` over the context of two
codes. -/
theorem openPair_mem (t : s.twoCodes h ⟶ s[1].Tm) (ht : t ≫ s[1].tp = c)
    (hf : abstractPair s h c t ht ∈ I.ofTerm s.nilCObj 1 f) :
    t ∈ I.ofTerm (pairCtx s h) 1 (openPair C f) := by
  apply body_mem s h I (extend s h s.nilCObj) _ _ c t ht hc
  exact body_mem s h I s.nilCObj _ _ ((s.polyPi 1 1).Pi c)
    ((s.polyPi 1 1).lam c t ht) ((s.polyPi 1 1).lam_tp ..)
    (I.mem_ofType_pi.mpr ⟨rfl, _, low_mem s h I _, _, hc, rfl⟩) hf

end Binder
end SimplicialHoTT
