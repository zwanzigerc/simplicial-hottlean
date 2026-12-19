/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.Judgments

/-!
# Two bound codes and the variable equations for dependent application

Let `s` be a sequence of Russell universe embeddings of length at least three, and let `U₀` be the
universe of level-0 types, a type at level 1. This module defines the context `(A : U₀) (B : U₀)`
of two codes (`UHomSeq.twoCodes`) with its two variables, and the corresponding contextual object
`FamilySyntax.pairCtx` of HoTTLean's interpreter, whose two variables interpret the de Bruijn
indices `1` and `0`. These are the two outer binders of the univalence statement and of the
frontend comparison.

The module also proves two equations for a polymorphic dependent product: a reindexed
λ-abstraction `(λ t)[σ]` has the reindexed Π-type, and its application to a term `a` is `t[τ]`
for every substitution `τ` that extends `σ` by `a`. `OpenBinder` uses them to apply a weakened
abstraction to the bound variable.

## Main definitions

* `UHomSeq.lowU`: the universe `U₀` as a level-1 type in a given context.
* `UHomSeq.twoCodes`: the context `(A : U₀) (B : U₀)`.
* `UHomSeq.firstCode`, `UHomSeq.secondCode`: its two variables, as level-1 terms.
* `FamilySyntax.pairCtx`: the same context as a contextual object of HoTTLean's interpreter.
* `FamilySyntax.witnessCode`: the closed type `Π (A : U₀), Π (B : U₀), C`.

## Main results

* `PolymorphicPi.weakened_lam_app`: application of a reindexed λ-abstraction.
* `FamilySyntax.low_mem`: `UHomSeq.lowU` interprets `.univ 0`.
* `FamilySyntax.first_mem`, `FamilySyntax.second_mem`: the two variables of
  `FamilySyntax.pairCtx` interpret `.bvar 1` and `.bvar 0`.
-/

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

/-- The universe `U₀` of level-0 types, weakened to a level-1 type in the context `Γ`. -/
abbrev lowU (Γ : Ctx) := (s.homSucc 0 (by omega)).wkU Γ

/-- The context `(A : U₀)` of one code: the empty context extended by `U₀`. -/
abbrev oneCode := s[1].ext (s.lowU h (𝟭_ Ctx))
/-- The context `(A : U₀) (B : U₀)` of two codes: `oneCode` extended by `U₀`. -/
abbrev twoCodes := s[1].ext (s.lowU h (s.oneCode h))

/-- The display map from `twoCodes` to `oneCode`, which forgets the second code. -/
abbrev dropCode := s[1].disp (s.lowU h (s.oneCode h))
/-- The first code variable `A`, a level-1 term over `twoCodes`: the variable of `oneCode`
weakened along `dropCode`. -/
abbrev firstCode := s.dropCode h ≫ s[1].var (s.lowU h (𝟭_ Ctx))
/-- The second code variable `B`, a level-1 term over `twoCodes`. -/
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

/-- The closed level-1 type `Π (A : U₀), Π (B : U₀), C` of a level-1 type `C` over the context
`UHomSeq.twoCodes` of two codes. -/
abbrev witnessCode (C : s.twoCodes h ⟶ s[1].Ty) := (s.polyPi 1 1).Pi ((s.polyPi 1 1).Pi C)

/-- The contextual object `Γ` of HoTTLean's interpreter extended by one level-1 variable of type
`U₀`. -/
abbrev extend (Γ : s.CObj) : s.CObj := Γ.snoc (l := 1) (by omega) (s.lowU h Γ.1)
/-- The contextual object `(A : U₀) (B : U₀)` of two codes, whose underlying object is
`UHomSeq.twoCodes`. -/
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
