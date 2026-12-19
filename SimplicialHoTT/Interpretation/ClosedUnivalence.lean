/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.HierarchyContract

/-!
# Closing a semantic term over two codes

Let `L` be a pair of Kan levels, and let `e` be a Russell embedding of the lower universe in the
upper one, with `U` (`e.U`) the closed upper type of lower codes. The embedding identifies lower
types over a context with upper terms of type `U`; in particular, the variable of the extension of
a context by `U` decodes to a lower type (`codeVar`). Using this twice, the module reads the two
variables of the context `secondCtx` of two lower codes as a map to the Kan complex `L.low.pairs`
of pairs of lower codes (`readPair`), and conversely substitutes any pair of lower codes for the
two variables (`instantiatePair`).

Reindexing along `readPair` and abstracting both variables turns a family `C` of upper types over
the product of code spaces into the closed type `Π (A B : U), C (A, B)` (`closeType`), and a
section of `C` into a closed term of that type (`closeTerm`); `openTerm` undoes both abstractions.
Applied to the family `univalenceBody` of bi-invertibility types of the J-defined comparison and
to its section `univalenceTerm`, this gives the closed univalence type and term.

For a pair `L : Levels` of classifiers of small Kan fibrations, at inaccessible cutoffs `κ ≤ μ`,
these are the constructions for its pair of Kan levels (`Levels.toKanLevelPair`).

## Main definitions

* `KanLevelPair.readPair`: the two variables of `secondCtx`, read as a pair of lower codes.
* `KanLevelPair.instantiatePair`: the substitution of a pair of lower codes for the two
  variables.
* `KanLevelPair.closeType`, `KanLevelPair.closeTerm`, `KanLevelPair.openTerm`: closing a family
  and a section over pairs of lower codes under two dependent products, and opening a closed term.
* `KanLevelPair.closedUnivalenceType`, `KanLevelPair.closedUnivalence`: the closed univalence type
  and its term.
* `Levels.readPair`, `Levels.instantiatePair`, `Levels.closeType`, `Levels.closeTerm`,
  `Levels.openTerm`, `Levels.closedUnivalenceType`, `Levels.closedUnivalence`: the same for
  `Levels`.

## Main results

* `KanLevelPair.instantiatePair_readPair`: `readPair` recovers the pair substituted by
  `instantiatePair`.
* `KanLevelPair.openTerm_closeTerm`, `KanLevelPair.closeTerm_apply`: opening the closed term of a
  section gives back the section, at the two variables and at every pair of lower codes.
* `KanLevelPair.closedUnivalence_apply`: opening the closed univalence term gives back
  `univalenceTerm` at every pair of lower codes.
* `Levels.instantiatePair_readPair`, `Levels.openTerm_closeTerm`, `Levels.closeTerm_apply`,
  `Levels.closedUnivalence_apply`: the same for `Levels`.
-/

noncomputable section
open CategoryTheory Limits ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace KanLevelPair

variable (L : KanLevelPair.{v}) (e : L.low.model.UHom L.high.model)

/-- The context of one lower code: the empty context extended by the closed upper type `U` of lower
codes. -/
abbrev firstCtx := L.high.model.ext (e.wkU (𝟭_ Kan.{v}))
/-- The context of two lower codes: `firstCtx` extended by a second lower code. -/
abbrev secondCtx := L.high.model.ext (e.wkU (L.firstCtx e))

/-- The variable of the extension of `Γ` by `U`, decoded as a lower type through the pullback
square of the embedding; its code is the variable (`codeVar_asTm`). -/
def codeVar (Γ : Kan.{v}) : L.high.model.ext (e.wkU Γ) ⟶ L.low.model.Ty :=
  e.U_pb.lift (L.high.model.var _) (isTerminal.from _) (by
    rw [(L.high.model.disp_pullback _).w, UHom.wkU, ← Category.assoc]
    exact congrArg (· ≫ e.U) (isTerminal.hom_ext ..))

theorem codeVar_asTm (Γ : Kan.{v}) :
    L.codeVar e Γ ≫ e.asTm = L.high.model.var (e.wkU Γ) :=
  e.U_pb.lift_fst ..

/-- The two variables of the context of two lower codes, decoded as a pair of lower codes
(`readPair_first`, `readPair_second`). -/
def readPair : L.secondCtx e ⟶ L.low.pairs :=
  ObjectProperty.homMk (prod.lift
    (L.high.model.disp (e.wkU (L.firstCtx e)) ≫ L.codeVar e (𝟭_ Kan.{v})).hom
    (L.codeVar e (L.firstCtx e)).hom)

theorem readPair_first :
    L.readPair e ≫ L.low.first =
      L.high.model.disp (e.wkU (L.firstCtx e)) ≫ L.codeVar e (𝟭_ Kan.{v}) :=
  ObjectProperty.hom_ext _ (prod.lift_fst ..)

theorem readPair_second :
    L.readPair e ≫ L.low.second = L.codeVar e (L.firstCtx e) :=
  ObjectProperty.hom_ext _ (prod.lift_snd ..)

variable {Δ Γ : Kan.{v}}

/-- The extension of the substitution `σ` by the lower type `A`, coded as an upper term of type `U`:
a substitution into the extension of `Γ` by `U` (`extendCode_disp`, `extendCode_var`). -/
def extendCode (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) : Δ ⟶ L.high.model.ext (e.wkU Γ) :=
  L.high.model.substCons σ _ (A ≫ e.asTm)
    (by rw [L.low.asTerm_tp L.high e, UHom.comp_wkU])

@[reassoc]
theorem extendCode_disp (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) :
    L.extendCode e σ A ≫ L.high.model.disp (e.wkU Γ) = σ :=
  L.high.model.substCons_disp ..

theorem extendCode_var (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) :
    L.extendCode e σ A ≫ L.codeVar e Γ = A := by
  apply e.U_pb.hom_ext
  · rw [Category.assoc, codeVar_asTm, extendCode, substCons_var]
  · exact isTerminal.hom_ext ..

/-- The substitution into the context of two lower codes that sends the two variables to the two
components of `σ`; `readPair` recovers `σ` (`instantiatePair_readPair`). -/
def instantiatePair (σ : Γ ⟶ L.low.pairs) : Γ ⟶ L.secondCtx e :=
  L.extendCode e (L.extendCode e (isTerminal.from Γ)
    (σ ≫ L.low.first)) (σ ≫ L.low.second)

/-- `readPair` recovers the pair substituted by `instantiatePair`. -/
theorem instantiatePair_readPair (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫ L.readPair e = σ := by
  have hf : (L.instantiatePair e σ ≫ L.readPair e) ≫ L.low.first = σ ≫ L.low.first := by
    rw [Category.assoc, readPair_first, instantiatePair, extendCode_disp_assoc, extendCode_var]
  have hs : (L.instantiatePair e σ ≫ L.readPair e) ≫ L.low.second = σ ≫ L.low.second := by
    rw [Category.assoc, readPair_second, instantiatePair, extendCode_var]
  exact ObjectProperty.hom_ext _ (prod.hom_ext (congrArg (fun f => f.hom) hf)
    (congrArg (fun f => f.hom) hs))

variable (C : L.high.Ty L.low.pairs) (u : L.high.Tm C)

/-- The closed upper type `Π (A B : U), C (A, B)` of a family `C` of upper types over pairs of
lower codes: `C` reindexed along `readPair`, under two dependent products. -/
def closeType : L.high.Ty (𝟭_ Kan.{v}) :=
  L.upperPi.Pi (L.upperPi.Pi (L.readPair e ≫ C))

/-- The closed term `λ A B, u (A, B)` of `closeType C` given by a section `u` of `C`. -/
def closeTerm : L.high.Tm (L.closeType e C) :=
  let v := L.upperPi.lam (L.readPair e ≫ C) (L.readPair e ≫ u.val)
    (by rw [Category.assoc, u.property])
  ⟨L.upperPi.lam (L.upperPi.Pi (L.readPair e ≫ C)) v (L.upperPi.lam_tp ..),
    L.upperPi.lam_tp ..⟩

/-- The body of a closed term `w` of `closeType C` at the two variables of the context of two lower
codes: `w` with both abstractions undone, a term of `C` reindexed along `readPair`. -/
def openTerm (w : L.high.Tm (L.closeType e C)) : L.high.Tm (L.readPair e ≫ C) :=
  let v := L.upperPi.unLam (L.upperPi.Pi (L.readPair e ≫ C)) w.val w.property
  ⟨L.upperPi.unLam (L.readPair e ≫ C) v (L.upperPi.unLam_tp ..), L.upperPi.unLam_tp ..⟩

/-- Two β equations recover the original body at the generic pair of variables. -/
theorem openTerm_closeTerm :
    (L.openTerm e C (L.closeTerm e C u)).val = L.readPair e ≫ u.val := by
  simp only [openTerm, closeTerm, PolymorphicPi.unLam_lam]

/-- At every pair of lower codes the closed term decodes to the original section. -/
theorem closeTerm_apply (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫ (L.openTerm e C (L.closeTerm e C u)).val = σ ≫ u.val := by
  rw [openTerm_closeTerm, ← Category.assoc, instantiatePair_readPair]

variable (b : Bridge L.lowOps)

/-- The family over pairs of lower codes `(A, B)` of the mixed-level bi-invertibility types of the
J-defined comparison `comparisonTerm`, from the upper identity type of `A` and `B` to the lower
type of equivalences between their decodings. -/
abbrev univalenceBody :=
  L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)

/-- The closed type `Π (A B : U), isEquiv (Identity.toEquiv A B)`, with the J-defined comparison
`comparisonTerm` in place of `Identity.toEquiv`. -/
def closedUnivalenceType : (𝟭_ Kan.{v}) ⟶ L.high.model.Ty :=
  L.closeType e (L.univalenceBody e b)

/-- The closed univalence term `λ A B, univalenceTerm (A, B)` of `closedUnivalenceType`
(`closedUnivalence_tp`). -/
def closedUnivalence : (𝟭_ Kan.{v}) ⟶ L.high.model.Tm :=
  (L.closeTerm e (L.univalenceBody e b) (L.univalenceTerm e b)).val

theorem closedUnivalence_tp :
    L.closedUnivalence e b ≫ L.high.model.tp = L.closedUnivalenceType e b :=
  (L.closeTerm e (L.univalenceBody e b) (L.univalenceTerm e b)).property

/-- Opening the closed univalence term gives back `univalenceTerm` at every pair of lower
codes. -/
theorem closedUnivalence_apply (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫
      (L.openTerm e (L.univalenceBody e b)
        ⟨L.closedUnivalence e b, L.closedUnivalence_tp e b⟩).val =
        σ ≫ (L.univalenceTerm e b).val :=
  L.closeTerm_apply e _ (L.univalenceTerm e b) σ

end KanLevelPair

namespace Levels

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)

/-- The context of one lower code: the empty context extended by the closed upper type `U` of lower
codes. -/
abbrev firstCtx := L.high.model.ext (e.wkU (𝟭_ Kan.{v}))
/-- The context of two lower codes: `firstCtx` extended by a second lower code. -/
abbrev secondCtx := L.high.model.ext (e.wkU (L.firstCtx e))

/-- The variable of the extension of `Γ` by `U`, decoded as a lower type through the pullback
square of the embedding; its code is the variable (`codeVar_asTm`). -/
def codeVar (Γ : Kan.{v}) : L.high.model.ext (e.wkU Γ) ⟶ L.low.model.Ty :=
  L.toKanLevelPair.codeVar e Γ

theorem codeVar_asTm (Γ : Kan.{v}) :
    L.codeVar e Γ ≫ e.asTm = L.high.model.var (e.wkU Γ) :=
  L.toKanLevelPair.codeVar_asTm e Γ

/-- The two variables of the context of two lower codes, decoded as a pair of lower codes
(`readPair_first`, `readPair_second`). -/
def readPair : L.secondCtx e ⟶ L.low.pairs :=
  L.toKanLevelPair.readPair e

theorem readPair_first :
    L.readPair e ≫ L.low.first =
      L.high.model.disp (e.wkU (L.firstCtx e)) ≫ L.codeVar e (𝟭_ Kan.{v}) :=
  L.toKanLevelPair.readPair_first e

theorem readPair_second :
    L.readPair e ≫ L.low.second = L.codeVar e (L.firstCtx e) :=
  L.toKanLevelPair.readPair_second e

variable {Δ Γ : Kan.{v}}

/-- The extension of the substitution `σ` by the lower type `A`, coded as an upper term of type `U`:
a substitution into the extension of `Γ` by `U` (`extendCode_disp`, `extendCode_var`). -/
def extendCode (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) : Δ ⟶ L.high.model.ext (e.wkU Γ) :=
  L.toKanLevelPair.extendCode e σ A

@[reassoc]
theorem extendCode_disp (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) :
    L.extendCode e σ A ≫ L.high.model.disp (e.wkU Γ) = σ :=
  L.toKanLevelPair.extendCode_disp e σ A

theorem extendCode_var (σ : Δ ⟶ Γ) (A : Δ ⟶ L.low.model.Ty) :
    L.extendCode e σ A ≫ L.codeVar e Γ = A :=
  L.toKanLevelPair.extendCode_var e σ A

/-- The substitution into the context of two lower codes that sends the two variables to the two
components of `σ`; `readPair` recovers `σ` (`instantiatePair_readPair`). -/
def instantiatePair (σ : Γ ⟶ L.low.pairs) : Γ ⟶ L.secondCtx e :=
  L.toKanLevelPair.instantiatePair e σ

theorem instantiatePair_readPair (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫ L.readPair e = σ :=
  L.toKanLevelPair.instantiatePair_readPair e σ

/-- Both outer binders are over lower codes, hence live in the upper universe. -/
abbrev upperPi := L.high.pi L.high L.high L.hμ le_rfl le_rfl

variable (C : L.high.Ty L.low.pairs) (u : L.high.Tm C)

/-- The closed upper type `Π (A B : U), C (A, B)` of a family `C` of upper types over pairs of
lower codes: `C` reindexed along `readPair`, under two dependent products. -/
def closeType : L.high.Ty (𝟭_ Kan.{v}) :=
  L.toKanLevelPair.closeType e C

/-- The closed term `λ A B, u (A, B)` of `closeType C` given by a section `u` of `C`. -/
def closeTerm : L.high.Tm (L.closeType e C) :=
  L.toKanLevelPair.closeTerm e C u

/-- The body of a closed term `w` of `closeType C` at the two variables of the context of two lower
codes: `w` with both abstractions undone, a term of `C` reindexed along `readPair`. -/
def openTerm (w : L.high.Tm (L.closeType e C)) : L.high.Tm (L.readPair e ≫ C) :=
  L.toKanLevelPair.openTerm e C w

/-- Two β equations recover the original body at the generic pair of variables. -/
theorem openTerm_closeTerm :
    (L.openTerm e C (L.closeTerm e C u)).val = L.readPair e ≫ u.val :=
  L.toKanLevelPair.openTerm_closeTerm e C u

/-- At every pair of lower codes the closed term decodes to the original section. -/
theorem closeTerm_apply (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫ (L.openTerm e C (L.closeTerm e C u)).val = σ ≫ u.val :=
  L.toKanLevelPair.closeTerm_apply e C u σ

variable (b : Bridge (L.low.ops L.hκ))

/-- The family over pairs of lower codes `(A, B)` of the mixed-level bi-invertibility types of the
J-defined comparison `comparisonTerm`, from the upper identity type of `A` and `B` to the lower
type of equivalences between their decodings. -/
abbrev univalenceBody :=
  L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)

/-- The closed type `Π (A B : U), isEquiv (Identity.toEquiv A B)`, with the J-defined comparison
`comparisonTerm` in place of `Identity.toEquiv`. -/
def closedUnivalenceType : (𝟭_ Kan.{v}) ⟶ L.high.model.Ty :=
  L.toKanLevelPair.closedUnivalenceType e b

/-- The closed univalence term `λ A B, univalenceTerm (A, B)` of `closedUnivalenceType`
(`closedUnivalence_tp`). -/
def closedUnivalence : (𝟭_ Kan.{v}) ⟶ L.high.model.Tm :=
  L.toKanLevelPair.closedUnivalence e b

theorem closedUnivalence_tp :
    L.closedUnivalence e b ≫ L.high.model.tp = L.closedUnivalenceType e b :=
  L.toKanLevelPair.closedUnivalence_tp e b

theorem closedUnivalence_apply (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫
      (L.openTerm e (L.univalenceBody e b)
        ⟨L.closedUnivalence e b, L.closedUnivalence_tp e b⟩).val =
        σ ≫ (L.univalenceTerm e b).val :=
  L.toKanLevelPair.closedUnivalence_apply e b σ

end Levels

end SimplicialHoTT
