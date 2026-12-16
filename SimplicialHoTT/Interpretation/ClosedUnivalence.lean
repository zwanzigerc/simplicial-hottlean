import SimplicialHoTT.Univalence.HierarchyContract

/-!
# Closing a semantic term over two codes

A Russell embedding identifies a lower type in any context with a term of
the universe in the next context extension. Use this twice to turn a family
over the product of code spaces into the body of two dependent products.
-/

noncomputable section
open CategoryTheory Limits ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Levels
universe v

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)

/-- One lower code in the empty context, and then a second lower code. -/
abbrev firstCtx := L.high.model.ext (e.wkU (𝟭_ Kan.{v}))
abbrev secondCtx := L.high.model.ext (e.wkU (L.firstCtx e))

def codeVar (Γ : Kan.{v}) : L.high.model.ext (e.wkU Γ) ⟶ L.low.model.Ty :=
  e.U_pb.lift (L.high.model.var _) (isTerminal.from _) (by
    rw [(L.high.model.disp_pullback _).w, UHom.wkU, ← Category.assoc]
    exact congrArg (· ≫ e.U) (isTerminal.hom_ext ..))

theorem codeVar_asTm (Γ : Kan.{v}) :
    L.codeVar e Γ ≫ e.asTm = L.high.model.var (e.wkU Γ) :=
  e.U_pb.lift_fst ..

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

def instantiatePair (σ : Γ ⟶ L.low.pairs) : Γ ⟶ L.secondCtx e :=
  L.extendCode e (L.extendCode e (isTerminal.from Γ)
    (σ ≫ L.low.first)) (σ ≫ L.low.second)

theorem instantiatePair_readPair (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫ L.readPair e = σ := by
  have hf : (L.instantiatePair e σ ≫ L.readPair e) ≫ L.low.first = σ ≫ L.low.first := by
    rw [Category.assoc, readPair_first, instantiatePair, extendCode_disp_assoc, extendCode_var]
  have hs : (L.instantiatePair e σ ≫ L.readPair e) ≫ L.low.second = σ ≫ L.low.second := by
    rw [Category.assoc, readPair_second, instantiatePair, extendCode_var]
  exact ObjectProperty.hom_ext _ (prod.hom_ext (congrArg (fun f => f.hom) hf)
    (congrArg (fun f => f.hom) hs))

/-- Both outer binders are over lower codes, hence live in the upper universe. -/
abbrev upperPi := L.high.pi L.high L.high L.hμ le_rfl le_rfl

variable (C : L.high.Ty L.low.pairs) (u : L.high.Tm C)

def closeType : L.high.Ty (𝟭_ Kan.{v}) :=
  L.upperPi.Pi (L.upperPi.Pi (L.readPair e ≫ C))

def closeTerm : L.high.Tm (L.closeType e C) :=
  let v := L.upperPi.lam (L.readPair e ≫ C) (L.readPair e ≫ u.val)
    (by rw [Category.assoc, u.property])
  ⟨L.upperPi.lam (L.upperPi.Pi (L.readPair e ≫ C)) v (L.upperPi.lam_tp ..),
    L.upperPi.lam_tp ..⟩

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

variable (b : Bridge (L.low.ops L.hκ))

abbrev univalenceBody :=
  L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)

/-- The closed type Π (A B : U), isEquiv (Identity.toEquiv A B). -/
def closedUnivalenceType : (𝟭_ Kan.{v}) ⟶ L.high.model.Ty :=
  L.closeType e (L.univalenceBody e b)

def closedUnivalence : (𝟭_ Kan.{v}) ⟶ L.high.model.Tm :=
  (L.closeTerm e (L.univalenceBody e b) (L.univalenceTerm e b)).val

theorem closedUnivalence_tp :
    L.closedUnivalence e b ≫ L.high.model.tp = L.closedUnivalenceType e b :=
  (L.closeTerm e (L.univalenceBody e b) (L.univalenceTerm e b)).property

theorem closedUnivalence_apply (σ : Γ ⟶ L.low.pairs) :
    L.instantiatePair e σ ≫
      (L.openTerm e (L.univalenceBody e b)
        ⟨L.closedUnivalence e b, L.closedUnivalence_tp e b⟩).val =
        σ ≫ (L.univalenceTerm e b).val :=
  L.closeTerm_apply e _ (L.univalenceTerm e b) σ

#print axioms closedUnivalence_tp
#print axioms closedUnivalence_apply

end SimplicialHoTT.Levels
