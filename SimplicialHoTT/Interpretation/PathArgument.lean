import SimplicialHoTT.Interpretation.InterpretUnivalence

/-! # The bound identity proof as a simplicial path -/

noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Levels
universe v

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)
    {Γ : Kan.{v}} (σ : Γ ⟶ L.low.pairs)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false

abbrev pathDomain := L.high.model.ext (σ ≫ L.sourceCode e)

def pathArgument : L.pathDomain e σ ⟶ (L.operations e).pathCtx :=
  ObjectProperty.homMk (L.high.wk (L.sourceCode e) σ ≫
    (L.low.identityIso L.high e L.hμ).hom)

theorem pathArgument_over :
    L.pathArgument e σ ≫ (L.operations e).endpoints =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ := by
  apply ObjectProperty.hom_ext
  change (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e L.hμ).hom) ≫
      prod.lift (UniverseJ.p₀ L.low.base) (UniverseJ.p₁ L.low.base) =
        L.high.pairMap (σ ≫ L.sourceCode e) ≫ σ.hom
  rw [Category.assoc, Classifier.identityIso_over]
  exact L.high.wk_p _ _

theorem pathArgument_src :
    L.pathArgument e σ ≫ (L.operations e).src =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.first := by
  rw [← Category.assoc, ← L.pathArgument_over e σ, Category.assoc]
  exact congrArg (L.pathArgument e σ ≫ ·) (L.operations e).endpoints_first.symm

theorem pathArgument_tgt :
    L.pathArgument e σ ≫ (L.operations e).tgt =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.second := by
  rw [← Category.assoc, ← L.pathArgument_over e σ, Category.assoc]
  exact congrArg (L.pathArgument e σ ≫ ·) (L.operations e).endpoints_second.symm

theorem pathArgument_var :
    (L.pathArgument e σ).hom ≫ L.low.pathTerm L.high e L.hμ =
      L.high.x (σ ≫ L.sourceCode e) := by
  have t : (L.low.identityIso L.high e L.hμ).hom ≫ L.low.pathTerm L.high e L.hμ =
      L.high.x (L.sourceCode e) :=
    (KanPolynomial.ambient L.high.universeOf (L.sourceCode e)).isoIsPullback_hom_fst _ _
      (L.low.higherId_square L.high e L.hμ)
  change (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e L.hμ).hom) ≫ _ = _
  rw [Category.assoc, t, Classifier.wk_x]

variable (b : Bridge (L.low.ops L.hκ))

theorem comparison_body :
    L.high.model.substWk σ (L.sourceCode e) ≫
      (L.high.bodies L.low L.down (L.sourceCode e)
        (L.high.model.disp (L.sourceCode e) ≫ L.targetCode e) (L.comparisonTerm e b)).val =
      L.pathArgument e σ ≫ (L.operations e).toEquivTerm.val := by
  apply ObjectProperty.hom_ext
  change L.high.wk (L.sourceCode e) σ ≫
      (L.high.bodies L.low L.down (L.sourceCode e) _ (L.comparisonTerm e b)).val.hom =
        (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e L.hμ).hom) ≫ _
  rw [← L.high.readMap_x L.low L.down (L.sourceCode e) (L.targetCode e)]
  have ev : (L.high.readMap L.low L.down (L.sourceCode e) (L.targetCode e)
      (L.comparisonTerm e b)).val = L.higherMap e := by
    change (L.read _ _ (L.functionTerm _ _ _ _)).val = _
    rw [functionTerm, Equiv.apply_symm_apply]
  rw [ev, higherMap]
  simp only [Category.assoc]
  exact congrArg (fun t => L.high.wk (L.sourceCode e) σ ≫
    (L.low.identityIso L.high e L.hμ).hom ≫ t.hom) (L.operations e).comparison_var

end SimplicialHoTT.Levels
