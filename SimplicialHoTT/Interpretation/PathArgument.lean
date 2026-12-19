/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.InterpretUnivalence

/-!
# The bound identity proof as a simplicial path

Let `L` be a pair of classifiers at inaccessible cutoffs `κ ≤ μ`, `e` a Russell universe embedding
of the lower universe into the upper one, and `σ : Γ ⟶ L.low.pairs` a generalized pair `(A, B)`
of lower codes over a Kan complex `Γ`. In the extension `Levels.pathDomain` of `Γ` by the upper
identity type `Id(A, B)` of the two codes, the bound identity proof `p : Id(A, B)` is read as a
simplicial path between the codes `A` and `B` (`Levels.pathArgument`): weaken `σ` to a map into
the total space of the upper identity type over all pairs of lower codes, and apply the
isomorphism `Classifier.identityIso` of that total space with the path object of the simplicial
set of lower codes. This path lies over `σ` (`pathArgument_over`), has endpoints `A` and `B`
(`pathArgument_src`, `pathArgument_tgt`), and the identity term coded from it is the variable `p`
(`pathArgument_var`). At this path, the interpreted pair `Operations.toEquivTerm` of transport and
the proof that it is an equivalence is the body of the J-defined comparison
`Levels.comparisonTerm` at `σ` and `p` (`comparison_body`).

## Main definitions

* `Levels.pathDomain`: the extension of `Γ` by the upper identity type of a pair of lower codes.
* `Levels.pathArgument`: the bound identity proof as a map to the Kan complex of paths of lower
  codes.

## Main results

* `Levels.pathArgument_over`, `Levels.pathArgument_src`, `Levels.pathArgument_tgt`: the path lies
  over `σ`, and its endpoints are the two codes.
* `Levels.pathArgument_var`: the identity term coded from the path is the bound variable.
* `Levels.comparison_body`: the body of the comparison at `σ` is `Operations.toEquivTerm` at the
  path.
-/

noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Levels
universe v

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)
    {Γ : Kan.{v}} (σ : Γ ⟶ L.low.pairs)

-- Unifies implicit arguments at default transparency, as Lean did before this option. Most
-- declarations of this module need it, so it is set for the whole module.
set_option backward.isDefEq.respectTransparency false

/-- The extension of `Γ` by the upper identity type `Id(A, B)` of the pair `σ = (A, B)` of lower
codes: the context of a bound identity proof `p : Id(A, B)`. -/
abbrev pathDomain := L.high.model.ext (σ ≫ L.sourceCode e)

/-- The bound identity proof `p : Id(A, B)` read as a simplicial path between the lower codes `A`
and `B`: the weakening of `σ`, from `pathDomain` to the total space of the upper identity type
over all pairs of lower codes, followed by the isomorphism `Classifier.identityIso` of that total
space with the path object of the lower codes. It lies over `σ` (`pathArgument_over`), and the
identity term coded from it is `p` (`pathArgument_var`). -/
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

/-- The upper identity term coded from the path `pathArgument` (`Classifier.pathTerm`) is the
bound variable `p` of `pathDomain`. -/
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

/-- The body of the J-defined comparison `comparisonTerm` at the pair `σ` and the bound identity
proof `p` is the interpreted pair `Operations.toEquivTerm` of transport and the proof that it is
an equivalence, at the path `pathArgument`. -/
theorem comparison_body :
    L.high.model.substWk σ (L.sourceCode e) ≫
      (L.high.bodies L.low L.down (L.sourceCode e)
        (L.high.model.disp (L.sourceCode e) ≫ L.targetCode e) (L.comparisonTerm e b)).val =
      L.pathArgument e σ ≫ (L.operations e).toEquivTerm.val := by
  apply ObjectProperty.hom_ext
  change L.high.wk (L.sourceCode e) σ ≫
      (L.high.bodies L.low L.down (L.sourceCode e)
        (L.high.model.disp (L.sourceCode e) ≫ L.targetCode e) (L.comparisonTerm e b)).val.hom =
        (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e L.hμ).hom) ≫ _
  rw [← L.high.readMap_x L.low L.down (L.sourceCode e) (L.targetCode e)]
  have ev : (L.high.readMap L.low L.down (L.sourceCode e) (L.targetCode e)
      (L.comparisonTerm e b)).val = L.higherMap e := by
    change (L.read _ _ (L.functionTerm _ _ _ _)).val = _
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [ev, higherMap]
  simp only [Category.assoc]
  exact congrArg (fun t => L.high.wk (L.sourceCode e) σ ≫
    (L.low.identityIso L.high e L.hμ).hom ≫ t.hom) (L.operations e).comparison_var

end SimplicialHoTT.Levels
