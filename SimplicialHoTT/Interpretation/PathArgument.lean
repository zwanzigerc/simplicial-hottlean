/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.InterpretUnivalence

/-!
# The bound identity proof as a simplicial path

Let `L` be a pair of Kan levels, `e` a Russell universe embedding of the lower universe into the
upper one, and `σ : Γ ⟶ L.low.pairs` a generalized pair `(A, B)` of lower codes over a Kan complex
`Γ`. In the extension `KanLevelPair.pathDomain` of `Γ` by the upper identity type `Id(A, B)` of the
two codes, the bound identity proof `p : Id(A, B)` is read as a simplicial path between the codes
`A` and `B` (`KanLevelPair.pathArgument`): weaken `σ` to a map into the total space of the upper
identity type over all pairs of lower codes, and apply the isomorphism `FibrantDisplay.identityIso`
of that total space with the path object of the simplicial set of lower codes. This path lies over
`σ` (`pathArgument_over`), has endpoints `A` and `B` (`pathArgument_src`, `pathArgument_tgt`), and
the identity term coded from it is the variable `p` (`pathArgument_var`). For any bridge `b` for
the operations of the lower level, the interpreted pair `Operations.toEquivTerm` of transport and
the proof that it is an equivalence is, at this path, the body of the J-defined comparison
`KanLevelPair.comparisonTerm` at `σ` and `p` (`comparison_body`).

For a pair `L : Levels` of classifiers at inaccessible cutoffs `κ ≤ μ`, these are the constructions
and results for its pair of Kan levels (`Levels.toKanLevelPair`).

## Main definitions

* `KanLevelPair.pathDomain`: the extension of `Γ` by the upper identity type of a pair of lower
  codes.
* `KanLevelPair.pathArgument`: the bound identity proof as a map to the Kan complex of paths of
  lower codes.
* `Levels.pathDomain`, `Levels.pathArgument`: the same for `Levels`.

## Main results

* `KanLevelPair.pathArgument_over`, `KanLevelPair.pathArgument_src`,
  `KanLevelPair.pathArgument_tgt`: the path lies over `σ`, and its endpoints are the two codes.
* `KanLevelPair.pathArgument_var`: the identity term coded from the path is the bound variable.
* `KanLevelPair.comparison_body`: the body of the comparison at `σ` is `Operations.toEquivTerm` at
  the path.
* `Levels.pathArgument_over`, `Levels.pathArgument_src`, `Levels.pathArgument_tgt`,
  `Levels.pathArgument_var`, `Levels.comparison_body`: the same for `Levels`.
-/

noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanLevelPair
universe v

variable (L : KanLevelPair.{v}) (e : L.low.model.UHom L.high.model)
    {Γ : Kan.{v}} (σ : Γ ⟶ L.low.pairs)

/-- The extension of `Γ` by the upper identity type `Id(A, B)` of the pair `σ = (A, B)` of lower
codes: the context of a bound identity proof `p : Id(A, B)`. -/
abbrev pathDomain := L.high.model.ext (σ ≫ L.sourceCode e)

/-- The bound identity proof `p : Id(A, B)` read as a simplicial path between the lower codes `A`
and `B`: the weakening of `σ`, from `pathDomain` to the total space of the upper identity type
over all pairs of lower codes, followed by the isomorphism `FibrantDisplay.identityIso` of that
total space with the path object of the lower codes. It lies over `σ` (`pathArgument_over`), and
the identity term coded from it is `p` (`pathArgument_var`). -/
def pathArgument : L.pathDomain e σ ⟶ (L.operations e).pathCtx :=
  ObjectProperty.homMk (L.high.wk (L.sourceCode e) σ ≫
    (L.low.identityIso L.high e).hom)

/-- The path `pathArgument` lies over the pair `σ` of lower codes. -/
theorem pathArgument_over :
    L.pathArgument e σ ≫ (L.operations e).endpoints =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ := by
  apply ObjectProperty.hom_ext
  change (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e).hom) ≫
      prod.lift (UniverseJ.p₀ L.low.base) (UniverseJ.p₁ L.low.base) =
        L.high.pairMap (σ ≫ L.sourceCode e) ≫ σ.hom
  rw [Category.assoc, FibrantDisplay.identityIso_over]
  exact L.high.wk_p _ _

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The source of the path `pathArgument` is the first code of the pair `σ`. -/
theorem pathArgument_src :
    L.pathArgument e σ ≫ (L.operations e).src =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.first := by
  rw [← Category.assoc, ← L.pathArgument_over e σ, Category.assoc]
  exact congrArg (L.pathArgument e σ ≫ ·) (L.operations e).endpoints_first.symm

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The target of the path `pathArgument` is the second code of the pair `σ`. -/
theorem pathArgument_tgt :
    L.pathArgument e σ ≫ (L.operations e).tgt =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.second := by
  rw [← Category.assoc, ← L.pathArgument_over e σ, Category.assoc]
  exact congrArg (L.pathArgument e σ ≫ ·) (L.operations e).endpoints_second.symm

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The upper identity term coded from the path `pathArgument` (`FibrantDisplay.pathTerm`) is the
bound variable `p` of `pathDomain`. -/
theorem pathArgument_var :
    (L.pathArgument e σ).hom ≫ L.low.pathTerm L.high e =
      L.high.x (σ ≫ L.sourceCode e) := by
  have t : (L.low.identityIso L.high e).hom ≫ L.low.pathTerm L.high e =
      L.high.x (L.sourceCode e) :=
    (KanPolynomial.ambient L.high.universeOf (L.sourceCode e)).isoIsPullback_hom_fst _ _
      (L.low.higherId_square L.high e)
  change (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e).hom) ≫ _ = _
  rw [Category.assoc, t, FibrantDisplay.wk_x]

variable (b : Bridge L.lowOps)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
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
        (L.high.wk (L.sourceCode e) σ ≫ (L.low.identityIso L.high e).hom) ≫ _
  rw [← L.high.readMap_x L.low L.down (L.sourceCode e) (L.targetCode e)]
  have ev : (L.high.readMap L.low L.down (L.sourceCode e) (L.targetCode e)
      (L.comparisonTerm e b)).val = L.higherMap e := by
    change (L.read _ _ (L.functionTerm _ _ _ _)).val = _
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [ev, higherMap]
  simp only [Category.assoc]
  exact congrArg (fun t => L.high.wk (L.sourceCode e) σ ≫
    (L.low.identityIso L.high e).hom ≫ t.hom) (L.operations e).comparison_var

end SimplicialHoTT.KanLevelPair

namespace SimplicialHoTT.Levels
universe v

variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model)
    {Γ : Kan.{v}} (σ : Γ ⟶ L.low.pairs)

/-- The extension of `Γ` by the upper identity type `Id(A, B)` of the pair `σ = (A, B)` of lower
codes: the context of a bound identity proof `p : Id(A, B)`. -/
abbrev pathDomain := L.high.model.ext (σ ≫ L.sourceCode e)

/-- The bound identity proof `p : Id(A, B)` read as a simplicial path between the lower codes `A`
and `B`: the weakening of `σ`, from `pathDomain` to the total space of the upper identity type
over all pairs of lower codes, followed by the isomorphism `Classifier.identityIso` of that total
space with the path object of the lower codes. It lies over `σ` (`pathArgument_over`), and the
identity term coded from it is `p` (`pathArgument_var`). -/
def pathArgument : L.pathDomain e σ ⟶ (L.operations e).pathCtx :=
  L.toKanLevelPair.pathArgument e σ

theorem pathArgument_over :
    L.pathArgument e σ ≫ (L.operations e).endpoints =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ :=
  L.toKanLevelPair.pathArgument_over e σ

theorem pathArgument_src :
    L.pathArgument e σ ≫ (L.operations e).src =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.first :=
  L.toKanLevelPair.pathArgument_src e σ

theorem pathArgument_tgt :
    L.pathArgument e σ ≫ (L.operations e).tgt =
      L.high.model.disp (σ ≫ L.sourceCode e) ≫ σ ≫ L.low.second :=
  L.toKanLevelPair.pathArgument_tgt e σ

/-- The upper identity term coded from the path `pathArgument` (`Classifier.pathTerm`) is the
bound variable `p` of `pathDomain`. -/
theorem pathArgument_var :
    (L.pathArgument e σ).hom ≫ L.low.pathTerm L.high e L.hμ =
      L.high.x (σ ≫ L.sourceCode e) :=
  L.toKanLevelPair.pathArgument_var e σ

variable (b : Bridge (L.low.ops L.hκ))

/-- The body of the J-defined comparison `comparisonTerm` at the pair `σ` and the bound identity
proof `p` is the interpreted pair `Operations.toEquivTerm` of transport and the proof that it is
an equivalence, at the path `pathArgument`. -/
theorem comparison_body :
    L.high.model.substWk σ (L.sourceCode e) ≫
      (L.high.bodies L.low L.down (L.sourceCode e)
        (L.high.model.disp (L.sourceCode e) ≫ L.targetCode e) (L.comparisonTerm e b)).val =
      L.pathArgument e σ ≫ (L.operations e).toEquivTerm.val :=
  L.toKanLevelPair.comparison_body e σ b

end SimplicialHoTT.Levels
