/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CardinalClassifier
import SimplicialHoTT.NaturalModel.FromSuccessorSquares

/-!
# The two classifying squares of a successor universe

For classifiers at inaccessible cutoffs `κ < μ`, the universe at `κ` embeds into the universe at
`μ` as a Russell universe. Both parts of the embedding are classifying squares of the universe at
`μ`. The display of the lower universe is a pullback of the upper display, which needs only
`κ ≤ μ` (`type_square`). The object of lower codes is itself `μ`-small over the point, so it is
the pullback of the upper display along a closed type (`code_square`).

## Main definitions

* `kanTerminal`: the terminal simplicial set as the chosen terminal Kan context.
* `Classifier.successor`: the Russell embedding of the universe at `κ` into the universe at `μ`.

## Main results

* `Classifier.type_square`: for `κ ≤ μ`, the display of the lower universe is classified by the
  upper universe.
* `Classifier.code_square`: for inaccessible `κ < μ`, the map from the object of lower codes to
  the point is classified by the upper universe.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- Choose the ambient terminal simplicial set as a Kan context. -/
scoped instance kanTerminal : ChosenTerminal Kan.{v} where
  terminal := ⟨⊤_ SSet, kan.terminalObj⟩
  isTerminal := IsTerminal.ofUniqueHom
    (fun X => ObjectProperty.homMk (terminal.from X.obj))
    (fun _ _ => ObjectProperty.hom_ext _ (terminalIsTerminal.hom_ext _ _))

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)

/-- Recode families without changing their fibres. This only needs κ ≤ μ. -/
theorem type_square (le : κ ≤ μ) : ClassifiedBy D.model.tp F.universeOf :=
  (F.principal _).mpr (D.small.mono le)

/-- The code space itself is small at the higher level. -/
theorem code_square (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ) :
    ClassifiedBy (ChosenTerminal.isTerminal.from D.model.Ty) F.universeOf := by
  apply (F.principal _).mpr
  change KanBelow μ (terminal.from D.base)
  exact ⟨D.fibrant, fun n _ => (Cardinal.mk_subtype_le _).trans_lt (D.codes_lt hκ hμ lt n)⟩

/-- The Russell embedding of the universe at `κ` into the universe at `μ`, for inaccessible
`κ < μ`: the lower display is a pullback of the upper one, and the lower codes are the terms of a
closed upper type. -/
def successor (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ) :
    UHom D.model F.model :=
  ofSuccessorSquares _ _ (D.type_square F lt.le) (D.code_square F hκ hμ lt)

end Classifier

end SimplicialHoTT
