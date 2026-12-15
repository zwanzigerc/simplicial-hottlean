import SimplicialHoTT.Hierarchy.CardinalClassifier
import SimplicialHoTT.Hierarchy.FromSuccessorSquares

/-! # The two classifying squares of a successor universe -/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse ClanPresentation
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

def successor (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ) :
    UHom D.model F.model :=
  ofSuccessorSquares _ _ (D.type_square F lt.le) (D.code_square F hκ hμ lt)

end Classifier

variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

def successor : UHom (classifier κ hκ).model (classifier μ hμ).model :=
  (classifier κ hκ).successor (classifier μ hμ) hκ hμ lt

end Direct

#print axioms Direct.successor
end SimplicialHoTT
