import SimplicialHoTT.NaturalModel.Russell

/-! The two choices giving a Russell universe embedding. -/
noncomputable section
open CategoryTheory ChosenTerminal Model Model.UnstructuredUniverse

namespace SimplicialHoTT

variable {C : Type*} [Category C] [ChosenTerminal C]

/-- Choose the cartesian change of codes and the type of lower codes once,
before any substitution into a particular context. -/
def ofSuccessorSquares (M N : UnstructuredUniverse C)
    (types : ∃ (a : M.Ty ⟶ N.Ty) (b : M.Tm ⟶ N.Tm), IsPullback b M.tp N.tp a)
    (codes : ∃ (u : (𝟭_ C) ⟶ N.Ty) (t : M.Ty ⟶ N.Tm),
      IsPullback t (isTerminal.from M.Ty) N.tp u) : UHom M N where
  mapTy := types.choose
  mapTm := types.choose_spec.choose
  pb := types.choose_spec.choose_spec
  U := codes.choose
  asTm := codes.choose_spec.choose
  U_pb := codes.choose_spec.choose_spec

end SimplicialHoTT
