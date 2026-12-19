/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.UHom

/-!
# Russell universe embeddings from two classifying squares

A Russell universe embedding `UHom M N` of a universe `M` into a universe `N` is a square
exhibiting `M.tp` as a pullback of `N.tp`, together with a type `U` of `N` in the empty context
and a square exhibiting `M.Ty` as the pullback of `N.tp` along `U`: the types of `M` are the
terms of `N` of type `U`. `ofSuccessorSquares` makes the two choices giving such an
embedding, from the existence of both squares. The simplicial tower obtains its successor
embeddings this way (`Univalence/Successor`).

## Main definitions

* `ofSuccessorSquares`: the Russell universe embedding given by two chosen pullback squares.
-/
noncomputable section
open CategoryTheory ChosenTerminal Model Model.UnstructuredUniverse

namespace SimplicialHoTT

variable {C : Type*} [Category C] [ChosenTerminal C]

/-- The Russell universe embedding of `M` into `N` given by a square exhibiting `M.tp` as a
pullback of `N.tp` (`types`) and one exhibiting `M.Ty` as the pullback of `N.tp` along a type
`U` of `N` in the empty context (`codes`). Choose the cartesian change of codes and the type of
lower codes once, before any substitution into a particular context. -/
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
