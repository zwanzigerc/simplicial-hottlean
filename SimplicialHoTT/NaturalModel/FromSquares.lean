/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.Adapters

/-!
# Π- and Σ-structures from classifying squares

A `PolymorphicPi M N T` is a square exhibiting the map `M.Ptp.map N.tp` as a pullback of `T.tp`,
and a `PolymorphicSigma M N T` is one exhibiting `M.compP N` as a pullback of `T.tp`
(`Adapters`). When such squares exist, that is, when these maps are classified by the universe `T`
(`ClassifiedBy`), choosing a classifying square once gives the Π- or Σ-structure (`piOfSquare`,
`sigmaOfSquare`), and through `toUnstructured` HoTTLean's elementary Π- and Σ-types with their
equations in every context (`strictPi`, `strictSigma`). The universes of the simplicial model
satisfy these conditions (`Simplicial/Clan/SimplicialFormers`; `Univalence/CardinalFormers`, when
the cutoff of `T` is inaccessible and bounds those of `M` and `N`).

## Main definitions

* `ClassifiedBy`: a map is a pullback of the projection of a universe.
* `piOfSquare`, `sigmaOfSquare`: the Π- and Σ-structures given by a chosen classifying square.
* `strictPi`, `strictSigma`: the corresponding unstructured Π- and Σ-structures.
-/
noncomputable section
open CategoryTheory Model
namespace SimplicialHoTT
variable {Ctx : Type*} [Category Ctx] {R : MorphismProperty Ctx}
  [StructuredUniverse.HasPolynomials R]

variable (M N T : StructuredUniverse R)

/-- A map `p`, for instance a generic family, is classified by the target universe `T`: it is a
pullback of `T.tp` along some map into `T.Ty`. Only the existence of the square is asserted. -/
def ClassifiedBy {E B : Ctx} (p : E ⟶ B) (T : StructuredUniverse R) : Prop :=
  ∃ (χ : B ⟶ T.Ty) (t : E ⟶ T.Tm), IsPullback t p T.tp χ

/-- The Π-structure of a chosen classifying square of the generic family `M.Ptp.map N.tp`: its
classifying map is `Pi` and its top map is `lam`. -/
def piOfSquare (h : ClassifiedBy (M.Ptp.map N.tp) T) :
    StructuredUniverse.PolymorphicPi M N T where
  Pi := h.choose
  lam := h.choose_spec.choose
  Pi_pullback := h.choose_spec.choose_spec

/-- The Σ-structure of a chosen classifying square of the composite projection `M.compP N`: its
classifying map is `Sig` and its top map is `pair`. -/
def sigmaOfSquare (h : ClassifiedBy (M.compP N) T) :
    StructuredUniverse.PolymorphicSigma M N T where
  Sig := h.choose
  pair := h.choose_spec.choose
  Sig_pullback := h.choose_spec.choose_spec

/-- HoTTLean's unstructured Π-structure obtained from `piOfSquare` by `toUnstructured`, with its
equations in every context. -/
def strictPi (h : ClassifiedBy (M.Ptp.map N.tp) T) :
    UnstructuredUniverse.PolymorphicPi M.toUnstructuredUniverse
      N.toUnstructuredUniverse T.toUnstructuredUniverse :=
  (piOfSquare M N T h).toUnstructured

/-- HoTTLean's unstructured Σ-structure obtained from `sigmaOfSquare` by `toUnstructured`, with
its equations in every context. -/
def strictSigma (h : ClassifiedBy (M.compP N) T) :
    UnstructuredUniverse.PolymorphicSigma M.toUnstructuredUniverse
      N.toUnstructuredUniverse T.toUnstructuredUniverse :=
  (sigmaOfSquare M N T h).toUnstructured

end SimplicialHoTT
