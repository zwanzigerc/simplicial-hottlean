/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.WitnessSpace
import SimplicialHoTT.Simplicial.Homotopy.InverseChange
import SimplicialHoTT.Simplicial.Homotopy.Extension

/-!
# A trivial fibration of chosen bi-inverses

For a weak equivalence between Kan fibrations, any specified choices of the two inverses and both
homotopies on a subobject extend simultaneously (`InverseData.extend_along_mono`, from
`InverseData.extend` and `TestFamily.map_weak`). There is no fibrancy hypothesis on the
parameters or on the base. The representing map `InverseData.forget w`, from the simplicial set
of inverse data to the base, therefore lifts against all monomorphisms: it is a trivial
fibration of the Kan–Quillen model structure. Maps to the witness space over a fixed parameter
classify bi-inverse data for the induced map of the two pullbacks (`InverseData.overEquiv`).

## Main definitions

* `InverseData.overEquiv`: maps to the witness space over a parameter `a` correspond to
  bi-inverse data for the map of test families over `a`.

## Main results

* `InverseData.extend_along_mono`: for a weak equivalence between Kan fibrations, inverse data
  extend along monomorphisms of parameters.
* `InverseData.forget_rlp`, `InverseData.forget_trivial`: for such a map, `forget w` lifts against
  all monomorphisms, so it is a trivial fibration.
* `InverseData.forget_fibration`, `InverseData.forget_weak`: `forget w` is then a Kan fibration
  and a weak equivalence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

namespace InverseData

/-- A map to the witness space over a fixed parameter classifies actual
bi-inverse data for the induced map of the two pullbacks. -/
def overEquiv (w : f ≫ q = p) (a : T ⟶ B) :
    {g : T ⟶ space w // g ≫ forget w = a} ≃
      BiInverse (TestFamily.proj p a) (TestFamily.proj q a) (TestFamily.map w a) :=
  (sectionsOver w a).trans (fibreEquiv w a)

variable (w : f ≫ q = p) [Fibration p] [Fibration q] [WeakEquivalence f]

/-- Bi-inverse extension over an arbitrary parameter, including the two prescribed interval maps:
for a weak equivalence `f` between Kan fibrations and a monomorphism `i : S ⟶ T`, inverse data
over `i ≫ a` extend to inverse data over `a` whose restriction along `i` is the given data. There
is no fibrancy hypothesis on `S`, `T` or `B`. -/
theorem extend_along_mono (a : T ⟶ B) (i : S ⟶ T) [Mono i]
    (d : InverseData w S) (hd : d.base = i ≫ a) :
    ∃ e : InverseData w T, e.base = a ∧ e.pull i = d :=
  extend a i d hd (TestFamily.map_weak w a) (TestFamily.map_weak w (i ≫ a))

/-- For a weak equivalence `f` between Kan fibrations, the projection `forget w` has the right
lifting property against monomorphisms: every lifting problem against a monomorphism has a
solution. -/
theorem forget_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (forget w) := by
  intro S T i hi
  have : Mono i := hi
  refine ⟨fun {g a} sq => ?_⟩
  obtain ⟨e, he, ed⟩ := extend_along_mono w a i (decode g) sq.w
  exact ⟨⟨⟨e.encode, by rw [← encode_pull, ed, encode_decode],
    by rw [encode_forget, he]⟩⟩⟩

/-- For a weak equivalence `f` between Kan fibrations, the projection `forget w` is a trivial
fibration. -/
theorem forget_trivial : trivialFibrations SSet (forget w) := by
  rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
  exact forget_rlp w

/-- For a weak equivalence `f` between Kan fibrations, the projection `forget w` is a Kan
fibration. -/
theorem forget_fibration : Fibration (forget w) :=
  ((mem_trivialFibrations_iff _).mp (forget_trivial w)).1

/-- For a weak equivalence `f` between Kan fibrations, the projection `forget w` is a weak
equivalence. -/
theorem forget_weak : WeakEquivalence (forget w) :=
  ((mem_trivialFibrations_iff _).mp (forget_trivial w)).2

end InverseData
end SimplicialHoTT.Labelled
