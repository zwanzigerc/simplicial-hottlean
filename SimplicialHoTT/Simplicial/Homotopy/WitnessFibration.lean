import SimplicialHoTT.Simplicial.Homotopy.WitnessSpace
import SimplicialHoTT.Simplicial.Homotopy.InverseChange
import SimplicialHoTT.Simplicial.Homotopy.Extension

/-!
# A trivial fibration of chosen bi-inverses

For a weak equivalence between Kan fibrations, any specified choices of the
two inverses and both homotopies on a subobject extend simultaneously.
The representing map therefore lifts against all monomorphisms.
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

/-- Bi-inverse extension over an arbitrary parameter, including the two
prescribed interval maps. There is no fibrancy hypothesis on S, T or B. -/
theorem extend_along_mono (a : T ⟶ B) (i : S ⟶ T) [Mono i]
    (d : InverseData w S) (hd : d.base = i ≫ a) :
    ∃ e : InverseData w T, e.base = a ∧ e.pull i = d :=
  extend a i d hd (TestFamily.map_weak w a) (TestFamily.map_weak w (i ≫ a))

/-- Every lifting problem against a monomorphism has a solution. -/
theorem forget_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (forget w) := by
  intro S T i hi
  have : Mono i := hi
  refine ⟨fun {g a} sq => ?_⟩
  obtain ⟨e, he, ed⟩ := extend_along_mono w a i (decode g) sq.w
  exact ⟨⟨⟨e.encode, by rw [← encode_pull, ed, encode_decode],
    by rw [encode_forget, he]⟩⟩⟩

theorem forget_trivial : trivialFibrations SSet (forget w) := by
  rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
  exact forget_rlp w

theorem forget_fibration : Fibration (forget w) :=
  ((mem_trivialFibrations_iff _).mp (forget_trivial w)).1

theorem forget_weak : WeakEquivalence (forget w) :=
  ((mem_trivialFibrations_iff _).mp (forget_trivial w)).2

end InverseData
end SimplicialHoTT.Labelled
