import SimplicialHoTT.Interpretation.CodeBinders
import SimplicialHoTT.Interpretation.ClosedUnivalence

/-!
# HoTTLean interpretation on Kan contexts

The reference syntax has levels 0 through 3. Restrict the existing tower
and its operations, retaining the chosen successor inclusions.
-/

noncomputable section
open CategoryTheory ChosenTerminal Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

abbrev seq : UHomSeq Kan.{v} := (K.tower D).truncate univMax

instance piSeq : (K.seq D).PiSeq := (K.formers D).piSeq univMax
instance sigSeq : (K.seq D).SigSeq := (K.formers D).sigSeq univMax
instance idSeq : (K.seq D).IdSeq := (K.formers D).idSeq univMax

theorem length_ok : univMax ≤ (K.seq D).length := le_rfl

theorem core_sound (χ : Type*) :
    Sound (Interpretation.empty χ (K.seq D)) (noAxioms χ) :=
  empty_sound χ _ (K.length_ok D)

abbrev lowerPair := K.levels D (show 0 < 1 from Nat.zero_lt_one)
abbrev embedding := (K.tower D).step 0

variable (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The mixed bi-inverse type in the context of two lower codes. -/
def uaBody : (K.seq D).twoCodes (K.length_ok D) ⟶ (D 1).model.Ty :=
  (K.lowerPair D).readPair (K.embedding D) ≫
    (K.lowerPair D).univalenceBody (K.embedding D) b

def uaTerm : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  (K.lowerPair D).closedUnivalence (K.embedding D) b

theorem uaTerm_tp :
    K.uaTerm D b ≫ (D 1).model.tp =
      FamilySyntax.witnessCode (K.seq D) (K.length_ok D) (K.uaBody D b) :=
  (K.lowerPair D).closedUnivalence_tp (K.embedding D) b

end Cutoffs
end SimplicialHoTT
