import SimplicialHoTT.Agreement.FrontendUnivalence
import SimplicialHoTT.Soundness.SimplicialSoundness

/-! # The frontend comparison for labelled simplicial universes -/

noncomputable section
open CategoryTheory ChosenTerminal ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})

namespace Expanded
variable (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))
local notation "J" => interpretation K D b name
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "len" => K.length_ok D

theorem interpret_tp :
    interpret (J) len ≫ (D 1).model.tp = (L).closeType (E) (Univalence.arrowCode K D) := by
  rw [agreement K D (J) b]
  exact Univalence.closedComparison_tp K D b

/-- At every generalized pair of codes the two applications give the original J map. -/
theorem agreement_at {Γ : Kan.{v}} (σ : Γ ⟶ (D 0).pairs) :
    (L).instantiatePair (E) σ ≫
      ((L).openTerm (E) (Univalence.arrowCode K D)
        ⟨interpret (J) len, interpret_tp K D b⟩).val =
      σ ≫ ((L).comparisonTerm (E) b).val := by
  have eq : (⟨interpret (J) len, interpret_tp K D b⟩ :
      (L).high.Tm ((L).closeType (E) (Univalence.arrowCode K D))) =
      (L).closeTerm (E) (Univalence.arrowCode K D) ((L).comparisonTerm (E) b) :=
    Subtype.ext (agreement K D (J) b)
  erw [eq]
  exact (L).closeTerm_apply (E) _ _ σ

/-- Interpret the witness in the theory with only the univalence axiom. -/
def witnessValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  letI : Fact ((J).Wf len signature) := ⟨wf K D b name raw _ (raw_mem K D _ b)⟩
  Model.UnstructuredUniverse.Interpretation.interpTm (I := J) (slen := len) witness_wf

theorem witness_eq : witnessValue K D b = K.uaTerm D b := by
  have : Fact ((J).Wf len signature) := ⟨wf K D b name raw _ (raw_mem K D _ b)⟩
  refine Part.mem_unique
    (Model.UnstructuredUniverse.Interpretation.interpTm_mem (I := J) (slen := len) witness_wf)
    ((J).mem_ofTerm_ax.mpr ⟨K.uaTerm D b, rfl, ?_⟩)
  change K.uaTerm D b = isTerminal.from (K.seq D).nilCObj.1 ≫ K.uaTerm D b
  rw [show isTerminal.from (K.seq D).nilCObj.1 = 𝟙 (𝟭_ Kan.{v}) from isTerminal.hom_ext _ _]
  exact (Category.id_comp _).symm

end Expanded

namespace Direct

abbrev frontend := Expanded.interpretation K (classifiers K) (bridgeAt (K.inaccessible 0))
  Expanded.name

theorem toEquiv_agreement :
    Expanded.interpret (frontend K) (K.length_ok (classifiers K)) =
      Univalence.closedComparison K (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.agreement K (classifiers K) _ _

theorem frontend_sound : Sound (frontend K) Expanded.signature :=
  Expanded.frontend_sound K (classifiers K) (bridgeAt (K.inaccessible 0))

theorem univalence_value :
    Expanded.witnessValue K (classifiers K) (bridgeAt (K.inaccessible 0)) =
      K.uaTerm (classifiers K) (bridgeAt (K.inaccessible 0)) :=
  Expanded.witness_eq K (classifiers K) (bridgeAt (K.inaccessible 0))

end Direct

#print axioms Expanded.raw_wf
#print axioms Expanded.signature_wf
#print axioms Expanded.witness_wf
#print axioms Expanded.agreement_at
#print axioms Direct.toEquiv_agreement
#print axioms Direct.frontend_sound
#print axioms Direct.univalence_value

end SimplicialHoTT
