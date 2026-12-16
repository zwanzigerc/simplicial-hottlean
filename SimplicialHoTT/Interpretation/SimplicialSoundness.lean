import SimplicialHoTT.Interpretation.InterpretUnivalence

/-! # Interpreting HoTTLean in simplicial sets -/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

variable (K : Cutoffs.{v})

#print axioms Univalence.theory_wf
#print axioms Univalence.witnessAtPair_mem
#print axioms Univalence.evaluated_apply

end SimplicialHoTT
