import SimplicialHoTT.Direct.Agreement
import SimplicialHoTT.Interpretation.InterpretFunext
import SimplicialHoTT.Interpretation.ModelFunext

/-! # The direct presentation: function extensionality -/

noncomputable section

section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

def funextOf :=
  Funext.interpret K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

theorem funextOf_mem :
    (funextOf K ht).val ∈ (frontend K).ofTerm (K.seq (classifiers K)).nilCObj 1 t
      (ht.lt_slen (K.length_ok (classifiers K))) :=
  Funext.interpret_mem K (classifiers K) (bridgeAt (K.inaccessible 0)) ht

end Direct

#print axioms Direct.funextOf
#print axioms Direct.funextOf_mem
end SimplicialHoTT
end

section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
attribute [local semireducible] Expr.up
namespace SimplicialHoTT
universe v

namespace Direct
variable (K : Cutoffs.{v})

/-- The exact function extensionality type has a global term. -/
def funext₀₀ :=
  funextOf K Funext.derived_wf

theorem funext₀₀_mem :
    (funext₀₀ K).val ∈ (frontend K).ofTerm (K.seq (classifiers K)).nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen (K.length_ok (classifiers K))) :=
  funextOf_mem K Funext.derived_wf

end Direct

#print axioms Direct.funext₀₀
#print axioms Direct.funext₀₀_mem
end SimplicialHoTT
end
