import SimplicialHoTT.Funext.DerivedFunext
import SimplicialHoTT.Funext.InterpretFunext

/-!
# Dependent function extensionality from the interpreted univalence witness

The syntax proof uses only the single univalence declaration. The statements
below identify that declaration with the one already interpreted by the model.
-/
noncomputable section
open CategoryTheory ChosenTerminal ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
attribute [local semireducible] Expr.up
namespace SimplicialHoTT
universe v

namespace Funext

theorem input_type : Input.statement = Expanded.univalenceType Expanded.raw := by rfl
theorem input_witness : Input.witness = Expanded.witness := by rfl
theorem input_signature : Input.signature = Expanded.signature := by rfl

/-- The witness has the exact type extracted from the example. -/
theorem derived_wf : Expanded.signature ∣ [] ⊢[1] Derivation.value : funextType :=
  input_signature ▸ Derivation.value_wf

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The interpretation, uniform in the chosen presentation of the universes. -/
def derived : (K.lowerPair D).high.Tm (interpretedType K D b) :=
  interpret K D b derived_wf

theorem derived_tp : (derived K D b).val ≫ (D 1).model.tp = interpretedType K D b :=
  interpret_tp K D b derived_wf

end Funext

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

#print axioms Funext.derived_wf
#print axioms Funext.derived
#print axioms Funext.derived_tp
#print axioms Direct.funext₀₀
#print axioms Direct.funext₀₀_mem
end SimplicialHoTT
