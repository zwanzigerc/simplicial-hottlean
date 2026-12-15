import HoTTLean.Model.Unstructured.Interpretation
import Lean.Util.CollectAxioms

/-! Audit the original and the generalized interpreter in separate Lean processes. -/

open Lean

#print axioms Model.UnstructuredUniverse.Interpretation.ofType_ofTerm_sound

run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let some i := env.getModuleIdx? `HoTTLean.Model.Unstructured.Interpretation
    | throwError "Interpreter is missing"
  let names := env.header.moduleData[i.toNat]!.constNames
  for n in names do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {names.size} declarations of the pinned interpreter."
