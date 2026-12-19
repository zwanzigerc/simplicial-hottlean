/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Unstructured.Interpretation
import SimplicialHoTTTest.StandardAxioms
import Lean.Util.CollectAxioms

/-! Audit the original and the generalized interpreter in separate Lean processes. -/

open Lean

#print axioms Model.UnstructuredUniverse.Interpretation.ofType_ofTerm_sound

run_cmd do
  let allowed := SimplicialHoTTTest.standardAxioms
  let env ← getEnv
  let some i := env.getModuleIdx? `HoTTLean.Model.Unstructured.Interpretation
    | throwError "Interpreter is missing"
  let names := env.header.moduleData[i.toNat]!.constNames
  for n in names do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {names.size} declarations of the pinned interpreter."
