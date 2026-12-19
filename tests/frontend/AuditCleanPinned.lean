/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.Funext.DerivedFunext
import SimplicialHoTTTest.StandardAxioms
import Lean.Util.CollectAxioms

/-!
Lean 4.25 traverses all reachable definitions anew for each collectAxioms
call. Share its visited set over the declarations of each module.
-/
open Lean

run_cmd do
  let env ← getEnv
  let allow := SimplicialHoTTTest.standardAxioms
  for mod in
      #[`SimplicialHoTT.Syntax.Funext.RawFunext, `SimplicialHoTT.Syntax.Funext.Formation,
      `SimplicialHoTT.Syntax.Funext.UnivalenceInput, `SimplicialHoTT.Syntax.Funext.DerivedFunext] do
    let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    let audit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
    let (_, state) := (audit.run env).run {}
    for ax in state.axioms do
      unless allow.contains ax do
        throwError "Unexpected axiom {ax} in {mod}"
    IO.println s!"Checked {names.size} declarations in {mod} against {allow}."
