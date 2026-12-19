/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest
import Lean.Util.CollectAxioms

/-! Audit each declaration, including auxiliary declarations, against the allowlist
`SimplicialHoTTTest.standardAxioms`. Every local source module must be reachable from the entry
points `SimplicialHoTT` and `SimplicialHoTTTest`. -/
open Lean

run_cmd do
  let some input ← IO.getEnv "CHECK_MODULES" | throwError "Run python3 scripts/check.py"
  let modules := (input.splitOn " ").map String.toName
  unless modules.contains `SimplicialHoTT do throwError "Missing SimplicialHoTT"
  let allow := SimplicialHoTTTest.standardAxioms
  let env ← getEnv
  let mut total := 0
  for mod in modules do
    let some i := env.getModuleIdx? mod
      | throwError "{mod} is not imported by SimplicialHoTT or SimplicialHoTTTest"
    let names := env.header.moduleData[i.toNat]!.constNames
    for name in names do
      for ax in ← collectAxioms name do
        unless allow.contains ax do
          throwError "Unexpected axiom {ax} in {name} ({mod})"
    total := total + names.size
  IO.println s!"Checked {total} constants in {modules.length} modules against {allow}."
