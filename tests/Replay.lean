/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import LeanChecker

/-! Replay each local module through the kernel with its own imports. -/
#eval show IO Unit from do
  let some input ← IO.getEnv "CHECK_MODULES"
    | throw <| IO.userError "Run python3 scripts/check.py --replay"
  let modules := input.splitOn " "
  for name in modules do
    IO.println s!"Replaying {name}"
    replayFromImports name.toName
  IO.println s!"Replayed {modules.length} modules."
