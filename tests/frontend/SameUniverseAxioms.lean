/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTTTest.SameUniverse
import SimplicialHoTTTest.StandardAxioms

/-! With the size patch on the pinned release, the original context equation `sameCtx` uses only
the standard axioms. -/

assert_standard_axioms SimplicialHoTT.SizeCheck.sameCtx
