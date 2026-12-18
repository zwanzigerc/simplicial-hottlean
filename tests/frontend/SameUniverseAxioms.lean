import SimplicialHoTTTest.SameUniverse
import SimplicialHoTTTest.StandardAxioms

/-! With the size patch on the pinned release, the original context equation `sameCtx` uses only
the standard axioms. -/

#assert_standard_axioms SimplicialHoTT.SizeCheck.sameCtx
