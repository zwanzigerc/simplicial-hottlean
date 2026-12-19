/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import test.hott0

/-!
Prints, on HoTTLean's pinned release, the elaborated types, values and levels of `HoTT0.happly`
and `HoTT0.funext₀₀` and the name of the axiom. `scripts/check_frontend.py` renders the output
with `scripts/funext/extract.py` and compares it with `SimplicialHoTT/Syntax/Funext/RawFunext.lean`.
-/

open SynthLean

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.fieldNotation false

#reduce HoTT0.happly.tp
#reduce HoTT0.happly.val
#reduce HoTT0.funext₀₀.tp
#reduce HoTT0.funext₀₀.val
#reduce HoTT0.happly.l
#reduce HoTT0.funext₀₀.l
#reduce HoTT0.funext₀₀.name
