/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import FromUnivalence
import ExtractedFunext
import test.hott0

/-!
On HoTTLean's pinned release, by reflexivity: the derivation of `FromUnivalence` has the extracted
types `univalenceType` and `funextType` and the extracted value `funextValue`, and HoTTLean's
`HoTT0.funext₀₀` has type `funextType`. `scripts/check_frontend.py` does not run this file.
-/

open SimplicialHoTT.Funext.Extracted

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

example : Derived.univalence.tp = univalenceType := rfl
example : Derived.funext₀₀.tp = funextType := rfl
example : HoTT0.funext₀₀.tp = funextType := rfl
example : Derived.funext₀₀.val = funextValue := rfl

#print axioms SimplicialHoTT.Funext.Extracted.funextValue
