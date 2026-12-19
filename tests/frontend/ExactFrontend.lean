/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import test.hott0
import SimplicialHoTT.Syntax.RawFrontend

/-!
On HoTTLean's pinned release, by reflexivity: the expressions of `SimplicialHoTT.Syntax.RawFrontend`
are the frontend's types and values of `isSection₀₀`, `isEquiv₀₀`, `transport₀`,
`isEquiv₀₀_transport₀` and `Identity.toEquiv₀₀`, whose level is 1. `upstream_wf` is the typing
derivation stored in the frontend's record of `Identity.toEquiv₀₀`.
-/

open SynthLean SimplicialHoTT.Expanded SimplicialHoTT.Expanded.Extracted

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

example : HoTT0.isSection₀₀.tp = sectionType := rfl
example : HoTT0.isSection₀₀.val = sectionTerm := rfl
example : HoTT0.isEquiv₀₀.tp = predicateType := rfl
example : HoTT0.isEquiv₀₀.val = predicateTerm := rfl
example : HoTT0.transport₀.tp = transportType := rfl
example : HoTT0.transport₀.val = transportTerm := rfl
example : HoTT0.isEquiv₀₀_transport₀.tp = proofType := rfl
example : HoTT0.isEquiv₀₀_transport₀.val = proofTerm := rfl
example : HoTT0.Identity.toEquiv₀₀.tp = rawType := rfl
example : HoTT0.Identity.toEquiv₀₀.val = raw := rfl

example : HoTT0.Identity.toEquiv₀₀.l = 1 := rfl
theorem upstream_wf :
    Axioms.empty Lean.Name ∣ [] ⊢[1] raw : rawType :=
  HoTT0.Identity.toEquiv₀₀.wf_val

#print axioms upstream_wf
