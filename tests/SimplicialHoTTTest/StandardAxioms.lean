/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# The axiom allowlist

Every declaration of this package, and of the vendored libraries it builds, may depend on the three
axioms of Lean's core library listed in `standardAxioms` and on no other axiom. This is the only
such list: `tests/Audit.lean` (run by `scripts/check.py`) checks every declaration against it;
on HoTTLean's pinned Lean release, `scripts/check_frontend.py` checks the conversion certificate
(`PinnedBridge`), the function extensionality certificates (`AuditCleanPinned`), the interpreter
(`SizeAudit`) and `SameUniverse` (`SameUniverseAxioms`) against it; the audit of `interop/pr178`
checks the bridge against it; and `assert_standard_axioms` checks named results.

The module imports only Lean, so that the pinned check can compile it on the older release.
-/

namespace SimplicialHoTTTest

open Lean Elab Command

/-- The axioms a declaration may depend on: propositional extensionality, the axiom of choice and
the soundness of quotients. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- `assert_standard_axioms c₁ … cₙ` fails unless each named constant depends on no axiom outside
`standardAxioms`. -/
elab "assert_standard_axioms " ids:(ppSpace ident)+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let extra := (← collectAxioms name).filter (!standardAxioms.contains ·)
    unless extra.isEmpty do
      throwErrorAt id "{name} depends on {extra}, outside {standardAxioms}"

end SimplicialHoTTTest
