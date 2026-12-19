/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import test.hott0
import SimplicialHoTT.Syntax.FrontendAgreement
import SimplicialHoTTTest.StandardAxioms
import Lean.Util.CollectAxioms

/-!
The actual frontend constants occur in these goals. The conversion
derivations mention only the extracted syntax in the empty signature.
-/

open SynthLean SimplicialHoTT.Expanded

example : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.tp ≡ normalType :=
  type_eq

example : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.val ≡ normal : normalType :=
  value_eq

theorem extracted_wf : Axioms.empty Lean.Name ∣ [] ⊢[1] raw : rawType :=
  value_eq.wf_left.conv type_eq.symm_tp

/-- A diagnostic for the dependency introduced by mentioning the frontend
record itself in a theorem statement, even with the independent proof. -/
theorem using_fields : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.Identity.toEquiv₀₀.val :
    HoTT0.Identity.toEquiv₀₀.tp := extracted_wf

#print axioms type_eq
#print axioms value_eq
#print axioms extracted_wf

#print axioms using_fields

open Lean in
run_cmd do
  let allowed := SimplicialHoTTTest.standardAxioms
  for n in #[``type_eq, ``value_eq, ``extracted_wf] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  IO.println "Checked both conversions and the independent typing derivation."
