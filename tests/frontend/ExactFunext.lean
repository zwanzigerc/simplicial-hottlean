/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import test.hott0
import SimplicialHoTT.Syntax.Funext.Formation

/-!
Direct comparison with the declarations elaborated by HoTTLean's frontend.
The typing diagnostics below keep the empty and extended signatures separate.
-/
open SynthLean SimplicialHoTT.Funext

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

example : HoTT0.happly.l = 1 := rfl
example : HoTT0.happly.tp = happlyType := rfl
example : HoTT0.happly.val = happlyTerm := rfl

example : HoTT0.funext₀₀.l = 1 := rfl
example : HoTT0.funext₀₀.name = `HoTT0.funext₀₀ := rfl
example : HoTT0.funext₀₀.tp = funextType := rfl
example : HoTT0.funext₀₀.val = funextTerm := rfl

example : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.tp ≡ normalHapplyType :=
  happly_type_eq

example : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.happly.val ≡ normalHapply : normalHapplyType :=
  happly_eq

example : Axioms.empty Lean.Name ∣ [] ⊢[1] HoTT0.funext₀₀.tp ≡ normalFunextType :=
  funext_type_eq

namespace SimplicialHoTT.Funext.Upstream

theorem happly_wf : Axioms.empty Lean.Name ∣ [] ⊢[1] happlyTerm : happlyType :=
  HoTT0.happly.wf_val

theorem funext_type_wf : Axioms.empty Lean.Name ∣ [] ⊢[1] funextType :=
  HoTT0.funext₀₀.wf_tp

theorem axiom_wf : HoTT0.funext₀₀.snocAxioms ∣ [] ⊢[1] funextTerm : funextType :=
  HoTT0.funext₀₀.wf_val

#print axioms happly_wf
#print axioms funext_type_wf
#print axioms axiom_wf

end SimplicialHoTT.Funext.Upstream
