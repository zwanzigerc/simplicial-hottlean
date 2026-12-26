/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge
import SimplicialHoTTTest.StandardAxioms
import Lean.Util.CollectAxioms

/-!
Audit all declarations in the bridge and the loaded model, including
auxiliary declarations. The test frontend lives in a separate environment.
-/
open Lean

run_cmd do
  let env ← getEnv
  for mod in [`Bridge, `HoTTLean.Model.Structured.Interpretation,
      `HoTTLean.Model.Unstructured.Hurewicz, `HoTTLean.ForMathlib.CategoryTheory.Clan,
      `SimplicialHoTT.Direct.Agreement, `Bridge.GenericFrontend] do
    unless (env.getModuleIdx? mod).isSome do throwError "Missing import {mod}"
  unless (env.getModuleIdx? `HoTTLeanTest.hott0).isNone do
    throwError "The independent proof must not import the frontend record"
  let allowed := SimplicialHoTTTest.standardAxioms
  let roots := #[`Bridge, `SimplicialHoTT, `PaperLib, `TauCeti, `KanQuillenCompat]
  let mut total := 0
  let mut modules := 0
  let mut bridge := 0
  for mod in env.header.moduleNames do
    if roots.contains mod.getRoot then
      let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
      let names := env.header.moduleData[i.toNat]!.constNames
      for name in names do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name} ({mod})"
      if mod.getRoot == `Bridge then
        IO.println s!"{mod}  {names.size} declarations"
        bridge := bridge + names.size
      total := total + names.size
      modules := modules + 1
  IO.println
    s!"Checked {total} declarations in {modules} modules including {bridge} bridge declarations."
  IO.println s!"Allowed axioms {allowed}."
  if let some path ← IO.getEnv "BRIDGE_MODULE_LIST" then
    let names := env.header.moduleNames.filter (fun n => roots.contains n.getRoot)
    IO.FS.writeFile path (String.intercalate " " (names.toList.map toString))

/- Named results of the bridge modules, checked against the allowlist. -/
-- Bridge.Clan
assert_standard_axioms
  SimplicialHoTT.PR178.sliceEquivalence
  SimplicialHoTT.PR178.nativeHomEquiv_right
  SimplicialHoTT.PR178.nativeIsPushforward
  SimplicialHoTT.PR178.nativePiClan
  SimplicialHoTT.PR178.kanPiClan
  SimplicialHoTT.PR178.kanBeckChevalley
-- Bridge.Frontend
assert_standard_axioms
  SimplicialHoTT.PR178.frontend_wf
  SimplicialHoTT.PR178.frontend_sound
  SimplicialHoTT.PR178.toEquiv_agreement
  SimplicialHoTT.PR178.univalence_value
-- Bridge.GenericFrontend
assert_standard_axioms
  SimplicialHoTT.PR178.Generic.frontend_wf
  SimplicialHoTT.PR178.Generic.frontend_sound
  SimplicialHoTT.PR178.Generic.toEquiv_agreement
  SimplicialHoTT.PR178.Generic.univalence_value
-- Bridge.Identity
assert_standard_axioms
  SimplicialHoTT.PR178.idIntro_roundtrip
  SimplicialHoTT.PR178.idElim_roundtrip
  SimplicialHoTT.PR178.idSeq_roundtrip
-- Bridge.Interpretation
assert_standard_axioms
  SimplicialHoTT.PR178.towerSequence.core_sound
  SimplicialHoTT.PR178.Generic.core_sound
  SimplicialHoTT.PR178.core_sound
-- Bridge.Lift
assert_standard_axioms
  SimplicialHoTT.PR178.lift_wf
  SimplicialHoTT.PR178.lift_ctx
  SimplicialHoTT.PR178.lift_type
  SimplicialHoTT.PR178.lift_term
-- Bridge.PiSigma
assert_standard_axioms
  SimplicialHoTT.PR178.piSeq_roundtrip
  SimplicialHoTT.PR178.sigSeq_roundtrip
-- Bridge.Polynomial
assert_standard_axioms
  SimplicialHoTT.PR178.displayPolynomialIso
  SimplicialHoTT.PR178.displayPolynomialIso_mk
  SimplicialHoTT.PR178.polynomialIso
  SimplicialHoTT.PR178.polynomialIso_mk
-- Bridge.Tower
assert_standard_axioms
  SimplicialHoTT.PR178.naturalModel
  SimplicialHoTT.PR178.classified_iff
  SimplicialHoTT.PR178.forget_embedding
  SimplicialHoTT.PR178.piSeq
  SimplicialHoTT.PR178.sigSeq
  SimplicialHoTT.PR178.coherent
  SimplicialHoTT.PR178.direct_forget
  SimplicialHoTT.PR178.towerSequence.forget
  SimplicialHoTT.PR178.towerSequence.forget_embedding
  SimplicialHoTT.PR178.towerSequence.piSeq
  SimplicialHoTT.PR178.towerSequence.sigSeq
  SimplicialHoTT.PR178.towerSequence.coherent

/- Check that clients can use all the instances through the public import. -/
noncomputable section
open SimplicialHoTT.ClanPresentation SimplicialHoTT SimplicialHoTT.PR178
open scoped SSet.modelCategoryQuillen

universe v
example : CategoryTheory.PiClan KanDisplay.{v} := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).PiSeq := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).SigSeq := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).IdSeq := inferInstance
example {n : ℕ} (T : KanUniverseTower.{v} n) : (towerSequence T).PiSeq := inferInstance
example {n : ℕ} (T : KanUniverseTower.{v} n) : (towerSequence T).SigSeq := inferInstance
example {n : ℕ} (T : KanUniverseTower.{v} n) : (towerSequence T).IdSeq := inferInstance
example (T : KanUniverseTower.{v} SynthLean.univMax) (χ : Type) :
    Sound (Model.StructuredUniverse.Interpretation.empty χ (towerSequence T)) (fun _ => none) :=
  towerSequence.core_sound T χ le_rfl
example (K : Cutoffs.{v}) : Sound (frontend K) Expanded.signature := frontend_sound K
example (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0))) :
    Sound (Generic.frontend K D b) Expanded.signature :=
  Generic.frontend_sound K D b
