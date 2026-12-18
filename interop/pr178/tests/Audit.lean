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

/- Check that clients can use all the instances through the public import. -/
noncomputable section
open SimplicialHoTT.ClanPresentation SimplicialHoTT SimplicialHoTT.PR178
open scoped SSet.modelCategoryQuillen

universe v
example : CategoryTheory.PiClan KanDisplay.{v} := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).PiSeq := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).SigSeq := inferInstance
example (K : Cutoffs.{v}) (n : ℕ) : (direct K n).IdSeq := inferInstance
example (K : Cutoffs.{v}) : Sound (frontend K) Expanded.signature := frontend_sound K
example (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0))) :
    Sound (Generic.frontend K D b) Expanded.signature :=
  Generic.frontend_sound K D b
