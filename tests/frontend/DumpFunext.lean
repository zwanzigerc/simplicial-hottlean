/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import test.hott0
import FromUnivalence

/-!
Extract the constructor expressions from the pinned frontend without
unfolding the same subterm repeatedly. Rows in the output are topologically
ordered. Natural arguments are decimal strings, names carry a backtick and
nonnegative integers refer to earlier rows. Only the single univalence
axiom of this development can occur in the derived term.
-/
open Lean Meta

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace HoTT0
hott0 def expectedUnivalence : Type 1 :=
  ∀ (A B : Type), isEquiv₁₀ (@Identity.toEquiv₀₀ A B)
end HoTT0

example : HoTT0.expectedUnivalence.val = .code Derived.univalence.tp := rfl
example : Derived.funext₀₀.tp = HoTT0.funext₀₀.tp := rfl
example : Derived.funext₀₀.l = 1 := rfl
example : Derived.univalence.l = 1 := rfl
example : Derived.univalence.name = `Derived.univalence := rfl
example : Derived.Identity.toEquiv₀₀.val = HoTT0.Identity.toEquiv₀₀.val := rfl
example : Derived.isEquiv₁₀.val = HoTT0.isEquiv₁₀.val := rfl
example : Derived.happly.val = HoTT0.happly.val := rfl

namespace DumpFunext

private structure Table where
  rows : Array Json := #[]
  intern : Std.HashMap String Nat := {}
  cache : Std.HashMap Expr Nat := {}

private def shapes : Name → Option (String × Nat)
  | ``SynthLean.Expr.ax => some (".ax", 1)
  | ``SynthLean.Expr.bvar => some (".bvar", 1)
  | ``SynthLean.Expr.pi => some (".pi", 2)
  | ``SynthLean.Expr.lam => some (".lam", 2)
  | ``SynthLean.Expr.app => some (".app", 2)
  | ``SynthLean.Expr.sigma => some (".sigma", 2)
  | ``SynthLean.Expr.pair => some (".pair", 2)
  | ``SynthLean.Expr.fst => some (".fst", 2)
  | ``SynthLean.Expr.snd => some (".snd", 2)
  | ``SynthLean.Expr.Id => some (".Id", 1)
  | ``SynthLean.Expr.refl => some (".refl", 1)
  | ``SynthLean.Expr.idRec => some (".idRec", 2)
  | ``SynthLean.Expr.univ => some (".univ", 1)
  | ``SynthLean.Expr.el => some (".el", 0)
  | ``SynthLean.Expr.code => some (".code", 0)
  | _ => none

private partial def collect (e : Expr) : StateT Table MetaM Nat := do
  if let some i := (← get).cache[e]? then return i
  let t ← whnf e
  let some ctor := t.getAppFn.constName? | throwError "expected expression constructor"
  let some (tag, count) := shapes ctor | throwError "unexpected constructor {ctor}"
  let mut row := #[toJson tag]
  let args := t.getAppArgs
  for i in [1:args.size] do
    let x := args[i]!
    if i ≤ count then
      if tag == ".ax" then
        unless ← isDefEq x (toExpr `Derived.univalence) do
          throwError "unexpected axiom {x}"
        row := row.push (toJson "`Derived.univalence")
      else
        let some n ← getNatValue? (← whnf x) | throwError "expected natural number {x}"
        row := row.push (toJson (toString n))
    else
      row := row.push (toJson (← collect x))
  let j := Json.arr row
  let key := j.compress
  let i := (← get).intern[key]?.getD (← get).rows.size
  modify fun s =>
    if i == s.rows.size then
      { rows := s.rows.push j, intern := s.intern.insert key i, cache := s.cache.insert e i }
    else { s with cache := s.cache.insert e i }
  return i

private def fields : StateT Table MetaM (List (String × Json)) := do
  let u ← collect (← mkAppM ``SynthLean.CheckedAx.tp #[mkConst ``Derived.univalence])
  let t ← collect (← mkAppM ``SynthLean.CheckedDef.tp #[mkConst ``Derived.funext₀₀])
  let v ← collect (← mkAppM ``SynthLean.CheckedDef.val #[mkConst ``Derived.funext₀₀])
  let mut result := [("univalenceType", toJson u), ("funextType", toJson t),
    ("funextValue", toJson v)]
  for decl in [``Derived.isSection₀₀,
    ``Derived.isEquiv₀₀,
    ``Derived.happly,
    ``Derived.isSection₁₀,
    ``Derived.isSection₀₁,
    ``Derived.isEquiv₁₀,
    ``Derived.transport₀,
    ``Derived.isEquiv₀₀_transport₀,
    ``Derived.Identity.toEquiv₀₀,
    ``Derived.Contr,
    ``Derived.singleton,
    ``Derived.ap,
    ``Derived.retract,
    ``Derived.Post,
    ``Derived.postPath,
    ``Derived.applyPost,
    ``Derived.post,
    ``Derived.projEquiv,
    ``Derived.fromGraph,
    ``Derived.weakFunext,
    ``Derived.Total,
    ``Derived.totalContr,
    ``Derived.cancel,
    ``Derived.paths,
    ``Derived.base,
    ``Derived.ext,
    ``Derived.left,
    ``Derived.right,
    ``Derived.strong,
    ``Derived.funext₀₀] do
    let label := decl.replacePrefix `Derived Name.anonymous |>.toString
    let A ← collect (← mkAppM ``SynthLean.CheckedDef.tp #[mkConst decl])
    let a ← collect (← mkAppM ``SynthLean.CheckedDef.val #[mkConst decl])
    result := (label ++ "Type", toJson A) :: (label ++ "Value", toJson a) :: result
  return result

run_meta do
  let (result, s) ← fields.run {}
  IO.println (Json.mkObj (("nodes", Json.arr s.rows) :: result)).compress

end DumpFunext
