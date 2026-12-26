/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Lean.Elab.Command

/-!
# Commands for definitional checks

Commands that compare terms, and the statements of constants, as tests. A check that fails is an
error, so it stops the build of the test library.

* `check_defeq name : a ≟ b` fails unless the types of `a` and `b`, and then `a` and `b`
  themselves, are definitionally equal at default transparency (`Lean.Meta.isDefEq`). It then
  states `theorem name : a = b := rfl`, which the kernel checks as well.
* `check_corollary name : thm := prf` fails unless the term `prf` proves the statement of the
  theorem `thm`, read off as `type_of% thm`. It then states `theorem name : type_of% thm := prf`,
  the statement of `thm` with the proof `prf`.
* `#not_defeq a, b` reports `not definitionally equal, as expected` when `a` and `b` are not
  definitionally equal at default transparency, and fails when they are. Under `#guard_msgs` it is
  a negative control, which fails once the terms become definitionally equal.
* `#same_type a b` reports whether the constants `a` and `b` have syntactically equal types, after
  renaming the universe parameters of `b` to those of `a`. Under `#guard_msgs` it checks whether a
  statement is written with the same constants as another.
* `assert_no_hypotheses c₁ … cₙ` fails if one of the constants `cᵢ` has a universe parameter or an
  argument.

The module imports only Lean.
-/

namespace SimplicialHoTTTest

open Lean Elab Command Term Meta

/-- `check_defeq name : a ≟ b` fails unless the types of `a` and `b`, and then `a` and `b`, are
definitionally equal at default transparency; it then states `theorem name : a = b := rfl`, which
the kernel checks. The section variables are in scope. -/
elab "check_defeq " name:ident " : " lhs:term " ≟ " rhs:term : command => do
  runTermElabM fun _ => do
    let a ← elabTerm lhs none
    let b ← elabTerm rhs none
    synthesizeSyntheticMVarsNoPostponing
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    if a.hasSyntheticSorry || b.hasSyntheticSorry then throwAbortCommand
    unless ← isDefEq (← inferType a) (← inferType b) do
      throwErrorAt name "{name.getId}: the types are not definitionally equal"
    unless ← isDefEq a b do
      throwErrorAt name "{name.getId}: the terms are not definitionally equal"
  elabCommand (← `(theorem $name : $lhs = $rhs := rfl))

/-- `check_corollary name : thm := prf` fails unless the term `prf` proves the statement
`type_of% thm` of the theorem `thm`; it then states `theorem name : type_of% thm := prf`. The
section variables are in scope. -/
elab "check_corollary " name:ident " : " thm:term " := " prf:term : command => do
  runTermElabM fun _ => do
    let c ← elabTerm thm none
    synthesizeSyntheticMVarsNoPostponing
    let stmt ← instantiateMVars (← inferType (← instantiateMVars c))
    let p ← elabTermEnsuringType prf stmt
    synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    if c.hasSyntheticSorry || p.hasSyntheticSorry then throwAbortCommand
    unless ← isDefEq (← inferType p) stmt do
      throwErrorAt name "{name.getId}: the term does not prove the statement of the theorem"
  elabCommand (← `(theorem $name : type_of% $thm := $prf))

/-- `#not_defeq a, b` reports `not definitionally equal, as expected` when `a` and `b` are not
definitionally equal at default transparency, and fails when they are. -/
elab "#not_defeq " lhs:term ", " rhs:term : command => liftTermElabM do
  let a ← elabTerm lhs none
  let b ← elabTerm rhs none
  synthesizeSyntheticMVarsNoPostponing
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a.hasSyntheticSorry || b.hasSyntheticSorry then throwAbortCommand
  if ← isDefEq a b then
    throwError "the terms are definitionally equal"
  logInfo "not definitionally equal, as expected"

/-- `#same_type a b` reports `same type` when the constants `a` and `b` have syntactically equal
types, after renaming the universe parameters of `b` to those of `a`, and `different types`
otherwise. -/
elab "#same_type " a:ident b:ident : command => do
  let ca ← getConstInfo (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a))
  let cb ← getConstInfo (← liftCoreM (realizeGlobalConstNoOverloadWithInfo b))
  let tb := cb.type.instantiateLevelParams cb.levelParams (ca.levelParams.map Level.param)
  logInfo m!"{if ca.type == tb then "same type" else "different types"}"

/-- `assert_no_hypotheses c₁ … cₙ` fails if one of the named constants has a universe parameter, or
a type that begins with an argument, be it explicit, implicit or instance-implicit. -/
elab "assert_no_hypotheses " ids:(ppSpace ident)+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo name
    unless info.levelParams.isEmpty do
      throwErrorAt id "{name} has the universe parameters {info.levelParams}"
    if info.type.consumeMData.isForall then
      throwErrorAt id "{name} has an argument: its type is {info.type}"

end SimplicialHoTTTest
