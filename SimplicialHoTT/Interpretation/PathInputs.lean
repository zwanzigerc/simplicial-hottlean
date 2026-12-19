/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.NormalForm
import SimplicialHoTT.Interpretation.JBridge
import SimplicialHoTT.Interpretation.PathArgument

/-!
# The two endpoints and the bound path under weakening and path induction

Let `M` be the operations `Levels.operations` of the two lowest levels of the simplicial tower, so
that the Kan complex `M.pathCtx` consists of the simplicial paths between codes of level 0. A map
`z : Γ ⟶ M.pathCtx` gives the codes of the two endpoints of a path as upper terms
`FrontJ.left z` and `FrontJ.right z` of type `U₀`, the universe of level-0 types, and the path
itself as an upper term `z ≫ FrontJ.pathTerm` of their identity type (`JBridge`). The predicate
`Expanded.Inputs I Γ z x y p` states that HoTTLean's interpreter evaluates the expressions `x`,
`y` and `p` to these three terms. It is the hypothesis under which `PathEvaluation` evaluates the
normal form of `Identity.toEquiv₀₀` at `z`.

The two endpoints, as types of level 0, then interpret `El x` and `El y` (`Inputs.src`,
`Inputs.tgt`). The predicate survives the two context extensions in the normal form: weakening by
a type of level 0, under the binder of the argument of transport (`Inputs.wk`), and the motive
context of J, the extension by a code and a path, where the path read from the motive context
satisfies it for `x` weakened twice and the variables `.bvar 1` and `.bvar 0` (`Inputs.underJ`).
Finally, in the context `(A B : U₀) (p : Id(A, B))` of the three binders of the frontend
definition, the bound identity proof read as a simplicial path (`Levels.pathArgument`) satisfies
the predicate for the three variables (`bound_inputs`).

## Main definitions

* `Expanded.Inputs`: three expressions interpreted by the endpoints and the path term of a path of
  codes.

## Main results

* `Expanded.Inputs.src`, `Expanded.Inputs.tgt`: the endpoint types interpret `El x` and `El y`.
* `Expanded.Inputs.wk`: stability under weakening by a type of level 0.
* `Expanded.Inputs.underJ`: the predicate in the motive context of J.
* `Expanded.bound_inputs`: the predicate for the bound path of the frontend definition.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Expanded
open MixedPredicate
universe v

variable {K : Cutoffs.{v}} {D : ∀ i, Classifier (K.κ i)}
    {χ : Type*} {I : Model.UnstructuredUniverse.Interpretation χ (K.seq D)}
    {Γ : (K.seq D).CObj} {x y p : Expr χ}

local notation "S" => K.seq D
local notation "L" => K.lowerPair D
local notation "E" => K.embedding D
local notation "M" => Levels.operations (K.lowerPair D) (K.embedding D)
local notation "V" => Classifier.model (D 1)
local notation "ok₀" => Nat.zero_lt_succ (UHomSeq.length (Cutoffs.seq K D))
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

/-- The path of lower codes `z` over `Γ` interprets the expressions `x`, `y` and `p`: HoTTLean's
interpreter evaluates `x` and `y` to the codes of the two endpoints of `z`, as upper terms of type
`U₀`, and `p` to the upper identity term coded from `z`. -/
structure Inputs (I : Model.UnstructuredUniverse.Interpretation χ (S))
    (Γ : (S).CObj) (z : Γ.1 ⟶ (M).pathCtx) (x y p : Expr χ) : Prop where
  /-- The code of the source of `z` interprets `x`. -/
  left : FrontJ.left K D z ∈ I.ofTerm Γ 1 x ok₁
  /-- The code of the target of `z` interprets `y`. -/
  right : FrontJ.right K D z ∈ I.ofTerm Γ 1 y ok₁
  /-- The upper identity term coded from `z` interprets `p`. -/
  path : z ≫ FrontJ.pathTerm K D ∈ I.ofTerm Γ 1 p ok₁

namespace Inputs
variable {z : Γ.1 ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx} (h : Inputs I Γ z x y p)

include h

theorem src : z ≫ (M).src ∈ I.ofType Γ 0 (.el x) ok₀ :=
  I.mem_ofType_el.mpr ⟨Nat.zero_lt_succ 2, _, h.left,
    FrontJ.left_tp K D z, ((S).el_code (i := 0) (Nat.zero_lt_succ 2) (z ≫ (M).src)).symm⟩

theorem tgt : z ≫ (M).tgt ∈ I.ofType Γ 0 (.el y) ok₀ :=
  I.mem_ofType_el.mpr ⟨Nat.zero_lt_succ 2, _, h.right,
    FrontJ.right_tp K D z, ((S).el_code (i := 0) (Nat.zero_lt_succ 2) (z ≫ (M).tgt)).symm⟩

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
/-- The predicate `Inputs` is stable under weakening by a type `a` of level 0. -/
theorem wk (a : (D 0).Ty Γ.1) :
    Inputs I (Γ.snoc ok₀ a) ((M).U.disp a ≫ z) (shift x) (shift y) (shift p) := by
  constructor
  · rw [FrontJ.left, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.left
  · rw [FrontJ.right, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.right
  · rw [Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.path

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- In the motive context of J at `z`, which extends `Γ` by a code `c : U₀` and an identity proof
`q : Id(left z, c)`, the path read from the motive context (`FrontJ.decode`) satisfies `Inputs`
for `x` weakened twice and the variables `c` and `q`, that is, `.bvar 1` and `.bvar 0`. -/
theorem underJ : Inputs I (FrontJ.motiveCtx K D (Γ := Γ) z) (FrontJ.decode K D z)
    (shift (shift x)) (.bvar 1) (.bvar 0) := by
  constructor
  · rw [FrontJ.left, FrontJ.decode_src, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := FrontJ.paths K D z) ok₁
      (I.mem_ofTerm_wk (X := FrontJ.lower K D Γ.1) ok₁ h.left)
  · rw [FrontJ.right, Category.assoc, FrontJ.decode_tgt]
    exact I.mem_ofTerm_wk (X := FrontJ.paths K D z) ok₁
      (var_mem K D I (Γ := Γ) ok₁ (FrontJ.lower K D Γ.1))
  · rw [FrontJ.decode_pathTerm]
    exact var_mem K D I (Γ := FamilySyntax.extend (S) (K.length_ok D) Γ) ok₁ _

end Inputs

variable (K D I)

-- Elaborating this proof takes more than Lean's default heartbeat limit.
set_option maxHeartbeats 1000000 in
-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The third binder in the frontend definition names the path between the first two: in the
context `(A B : U₀) (p : Id(A, B))`, the bound identity proof read as a simplicial path of codes
(`Levels.pathArgument` at `Levels.readPair`) satisfies `Inputs` for the variables `A`, `B` and `p`,
that is, `.bvar 2`, `.bvar 1` and `.bvar 0`. -/
theorem bound_inputs :
    let ρ := (L).readPair (E)
    let Δ := FamilySyntax.pairCtx (S) (K.length_ok D)
    Inputs I (Δ.snoc ok₁ (ρ ≫ (L).sourceCode (E))) ((L).pathArgument (E) ρ)
      (.bvar 2) (.bvar 1) (.bvar 0) := by
  intro ρ Δ
  let c := ρ ≫ (L).sourceCode (E)
  constructor
  · rw [FrontJ.left, Levels.pathArgument_src, Category.assoc]
    have eq : (ρ ≫ (D 0).first) ≫ (E).asTm = (S).firstCode (K.length_ok D) :=
      Univalence.first_code K D
    erw [eq]
    exact I.mem_ofTerm_wk (X := c) ok₁ (FamilySyntax.first_mem (S) (K.length_ok D) I)
  · rw [FrontJ.right, Levels.pathArgument_tgt, Category.assoc]
    have eq : (ρ ≫ (D 0).second) ≫ (E).asTm = (S).secondCode (K.length_ok D) :=
      Univalence.second_code K D
    erw [eq]
    exact I.mem_ofTerm_wk (X := c) ok₁ (FamilySyntax.second_mem (S) (K.length_ok D) I)
  · rw [show (L).pathArgument (E) ρ ≫ FrontJ.pathTerm K D = (V).var c from
      ObjectProperty.hom_ext _ ((L).pathArgument_var (E) ρ)]
    exact var_mem K D I (Γ := Δ) ok₁ c

end SimplicialHoTT.Expanded
