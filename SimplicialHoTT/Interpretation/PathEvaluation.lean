/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.PathInputs
import SimplicialHoTT.Interpretation.JApplications
import SimplicialHoTT.Interpretation.ReflSubst

/-!
# Evaluation at a path of codes

Let `M` be the operations `Levels.operations` of the two lowest levels of the simplicial tower,
and `z : Γ ⟶ M.pathCtx` a path of codes of level 0 that satisfies `Expanded.Inputs` for
expressions `x`, `y` and `p` (`PathInputs`). HoTTLean's interpreter evaluates the components of
the normal form of `Identity.toEquiv₀₀` (`NormalForm`) at `x`, `y` and `p` to the corresponding
semantic terms reindexed along `z`: transport `Expanded.transport x y p` to
`Operations.transportTerm` (`Inputs.transport_mem`), its equivalence predicate to the motive
`Operations.transportMotive` of the second path induction (`Inputs.isEquiv_mem`), the proof
`Expanded.transportProof x y p` that transport is an equivalence to `Operations.transportProof`
(`Inputs.proof_mem`), and the equivalence `Expanded.pair x y p` to `Operations.toEquivTerm`
(`Inputs.pair_mem`).

The first elimination takes place under the argument binder of transport: it is evaluated by
`FrontJ.mem` and `FrontJ.transport_eq` in the context extended by the source type, where the
inputs hold after weakening (`Inputs.wk`). Its value also occurs in the motive of the second
elimination; that motive is evaluated in the motive context of J, the extension by a code and a
path (`Inputs.underJ`). The reflexivity branch of the second elimination, including both section
laws at reflexivity, is evaluated by `ReflBranch.proof_mem`.

## Main results

* `Expanded.Inputs.transport_mem`: transport along the path.
* `Expanded.Inputs.isEquiv_mem`: the predicate `isEquiv` of transport.
* `Expanded.Inputs.proof_mem`: the proof that transport is an equivalence.
* `Expanded.Inputs.pair_mem`: the equivalence induced by the path.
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

namespace Inputs

variable {z : Γ.1 ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx}
    (h : Inputs I Γ z x y p)

include h

/-- At a path `z` that satisfies `Inputs` for `x`, `y` and `p`, transport along `z`
(`Operations.transportTerm`) interprets `transport x y p`. -/
theorem transport_mem :
    z ≫ (M).transportTerm.val ∈ I.ofTerm Γ 0 (transport x y p) ok₀ := by
  let a := z ≫ (M).src
  have w := h.wk a
  refine I.mem_ofTerm_lam.mpr ⟨rfl, a, h.src, _,
    FrontJ.mem K D I (Γ := Γ.snoc ok₀ a) ((M).U.disp a ≫ z) (M).tgt
      ((M).U.var a) (FrontJ.transport_branch K D z)
      w.left w.right w.path w.underJ.tgt (var_mem K D I (Γ := Γ) ok₀ a), ?_⟩
  rw [FrontJ.transport_eq]
  congr 1
  exact (FrontJ.transport_tp K D z).symm

/-- At such a path, the predicate `isEquiv` of transport along `z`
(`Operations.transportMotive`) interprets `isEquiv 0 0 (.el x) (.el y) (transport x y p)`. -/
theorem isEquiv_mem :
    z ≫ (M).transportMotive ∈
      I.ofType Γ 0 (isEquiv 0 0 (.el x) (.el y) (transport x y p)) ok₀ := by
  rw [show z ≫ (M).transportMotive =
      (M).isEquivCode (z ≫ (M).src) (z ≫ (M).tgt)
        ((M).along _ _ (M).transportTerm z) from
      ((M).isEquiv.naturality z ⟨((M).src, (M).tgt), (M).transportTerm⟩).symm]
  exact LowerEquiv.isEquiv_mem K D I _ h.src h.tgt h.transport_mem

/-- At such a path, the proof that transport along `z` is an equivalence
(`Operations.transportProof`) interprets `transportProof x y p`. -/
theorem proof_mem :
    z ≫ (M).transportProof.val ∈ I.ofTerm Γ 0 (transportProof x y p) ok₀ := by
  rw [FrontJ.transportProof_eq]
  refine FrontJ.mem K D I z _ _ (FrontJ.proof_branch K D z)
    h.left h.right h.path h.underJ.isEquiv_mem ?_
  rw [Operations.identityProof_generic]
  exact ReflBranch.proof_mem K D I h.src (ReflBranch.ident_mem K D I h.src)

/-- At such a path, the interpreted pair `Operations.toEquivTerm` of transport along `z` and the
proof that it is an equivalence interprets `pair x y p`. -/
theorem pair_mem :
    z ≫ (M).toEquivTerm.val ∈ I.ofTerm Γ 0 (pair x y p) ok₀ := by
  let f := (M).along _ _ (M).transportTerm z
  let w := (M).isEquiv.reindex z (p := ⟨((M).src, (M).tgt), (M).transportTerm⟩)
    (M).transportProof
  have eq := (M).forward.pair_subst (M).isEquiv (M).sigma z
    (p := ((M).src, (M).tgt)) (q := (z ≫ (M).src, z ≫ (M).tgt)) rfl
    (M).transportTerm f (M).transportProof w rfl rfl
  change z ≫ (M).toEquivTerm.val = _ at eq
  rw [eq]
  exact ReflBranch.equiv_mem K D I f w h.src h.tgt h.transport_mem h.proof_mem

end Inputs
end SimplicialHoTT.Expanded
