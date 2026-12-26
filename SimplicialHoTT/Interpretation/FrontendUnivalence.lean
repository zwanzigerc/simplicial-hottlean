/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.AppliedAgreement
import SimplicialHoTT.Interpretation.InterpretedFrontend
import HoTTLean.Syntax.Axioms

/-!
# Univalence with the actual comparison as a definition

The signature `signature` has only one axiom, the univalence constant `name`. Its type
`univalenceType raw` contains the frontend value `raw` of `Identity.toEquiv₀₀` (extracted in
`RawFrontend`) and all of the code that value uses, in place of a comparison constant. The statement
is a well-formed closed type in every signature (`statement_wf`).

The main theorem, `KanUniverseTower.frontend_sound`, holds for every tower `T` of Kan levels of
length `univMax` with a bridge `b` for the operations of its level 0: interpreting the constant by
the closed univalence term `KanUniverseTower.uaTerm` of the tower is sound for this signature. The
bridge is the univalence criterion for level 0, a witness object for its display
(`WitnessSemantics`). For a sequence of cutoffs `K` with classifiers `D`, `Expanded.frontend_sound`
is this theorem for the tower `(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `Expanded.signature`: the signature with univalence for `Identity.toEquiv₀₀` as its only axiom.
* `Expanded.witness`: the univalence constant as a term.

## Main results

* `Expanded.statement_wf`: the univalence statement is a well-formed closed type in every
  signature.
* `Expanded.signature_wf`, `Expanded.witness_wf`: the signature is well formed, and the constant has
  the univalence type.
* `KanUniverseTower.frontend_sound`, `KanUniverseTower.Expanded.frontend_sound`: soundness of the
  interpretation for this signature, on a tower of Kan levels with a bridge for the operations of
  its level 0.
* `Expanded.frontend_sound`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.Expanded

/-- Derive the entire statement without any prior assumption about the comparison. -/
theorem statement_wf (E : Axioms Lean.Name) : E ∣ [] ⊢[1] univalenceType raw := by
  have u : E ∣ [] ⊢[1] .univ 0 := .univ .nil (by decide)
  have v : E ∣ [(.univ 0, 1)] ⊢[1] .univ 0 := .univ (.snoc .nil u) (by decide)
  let Γ : Ctx Lean.Name := [(.univ 0, 1), (.univ 0, 1)]
  have ctx : WfCtx E Γ := .snoc v.wf_ctx v
  have a : E ∣ Γ ⊢[1] .bvar 1 : .univ 0 := .bvar ctx (.succ _ (.zero ..))
  have b : E ∣ Γ ⊢[1] .bvar 0 : .univ 0 := .bvar ctx (.zero ..)
  have h : E ∣ Γ ⊢[1] paths := .Id' (.univ ctx (by decide)) a b
  have t : E ∣ Γ ⊢[0] target := LowerEquiv.wf (.el a) (.el b)
  have wf : E ∣ Γ ⊢[1] functionType := MixedPredicate.arrow_wf h t
  have f : E ∣ [] ⊢[1] raw : normalType :=
    value_eq.wf_left.of_axioms_le (Axioms.empty_le E)
  have g : E ∣ Γ ⊢[1] applied raw : functionType :=
    Binder.body_wf v wf (Binder.body_wf u (.pi' v wf) f)
  exact .pi' u (.pi' v (MixedPredicate.wf h t g))

/-- The name `SimplicialHoTT.univalence` of the univalence constant. -/
def name : Lean.Name := `SimplicialHoTT.univalence

/-- The signature whose only axiom is the constant `name` of type `univalenceType raw`: univalence
for the elaborated value `raw` of `Identity.toEquiv₀₀`. -/
def signature : Axioms Lean.Name :=
  theory name raw (statement_wf (noAxioms Lean.Name)).isClosed

theorem signature_wf : signature.Wf := by
  intro c d h
  unfold signature theory at h
  split at h
  · cases h
    exact statement_wf signature
  · cases h

/-- The univalence constant `name` as a term, annotated with its type `univalenceType raw`. -/
def witness : Expr Lean.Name := .ax name (univalenceType raw)

theorem witness_wf : signature ∣ [] ⊢[1] witness : univalenceType raw :=
  WfTm.ax (c := name) (Al := ⟨(univalenceType raw, 1),
    (statement_wf signature).isClosed, by decide⟩) .nil rfl (statement_wf signature)

end SimplicialHoTT.Expanded

namespace SimplicialHoTT.KanUniverseTower.Expanded
open SimplicialHoTT.Expanded (name raw signature)
universe v

variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

/-- For every tower `T` of Kan levels of length `univMax` with a bridge `b` for the operations of
its level 0, the interpretation of the univalence constant `name` by the closed univalence term
`KanUniverseTower.uaTerm` is sound for `signature`: the statement of
`KanUniverseTower.frontend_sound`. -/
theorem frontend_sound : Sound (interpretation T b name) signature :=
  sound T b name raw _ (raw_mem T _ b)

end SimplicialHoTT.KanUniverseTower.Expanded

namespace SimplicialHoTT.KanUniverseTower
universe v

/-- Soundness of HoTTLean's syntax with univalence for `Identity.toEquiv₀₀` as its only axiom, on
every tower `T` of Kan levels of length `univMax` whose level 0 satisfies the univalence criterion.

The criterion `b` is the only hypothesis besides the tower. It is a witness object for the display
of level 0 (`Bridge`, `WitnessSemantics`): an object `W` over the pairs of codes that represents
bi-inverse data. For two codes over a simplicial set `B`, the maps from `B` to `W` over this pair
of codes correspond, naturally in `B`, to the maps over `B` between the two families that the codes
classify, together with a left and a right inverse and their homotopies over `B`. The map from `W`
to the pairs of codes is a Kan fibration, and the reflexivity map from the codes to `W`, which
corresponds to the identity maps, is a weak equivalence. The criterion depends only on the display:
it mentions neither J nor the interpreted univalence statement.

The univalence constant `Expanded.name` is interpreted by the closed univalence term `T.uaTerm b`
(`KanUniverseTower.uaTerm`). Every context, type and term derivable over `Expanded.signature` is
interpreted on the levels 0 through 3 of `T`, each term with its interpreted type, and
judgmentally equal types and terms are interpreted equally (`Sound`). -/
theorem frontend_sound (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0)) :
    Sound (T.interpretation b Expanded.name) Expanded.signature :=
  Expanded.frontend_sound T b

end SimplicialHoTT.KanUniverseTower

namespace SimplicialHoTT.Expanded
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- Soundness of the simplicial interpretation of HoTTLean's syntax with univalence for
`Identity.toEquiv₀₀` as its only axiom, for any strictly increasing sequence `K` of inaccessible
cardinals, any classifiers `D` of small Kan fibrations at them and any bridge `b` for the lowest
classifier `D 0`. With the constant `name` interpreted by the closed univalence term
`Cutoffs.uaTerm`, every context, type and term derivable over `signature` is interpreted in the
simplicial tower `K.seq D`, each term with its interpreted type, and judgmentally equal types and
terms are interpreted equally (`Sound`). -/
theorem frontend_sound : Sound (interpretation K D b name) signature :=
  KanUniverseTower.Expanded.frontend_sound ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.Expanded
