/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# Soundness, agreement and function extensionality

Tests for the interpretation of HoTTLean's syntax in the simplicial model: soundness of
HoTTLean's judgments for the signature whose only axiom is univalence, agreement of the
interpreted frontend comparison `Identity.toEquiv₀₀` with the semantic J comparison, the
interpreted univalence witness, and function extensionality derived from univalence.

Every test is at universe level `0`. The family of classifiers `D` is discharged by
`Direct.classifiers K`, the labelled universes of `κ`-small Kan fibrations at the cutoffs `κ`,
and the bridge `b` by `Direct.bridgeAt (K.inaccessible 0)`, the space of bi-inverse
equivalences between the fibres of the universal labelled family at the first cutoff. The
library constructs no other classifier, and no other bridge of the type of `b`, that is, for the
operations of the first classifier. `Direct.frontend K` abbreviates
`Expanded.interpretation K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))
Expanded.name`. Conjunctions and data are used through their components and fields, equations
by rewriting or chaining them, and memberships through the uniqueness of the values of
HoTTLean's partial interpreter.

## Hypotheses left as variables

`K : Cutoffs.{0}` is a variable of every test that mentions it. A `Cutoffs` is a strictly
increasing sequence `κ : ℕ → Cardinal.{0}` of inaccessible cardinals, so infinitely many
inaccessible cardinals in one universe. Mathlib proves that each `Cardinal.univ.{u, v}` is
inaccessible (`Cardinal.IsInaccessible.univ`), which gives finitely many inaccessible cardinals
in each universe and none in `Cardinal.{0}`. Lean does not prove that one universe contains
infinitely many (it has a set-theoretic model in which each universe contains finitely many),
so `K` cannot be discharged at any level. Per theorem:

* `Expanded.frontend_sound`: `K`. Discharged: `D`, `b`.
* `Expanded.agreement`: `K`. Discharged: `D`, `b`, and the interpretation `I` of the constants
  (the empty interpretation, and the one with the univalence axiom).
* `Expanded.agreement_at`: `K`. Discharged: `D`, `b`, the context `Γ` and the pair `σ` (the
  generic pair, the identity of the space of pairs of codes; and the diagonal pair `(A, A)`
  over the space of codes).
* `Direct.frontend_sound`, `Direct.toEquiv_agreement`, `Direct.univalence_value`: `K`, their
  only hypothesis.
* `Funext.derived_wf`: none; the judgment has no hypotheses.
* `Funext.derived`, `Funext.derived_tp`: `K`. Discharged: `D`, `b`.
* `Direct.funext₀₀`, `Direct.funext₀₀_mem`: `K`, their only hypothesis.

The interpreter uses only the first four cutoffs. `SimplicialHoTTTest.Closed` has the results with
no hypotheses, at four inaccessible cardinals of `Cardinal.{4}`.
-/

open CategoryTheory SynthLean SimplicialHoTT

variable (K : Cutoffs.{0})

/-! ## `Expanded.frontend_sound`

At `D := Direct.classifiers K` and `b := Direct.bridgeAt (K.inaccessible 0)`. The term part of
soundness is applied to the univalence axiom of the signature. -/

example :
    Sound (Expanded.interpretation K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))
      Expanded.name) Expanded.signature :=
  Expanded.frontend_sound K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))

example :
    (Expanded.interpretation K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))
      Expanded.name).WfTmIH [] 1 (Expanded.univalenceType Expanded.raw) Expanded.witness :=
  (Expanded.frontend_sound K (Direct.classifiers K)
    (Direct.bridgeAt (K.inaccessible 0))).2.2.2.1 Expanded.witness_wf

/-! ## `Expanded.agreement`

At `D := Direct.classifiers K` and `b := Direct.bridgeAt (K.inaccessible 0)`, first with `I` the
empty interpretation. Applied also at `I := Direct.frontend K`, the interpretation with the
univalence axiom, it shows that the interpreted comparison does not depend on `I`. -/

example :
    Expanded.interpret
        (Model.UnstructuredUniverse.Interpretation.empty Lean.Name (K.seq (Direct.classifiers K)))
        (K.length_ok (Direct.classifiers K)) =
      Univalence.closedComparison K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  Expanded.agreement K (Direct.classifiers K)
    (Model.UnstructuredUniverse.Interpretation.empty Lean.Name (K.seq (Direct.classifiers K)))
    (Direct.bridgeAt (K.inaccessible 0))

example :
    Expanded.interpret
        (Model.UnstructuredUniverse.Interpretation.empty Lean.Name (K.seq (Direct.classifiers K)))
        (K.length_ok (Direct.classifiers K)) =
      Expanded.interpret (Direct.frontend K) (K.length_ok (Direct.classifiers K)) :=
  (Expanded.agreement K (Direct.classifiers K)
    (Model.UnstructuredUniverse.Interpretation.empty Lean.Name (K.seq (Direct.classifiers K)))
    (Direct.bridgeAt (K.inaccessible 0))).trans
    (Expanded.agreement K (Direct.classifiers K) (Direct.frontend K)
      (Direct.bridgeAt (K.inaccessible 0))).symm

/-! ## `Expanded.agreement_at`

At `D := Direct.classifiers K` and `b := Direct.bridgeAt (K.inaccessible 0)`, first at the
generic pair of codes (`Γ` the space of pairs, `σ` its identity), where the opened interpreted
term is the J comparison itself, then at the diagonal pair `(A, A)` over the space of codes
(`Γ` the space of codes, `σ` the diagonal). -/

example :
    (K.lowerPair (Direct.classifiers K)).instantiatePair (K.embedding (Direct.classifiers K))
        (𝟙 _) ≫
      ((K.lowerPair (Direct.classifiers K)).openTerm (K.embedding (Direct.classifiers K))
        (Univalence.arrowCode K (Direct.classifiers K))
        ⟨Expanded.interpret (Direct.frontend K) (K.length_ok (Direct.classifiers K)),
          Expanded.interpret_tp K (Direct.classifiers K)
            (Direct.bridgeAt (K.inaccessible 0))⟩).val =
      ((K.lowerPair (Direct.classifiers K)).comparisonTerm (K.embedding (Direct.classifiers K))
        (Direct.bridgeAt (K.inaccessible 0))).val :=
  (Expanded.agreement_at K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))
    (𝟙 _)).trans (Category.id_comp _)

example :
    (K.lowerPair (Direct.classifiers K)).instantiatePair (K.embedding (Direct.classifiers K))
        (ObjectProperty.homMk (Limits.diag _) :
          (Direct.classifiers K 0).model.Ty ⟶ (Direct.classifiers K 0).pairs) ≫
      ((K.lowerPair (Direct.classifiers K)).openTerm (K.embedding (Direct.classifiers K))
        (Univalence.arrowCode K (Direct.classifiers K))
        ⟨Expanded.interpret (Direct.frontend K) (K.length_ok (Direct.classifiers K)),
          Expanded.interpret_tp K (Direct.classifiers K)
            (Direct.bridgeAt (K.inaccessible 0))⟩).val =
      (ObjectProperty.homMk (Limits.diag _) :
          (Direct.classifiers K 0).model.Ty ⟶ (Direct.classifiers K 0).pairs) ≫
        ((K.lowerPair (Direct.classifiers K)).comparisonTerm
          (K.embedding (Direct.classifiers K)) (Direct.bridgeAt (K.inaccessible 0))).val :=
  Expanded.agreement_at K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))
    (Γ := (Direct.classifiers K 0).model.Ty) (ObjectProperty.homMk (Limits.diag _))

/-! ## `Direct.frontend_sound`

The only hypothesis is `K`. The term part of soundness is applied to the derivation of
function extensionality from univalence. -/

example : Sound (Direct.frontend K) Expanded.signature :=
  Direct.frontend_sound K

example : (Direct.frontend K).WfTmIH [] 1 Funext.funextType Funext.Derivation.value :=
  (Direct.frontend_sound K).2.2.2.1 Funext.derived_wf

/-! ## `Direct.toEquiv_agreement`

The only hypothesis is `K`. Rewriting with it gives the type of the interpreted comparison. -/

example :
    Expanded.interpret (Direct.frontend K) (K.length_ok (Direct.classifiers K)) =
      Univalence.closedComparison K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  Direct.toEquiv_agreement K

example :
    Expanded.interpret (Direct.frontend K) (K.length_ok (Direct.classifiers K)) ≫
        (Direct.classifiers K 1).model.tp =
      (K.lowerPair (Direct.classifiers K)).closeType (K.embedding (Direct.classifiers K))
        (Univalence.arrowCode K (Direct.classifiers K)) := by
  rw [Direct.toEquiv_agreement K]
  exact Univalence.closedComparison_tp K _ _

/-! ## `Direct.univalence_value`

The only hypothesis is `K`. Rewriting with it shows that the interpreted univalence witness has
the closed univalence type `Π (A B : U), isEquiv (Identity.toEquiv A B)`. -/

example :
    Expanded.witnessValue K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) =
      K.uaTerm (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  Direct.univalence_value K

example :
    Expanded.witnessValue K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) ≫
        (K.lowerPair (Direct.classifiers K)).high.model.tp =
      (K.lowerPair (Direct.classifiers K)).closedUnivalenceType
        (K.embedding (Direct.classifiers K)) (Direct.bridgeAt (K.inaccessible 0)) := by
  rw [Direct.univalence_value K]
  exact (K.lowerPair _).closedUnivalence_tp _ _

/-! ## `Funext.derived_wf`

The judgment has no hypotheses. Its type part is used. -/

example : Expanded.signature ∣ [] ⊢[1] Funext.Derivation.value : Funext.funextType :=
  Funext.derived_wf

example : Expanded.signature ∣ [] ⊢[1] Funext.funextType :=
  Funext.derived_wf.wf_tp

/-! ## `Funext.derived`

At `D := Direct.classifiers K` and `b := Direct.bridgeAt (K.inaccessible 0)`. The term and its
typing field are used. -/

noncomputable example :
    (K.lowerPair (Direct.classifiers K)).high.Tm
      (Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))) :=
  Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))

example :
    (Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))).val ≫
        (K.lowerPair (Direct.classifiers K)).high.model.tp =
      Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  (Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))).property

/-! ## `Funext.derived_tp`

At `D := Direct.classifiers K` and `b := Direct.bridgeAt (K.inaccessible 0)`. Rewriting with it
shows that the type of the interpreted term is HoTTLean's interpretation of the function
extensionality type. -/

example :
    (Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))).val ≫
        (Direct.classifiers K 1).model.tp =
      Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  Funext.derived_tp K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))

example :
    (Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))).val ≫
        (Direct.classifiers K 1).model.tp ∈
      (Direct.frontend K).ofType (K.seq (Direct.classifiers K)).nilCObj 1 Funext.funextType
        (Funext.derived_wf.wf_tp.lt_slen (K.length_ok (Direct.classifiers K))) := by
  rw [Funext.derived_tp K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))]
  exact Funext.interpretedType_mem K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))

/-! ## `Direct.funext₀₀`

The only hypothesis is `K`. The term and its typing field are used, and the term is
`Funext.derived` at the direct presentation. -/

noncomputable example :
    (K.lowerPair (Direct.classifiers K)).high.Tm
      (Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0))) :=
  Direct.funext₀₀ K

example :
    (Direct.funext₀₀ K).val ≫ (K.lowerPair (Direct.classifiers K)).high.model.tp =
      Funext.interpretedType K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  (Direct.funext₀₀ K).property

example :
    Direct.funext₀₀ K =
      Funext.derived K (Direct.classifiers K) (Direct.bridgeAt (K.inaccessible 0)) :=
  rfl

/-! ## `Direct.funext₀₀_mem`

The only hypothesis is `K`. Since HoTTLean's interpreter is a partial function, the membership
determines the interpretation of the derived term. -/

example :
    (Direct.funext₀₀ K).val ∈ (Direct.frontend K).ofTerm (K.seq (Direct.classifiers K)).nilCObj 1
      Funext.Derivation.value (Funext.derived_wf.lt_slen (K.length_ok (Direct.classifiers K))) :=
  Direct.funext₀₀_mem K

example :
    ∀ t ∈ (Direct.frontend K).ofTerm (K.seq (Direct.classifiers K)).nilCObj 1
        Funext.Derivation.value (Funext.derived_wf.lt_slen (K.length_ok (Direct.classifiers K))),
      t = (Direct.funext₀₀ K).val :=
  fun _ h ↦ Part.mem_unique h (Direct.funext₀₀_mem K)
