/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.AbstractPath
import SimplicialHoTT.Syntax.FrontendAgreement

/-!
# The frontend definition interpreted by HoTTLean

The elaborated value `raw` of `Identity.toEquiv₀₀` has a typing derivation `raw_wf` in the empty
signature. Since the derivation is closed in the empty signature, HoTTLean's total term
interpreter evaluates `raw` in every interpretation over a sequence of at least `univMax` universe
embeddings, even when the interpreter has values for other constants (`interpret`). HoTTLean's
soundness theorem for the five judgment forms (`Sound`) transports this evaluation across the
judgmental equality `value_eq` between `raw` and the explicit J expression `normal`
(`convert_mem`, `interpret_normal`). In every tower of Kan levels of length `univMax` with a bridge
`b` for the operations of its level 0, `normal` evaluates to the closed J-defined comparison of the
tower (`normal_mem`), hence so does `raw` (`agreement`).

The results `agreement` and `raw_mem` in the namespace `KanUniverseTower.Expanded` are stated for
any tower `T`. Those in the namespace `Expanded` are stated for the simplicial tower of a sequence
of cutoffs `K` with classifiers `D`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `Expanded.interpret`: HoTTLean's interpreter applied to the typing derivation of `raw`.

## Main results

* `Expanded.convert_mem`: an interpretation of a closed term of level 1 also interprets every term
  judgmentally equal to it in the empty signature.
* `KanUniverseTower.agreement`, `KanUniverseTower.Expanded.agreement`: the interpreted frontend
  comparison is `KanUniverseTower.Univalence.closedComparison`.
* `KanUniverseTower.Expanded.raw_mem`: `KanUniverseTower.Univalence.closedComparison` interprets
  `raw`.
* `Expanded.agreement`, `Expanded.raw_mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory ChosenTerminal SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.Expanded
universe v

theorem raw_wf : noAxioms Lean.Name ∣ [] ⊢[1] raw : rawType :=
  value_eq.wf_left.conv type_eq.symm_tp

section
variable {C : Type*} [Category.{v} C] [ChosenTerminal C]
    {s : UHomSeq C} [s.PiSeq] [s.SigSeq] [s.IdSeq]
    (I : Model.UnstructuredUniverse.Interpretation Lean.Name s)
    (len : univMax ≤ s.length)

theorem no_constants : I.Wf len (noAxioms Lean.Name) where
  ax eq := by cases eq

/-- HoTTLean's total interpreter applied to the original syntax at its original type. -/
def interpret : (𝟭_ C) ⟶ (s[1]'(raw_wf.lt_slen len)).Tm :=
  letI : Fact (I.Wf len (noAxioms Lean.Name)) := ⟨no_constants I len⟩
  I.interpTm (slen := len) raw_wf

theorem interpret_mem :
    interpret I len ∈ I.ofTerm s.nilCObj 1 raw (raw_wf.lt_slen len) := by
  have : Fact (I.Wf len (noAxioms Lean.Name)) := ⟨no_constants I len⟩
  exact I.interpTm_mem (slen := len) raw_wf

theorem convert_mem {t u A : Expr Lean.Name} (eq : noAxioms Lean.Name ∣ [] ⊢[1] t ≡ u : A)
    {f : (𝟭_ C) ⟶ (s[1]'(eq.wf_left.lt_slen len)).Tm}
    (ht : f ∈ I.ofTerm s.nilCObj 1 t (eq.wf_left.lt_slen len)) :
    f ∈ I.ofTerm s.nilCObj 1 u (eq.wf_left.lt_slen len) := by
  have ⟨Δ, hΔ, _, _, _, g, hg, hu, _⟩ :=
    (sound_of_wf I _ (no_constants I len)).2.2.2.2 eq
  have hc : Δ = s.nilCObj := Part.mem_some_iff.mp hΔ
  subst Δ
  have he := Part.mem_unique hg ht
  subst g
  exact hu

theorem interpret_normal :
    interpret I len ∈ I.ofTerm s.nilCObj 1 normal (raw_wf.lt_slen len) :=
  convert_mem I len value_eq (interpret_mem I len)

end

end SimplicialHoTT.Expanded

namespace SimplicialHoTT.KanUniverseTower.Expanded
open SimplicialHoTT.Expanded (interpret interpret_mem interpret_normal raw)
universe v

variable (T : KanUniverseTower.{v} univMax)
    (I : Model.UnstructuredUniverse.Interpretation Lean.Name T.toUHomSeq)
    (b : Bridge (T.ops 0))

/-- In every interpretation on a tower `T` of Kan levels with a bridge `b` for the operations of
its level 0, HoTTLean's interpreter sends the elaborated value `raw` of `Identity.toEquiv₀₀` to the
closed J-defined comparison `KanUniverseTower.Univalence.closedComparison` of the tower. -/
theorem agreement :
    interpret I T.length_ok = Univalence.closedComparison T b :=
  Part.mem_unique (interpret_normal I T.length_ok) (normal_mem T I b)

/-- In every interpretation on a tower `T` of Kan levels with a bridge `b` for the operations of
its level 0, the closed J-defined comparison interprets the elaborated value `raw` of
`Identity.toEquiv₀₀`. -/
theorem raw_mem : Univalence.closedComparison T b ∈
    I.ofTerm T.toUHomSeq.nilCObj 1 raw (by change 1 < 4; decide) := by
  rw [← agreement T I b]
  exact interpret_mem I T.length_ok

end SimplicialHoTT.KanUniverseTower.Expanded

namespace SimplicialHoTT.KanUniverseTower
universe v

/-- Agreement of the frontend with the model, for any tower `T` of Kan levels of length `univMax`
and any bridge `b` for the operations of its level 0: HoTTLean's interpreter sends the elaborated
value of `Identity.toEquiv₀₀` (`Expanded.interpret`) to the closed J-defined comparison
`KanUniverseTower.Univalence.closedComparison` of the tower, whatever values the interpretation
`I` has for the constants. -/
theorem agreement (T : KanUniverseTower.{v} univMax)
    (I : Model.UnstructuredUniverse.Interpretation Lean.Name T.toUHomSeq)
    (b : Bridge (T.ops 0)) :
    Expanded.interpret I T.length_ok = Univalence.closedComparison T b :=
  Expanded.agreement T I b

end SimplicialHoTT.KanUniverseTower

namespace SimplicialHoTT.Expanded
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (I : Model.UnstructuredUniverse.Interpretation Lean.Name (K.seq D))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- In every interpretation over the simplicial tower with a bridge `b` for the lowest classifier
`D 0`, HoTTLean's interpreter sends the elaborated value `raw` of `Identity.toEquiv₀₀` to the closed
J-defined comparison `Univalence.closedComparison` of the model. -/
theorem agreement :
    interpret I (K.length_ok D) = Univalence.closedComparison K D b :=
  KanUniverseTower.Expanded.agreement ((K.kanUniverseTower D).truncate univMax) I b

theorem raw_mem : Univalence.closedComparison K D b ∈
    I.ofTerm (K.seq D).nilCObj 1 raw (by change 1 < 4; decide) :=
  KanUniverseTower.Expanded.raw_mem ((K.kanUniverseTower D).truncate univMax) I b

end SimplicialHoTT.Expanded
