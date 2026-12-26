/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Frontend
import SimplicialHoTT.Direct.Funext

/-!
# Function extensionality through the structured interpreter

`Funext.funextType` is the elaborated type of the axiom `HoTT0.funext₀₀` of HoTTLean's example. It
states that `happly : f = g → Π a, f a = g a` is an equivalence for dependent functions
`f g : Π (a : A), B a` between types of level 0. Let `T` be a tower of Kan levels of length
`univMax`, with a bridge `b` for the operations of its level 0, the univalence criterion for its
display. The total structured interpreter, under the interpretation `towerSequence.frontend T b` of
the univalence constant, sends this type to a closed type of level 1
(`towerSequence.funextTypeValue`), and every term derived with this type in `Expanded.signature` to
a closed term over it (`towerSequence.funextOf`). The term `Funext.Derivation.value` is derived with
this type (`Funext.derived_wf`), and `towerSequence.funext₀₀` is its value.

Function extensionality is not a hypothesis on the model. The only axiom of `Expanded.signature` is
univalence: the syntax derives `Funext.Derivation.value` from the univalence constant alone, and the
constant has a value because `b` is given. The values are the ones that the unstructured interpreter
gives on the tower (`KanUniverseTower.Funext.interpretedType`, `KanUniverseTower.Funext.interpret`
and `KanUniverseTower.funext`), since the two interpreters agree on types and terms
(`Bridge.GenericFrontend`).

For a family `D` of classifiers at the cutoffs `K` with a bridge at level 0, the declarations in the
namespace `PR178.Generic` are those for the tower `(K.kanUniverseTower D).truncate univMax`. Those
in the namespace `PR178` are the instances at the direct classifiers.

## Main definitions

* `PR178.towerSequence.funextTypeValue`: the value of `Funext.funextType`.
* `PR178.towerSequence.funextOf`: the value of a term derived with the type `Funext.funextType` from
  the univalence constant.
* `PR178.towerSequence.funext₀₀`: the value of `Funext.Derivation.value`.
* `PR178.Generic.funextTypeValue`, `PR178.Generic.funextOf`, `PR178.Generic.funext₀₀`: the same for
  a family of classifiers.
* `PR178.funextTypeValue`, `PR178.funextOf`, `PR178.funext₀₀`: the same for the direct presentation.

## Main results

* `PR178.towerSequence.funextTypeValue_mem`, `PR178.towerSequence.funextOf_mem`,
  `PR178.towerSequence.funext₀₀_mem`: the values are the structured interpretations of the type and
  of the terms in the empty context.
* `PR178.towerSequence.funextOf_tp`, `PR178.towerSequence.funext₀₀_tp`: the values of the terms lie
  over the value of the type.
* `PR178.towerSequence.funextType_agreement`, `PR178.towerSequence.funextOf_agreement`,
  `PR178.towerSequence.funext₀₀_agreement`: the values are those of the unstructured interpreter.
* The same for a family of classifiers in `PR178.Generic`, and for the direct presentation in
  `PR178`, with the agreement with `Direct.funextOf` (`PR178.funextOf_agreement`) and
  `Direct.funext₀₀` (`PR178.funext₀₀_agreement`).
-/

noncomputable section
open CategoryTheory ChosenTerminal Model SimplicialHoTT.ClanPresentation
open SynthLean

namespace SimplicialHoTT.PR178.towerSequence
universe v
variable (T : KanUniverseTower.{v} univMax) (b : Bridge (T.ops 0))

/-- The value of `Funext.funextType`, the elaborated type of HoTTLean's `HoTT0.funext₀₀`, under the
total structured interpreter: a closed type of level 1 of the tower. -/
def funextTypeValue : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Ty :=
  letI : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  StructuredUniverse.Interpretation.interpTy (I := frontend T b) (slen := length_ok T)
    (Funext.funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

/-- The type `funextTypeValue T b` is the structured interpretation of `Funext.funextType` in the
empty context. -/
theorem funextTypeValue_mem :
    funextTypeValue T b ∈ (frontend T b).ofType (towerSequence T).nilCObj 1 Funext.funextType
      (by change 1 < 4; decide) := by
  have : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  exact StructuredUniverse.Interpretation.interpTy_mem (I := frontend T b) (slen := length_ok T)
    (Funext.funext_type_wf.of_axioms_le (Axioms.empty_le Expanded.signature))

/-- The structured and the unstructured interpreter give the function extensionality type the same
value. -/
theorem funextType_agreement :
    funextTypeValue T b = KanUniverseTower.Funext.interpretedType T b :=
  Part.mem_unique (frontend_type T b _ 1 _ _ ▸ funextTypeValue_mem T b)
    (KanUniverseTower.Funext.interpretedType_mem T b)

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

/-- The value, under the total structured interpreter, of a term `t` derived in
`Expanded.signature` with the type `Funext.funextType`: a closed term of level 1 of the tower. The
derivation `ht` may use the univalence constant and no other axiom. -/
def funextOf : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  letI : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  StructuredUniverse.Interpretation.interpTm (I := frontend T b) (slen := length_ok T) ht

/-- The term `funextOf T b ht` is the structured interpretation of `t` in the empty context. -/
theorem funextOf_mem :
    funextOf T b ht ∈ (frontend T b).ofTerm (towerSequence T).nilCObj 1 t
      (by change 1 < 4; decide) := by
  have : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  exact StructuredUniverse.Interpretation.interpTm_mem (I := frontend T b) (slen := length_ok T) ht

/-- The term `funextOf T b ht` lies over the interpreted function extensionality type. -/
theorem funextOf_tp : funextOf T b ht ≫ (T.level 1).model.tp = funextTypeValue T b := by
  have : Fact ((frontend T b).Wf (length_ok T) Expanded.signature) := ⟨frontend_wf T b⟩
  exact StructuredUniverse.Interpretation.interpTm_tp (I := frontend T b) (slen := length_ok T) ht

/-- The structured and the unstructured interpreter give a term derived with the function
extensionality type the same value. -/
theorem funextOf_agreement :
    funextOf T b ht = (KanUniverseTower.Funext.interpret T b ht).val :=
  Part.mem_unique (frontend_term T b _ 1 _ _ ▸ funextOf_mem T b ht)
    (KanUniverseTower.Funext.interpret_mem T b ht)

/-- Function extensionality in the structured semantics, on every tower `T` of Kan levels of length
`univMax` whose level 0 satisfies the univalence criterion `b`: the value of
`Funext.Derivation.value` under the total structured interpreter. The type of this term is
`Funext.funextType`, the elaborated type of HoTTLean's `HoTT0.funext₀₀`, and the syntax derives it
from the univalence constant alone (`Funext.derived_wf`). -/
def funext₀₀ : (𝟭_ Kan.{v}) ⟶ (T.level 1).model.Tm :=
  funextOf T b Funext.derived_wf

/-- The term `funext₀₀ T b` is the structured interpretation of `Funext.Derivation.value` in the
empty context. -/
theorem funext₀₀_mem :
    funext₀₀ T b ∈ (frontend T b).ofTerm (towerSequence T).nilCObj 1 Funext.Derivation.value
      (by change 1 < 4; decide) :=
  funextOf_mem T b Funext.derived_wf

/-- The term `funext₀₀ T b` lies over the interpreted function extensionality type. -/
theorem funext₀₀_tp : funext₀₀ T b ≫ (T.level 1).model.tp = funextTypeValue T b :=
  funextOf_tp T b Funext.derived_wf

/-- The term `funext₀₀ T b` is the value `T.funext b` of the unstructured interpreter
(`KanUniverseTower.funext`). -/
theorem funext₀₀_agreement : funext₀₀ T b = (T.funext b).val :=
  funextOf_agreement T b Funext.derived_wf

end SimplicialHoTT.PR178.towerSequence

namespace SimplicialHoTT.PR178.Generic
universe v
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    (b : Bridge ((D 0).ops (K.inaccessible 0)))

/-- The value of `Funext.funextType`, the elaborated type of HoTTLean's `HoTT0.funext₀₀`, under the
total structured interpreter. -/
def funextTypeValue : (𝟭_ Kan.{v}) ⟶ (D 1).model.Ty :=
  towerSequence.funextTypeValue ((K.kanUniverseTower D).truncate univMax) b

/-- The type `funextTypeValue K D b` is the structured interpretation of `Funext.funextType` in the
empty context. -/
theorem funextTypeValue_mem :
    funextTypeValue K D b ∈
      (frontend K D b).ofType (sequence K D univMax).nilCObj 1 Funext.funextType
        (by change 1 < 4; decide) :=
  towerSequence.funextTypeValue_mem ((K.kanUniverseTower D).truncate univMax) b

/-- The structured and the unstructured interpreter give the function extensionality type the same
value. -/
theorem funextType_agreement : funextTypeValue K D b = Funext.interpretedType K D b :=
  towerSequence.funextType_agreement ((K.kanUniverseTower D).truncate univMax) b

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

/-- The value, under the total structured interpreter, of a term `t` derived in
`Expanded.signature` with the type `Funext.funextType`. The derivation `ht` may use the univalence
constant and no other axiom. -/
def funextOf : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  towerSequence.funextOf ((K.kanUniverseTower D).truncate univMax) b ht

/-- The term `funextOf K D b ht` is the structured interpretation of `t` in the empty context. -/
theorem funextOf_mem :
    funextOf K D b ht ∈ (frontend K D b).ofTerm (sequence K D univMax).nilCObj 1 t
      (by change 1 < 4; decide) :=
  towerSequence.funextOf_mem ((K.kanUniverseTower D).truncate univMax) b ht

/-- The term `funextOf K D b ht` lies over the interpreted function extensionality type. -/
theorem funextOf_tp : funextOf K D b ht ≫ (D 1).model.tp = funextTypeValue K D b :=
  towerSequence.funextOf_tp ((K.kanUniverseTower D).truncate univMax) b ht

/-- The structured and the unstructured interpreter give a term derived with the function
extensionality type the same value. -/
theorem funextOf_agreement : funextOf K D b ht = (Funext.interpret K D b ht).val :=
  towerSequence.funextOf_agreement ((K.kanUniverseTower D).truncate univMax) b ht

/-- Function extensionality in the structured semantics, for any family of classifiers with a
bridge at level 0: the value of `Funext.Derivation.value`, which the syntax derives from the
univalence constant alone, under the total structured interpreter. -/
def funext₀₀ : (𝟭_ Kan.{v}) ⟶ (D 1).model.Tm :=
  towerSequence.funext₀₀ ((K.kanUniverseTower D).truncate univMax) b

/-- The term `funext₀₀ K D b` is the structured interpretation of `Funext.Derivation.value` in the
empty context. -/
theorem funext₀₀_mem :
    funext₀₀ K D b ∈ (frontend K D b).ofTerm (sequence K D univMax).nilCObj 1
      Funext.Derivation.value (by change 1 < 4; decide) :=
  towerSequence.funext₀₀_mem ((K.kanUniverseTower D).truncate univMax) b

/-- The term `funext₀₀ K D b` lies over the interpreted function extensionality type. -/
theorem funext₀₀_tp : funext₀₀ K D b ≫ (D 1).model.tp = funextTypeValue K D b :=
  towerSequence.funext₀₀_tp ((K.kanUniverseTower D).truncate univMax) b

/-- The term `funext₀₀ K D b` is the value `Funext.derived K D b` of the unstructured
interpreter. -/
theorem funext₀₀_agreement : funext₀₀ K D b = (Funext.derived K D b).val :=
  towerSequence.funext₀₀_agreement ((K.kanUniverseTower D).truncate univMax) b

end SimplicialHoTT.PR178.Generic

namespace SimplicialHoTT.PR178
universe v
variable (K : Cutoffs.{v})

local notation "D" => Direct.classifiers K
local notation "b" => Direct.bridgeAt (K.inaccessible 0)
local notation "S" => direct K univMax

/-- The value of `Funext.funextType`, the elaborated type of HoTTLean's `HoTT0.funext₀₀`, under the
total structured interpreter. -/
def funextTypeValue : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Ty :=
  Generic.funextTypeValue K D b

/-- The type `funextTypeValue K` is the structured interpretation of `Funext.funextType` in the
empty context. -/
theorem funextTypeValue_mem :
    funextTypeValue K ∈ (frontend K).ofType (S).nilCObj 1 Funext.funextType
      (by change 1 < 4; decide) :=
  Generic.funextTypeValue_mem K D b

/-- The structured and the unstructured interpreter give the function extensionality type the same
value. -/
theorem funextType_agreement : funextTypeValue K = Funext.interpretedType K D b :=
  Generic.funextType_agreement K D b

variable {t : Expr Lean.Name} (ht : Expanded.signature ∣ [] ⊢[1] t : Funext.funextType)

/-- The value, under the total structured interpreter, of a term `t` derived in
`Expanded.signature` with the type `Funext.funextType`. The derivation `ht` may use the univalence
constant and no other axiom. -/
def funextOf : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  Generic.funextOf K D b ht

/-- The term `funextOf K ht` is the structured interpretation of `t` in the empty context. -/
theorem funextOf_mem :
    funextOf K ht ∈ (frontend K).ofTerm (S).nilCObj 1 t (by change 1 < 4; decide) :=
  Generic.funextOf_mem K D b ht

/-- The term `funextOf K ht` lies over the interpreted function extensionality type. -/
theorem funextOf_tp : funextOf K ht ≫ ((D) 1).model.tp = funextTypeValue K :=
  Generic.funextOf_tp K D b ht

/-- The term `funextOf K ht` is the value `Direct.funextOf K ht` of the unstructured
interpreter. -/
theorem funextOf_agreement : funextOf K ht = (Direct.funextOf K ht).val :=
  Generic.funextOf_agreement K D b ht

/-- Function extensionality in the structured semantics of the direct presentation: the value of
`Funext.Derivation.value`, which the syntax derives from the univalence constant alone, under the
total structured interpreter. -/
def funext₀₀ : (𝟭_ Kan.{v}) ⟶ ((D) 1).model.Tm :=
  Generic.funext₀₀ K D b

/-- The term `funext₀₀ K` is the structured interpretation of `Funext.Derivation.value` in the
empty context. -/
theorem funext₀₀_mem :
    funext₀₀ K ∈ (frontend K).ofTerm (S).nilCObj 1 Funext.Derivation.value
      (by change 1 < 4; decide) :=
  Generic.funext₀₀_mem K D b

/-- The term `funext₀₀ K` lies over the interpreted function extensionality type. -/
theorem funext₀₀_tp : funext₀₀ K ≫ ((D) 1).model.tp = funextTypeValue K :=
  Generic.funext₀₀_tp K D b

/-- The term `funext₀₀ K` is the value `Direct.funext₀₀ K` of the unstructured interpreter. -/
theorem funext₀₀_agreement : funext₀₀ K = (Direct.funext₀₀ K).val :=
  Generic.funext₀₀_agreement K D b

end SimplicialHoTT.PR178
