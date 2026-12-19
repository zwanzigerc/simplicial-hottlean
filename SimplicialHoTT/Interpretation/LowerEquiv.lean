/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.LowerSyntax
import SimplicialHoTT.Interpretation.MixedPredicate

/-!
# Interpreting the lower equivalence type

Let `T` be a tower of Kan levels of length `univMax`, and let `M` be the operations
`KanLevelPair.operations` of its two lowest levels: the display of level 0 with its path types,
Π- and Σ-types, and path induction on codes through the identity eliminator of level 1. For types
`a` and `b` of level 0 to which HoTTLean's interpreter evaluates expressions `A` and `B`, it
evaluates the expanded type of equivalences `LowerEquiv.equiv A B = Σ (f : A → B), isEquiv f` of
`LowerSyntax` to the code `Operations.equivCode a b` of the interpreted type of equivalences
(`mem`). `InterpretUnivalence` and `AppliedAgreement` use this for the target `El A ≃ El B` of the
comparison in the univalence statement.

The proof interprets the nested Σ-types from the inside out, for any terms `F` of `a → b` and `G`,
`H` of `b → a` that interpret expressions `f`, `g` and `h`: a section law (`section_mem`), both
laws (`laws_mem`), the second inverse with both laws (`second_mem`) and `isEquiv f`
(`isEquiv_mem`). Each Σ body is evaluated at the generic element of the preceding family, that is,
over the context extension by the type of the bound component, whose variable interprets
`.bvar 0`. In the two section laws, both applications are evaluated at the bound variable
(`KanUniverseTower.MixedPredicate.sectionBody_mem`), and the identity type is that of level 0.

The results in the namespace `KanUniverseTower.LowerEquiv` are stated for any tower `T`. Those in
the namespace `LowerEquiv` are stated for the simplicial tower of a sequence of cutoffs `K` with
classifiers `D`, where `M` is `Levels.operations`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main results

* `KanUniverseTower.LowerEquiv.arrow_mem`: the function type `a → b` interprets
  `arrow 0 0 A B`.
* `KanUniverseTower.LowerEquiv.section_mem`, `KanUniverseTower.LowerEquiv.laws_mem`: one section
  law, and both.
* `KanUniverseTower.LowerEquiv.second_mem`, `KanUniverseTower.LowerEquiv.isEquiv_mem`: the second
  inverse with both laws, and `isEquiv f`.
* `KanUniverseTower.LowerEquiv.mem`: the type of equivalences.
* `LowerEquiv.arrow_mem`, `LowerEquiv.section_mem`, `LowerEquiv.laws_mem`,
  `LowerEquiv.second_mem`, `LowerEquiv.isEquiv_mem`, `LowerEquiv.mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.LowerEquiv
universe v

section
variable (N : Operations.{v}) {Γ : Kan.{v}} (a b : N.Ty Γ)

/-- The variable of the context extension by the function type `a → b`, as a term of the weakened
function type. -/
private def generic : N.Tm (N.arr (N.U.disp (N.arr a b) ≫ a) (N.U.disp (N.arr a b) ≫ b)) :=
  ⟨N.U.var _, (N.U.var_tp _).trans (N.arr_subst _ _ _).symm⟩

end

end SimplicialHoTT.LowerEquiv

namespace SimplicialHoTT.KanUniverseTower.LowerEquiv
open SimplicialHoTT.LowerEquiv (equiv)
open SimplicialHoTT.MixedPredicate (shift arrow sectionLaw laws secondInverse isEquiv)
open SimplicialHoTT.KanUniverseTower.MixedPredicate
universe v

variable (T : KanUniverseTower.{v} univMax)
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq)
    {Γ : T.toUHomSeq.CObj} {A B f g h : Expr χ} {a b : (T.level 0).Ty Γ.1}

local notation "M" => KanLevelPair.operations T.lowerPair T.embedding
local notation "zeroOk" =>
  Nat.zero_lt_succ (Model.UnstructuredUniverse.UHomSeq.length T.toUHomSeq)

/-- The function type `a → b` of level 0 interprets `arrow 0 0 A B`. -/
theorem arrow_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).arr a b ∈ I.ofType Γ 0 (arrow 0 0 A B) zeroOk := by
  exact I.mem_ofType_pi.mpr ⟨rfl, a, ha, _, I.mem_ofType_wk (X := a) zeroOk hb, rfl⟩

/-- The section law of `F` and `G` interprets `sectionLaw 0 0 A B f g`. -/
theorem section_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).sectionCode a ((M).composite a b F G) ∈ I.ofType Γ 0 (sectionLaw 0 0 A B f g) zeroOk := by
  exact I.mem_ofType_pi.mpr ⟨rfl, _, ha, _,
    sectionBody_mem T I zeroOk zeroOk F G ha hb hf hg ((M).composite a b F G)
      ((M).sectionValue_apply a b F G), rfl⟩

/-- Both section laws, as a Σ-type, interpret `laws 0 0 A B f g h`. -/
theorem laws_mem (F : (M).Tm ((M).arr a b)) (G H : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk)
    (hh : H.val ∈ I.ofTerm Γ 0 h zeroOk) :
    (M).laws.code ⟨⟨⟨(a, b), F⟩, G⟩, H⟩ ∈ I.ofType Γ 0 (laws 0 0 A B f g h) zeroOk := by
  let z : (M).inverse₂.Tm.obj (.op Γ.1) := ⟨⟨⟨(a, b), F⟩, G⟩, H⟩
  have left := section_mem T I F G ha hb hf hg
  have right := section_mem T I H F hb ha hh hf
  have w := I.mem_ofType_wk (X := (M).leftLaw.code z) zeroOk right
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, left, _, ?_, rfl⟩
  change (M).rightLaw.code ((M).inverse₂.Tm.map ((M).U.disp ((M).leftLaw.code z)).op z) ∈ _
  rw [(M).rightLaw.naturality]
  exact w

/-- The second inverse with both section laws interprets `secondInverse 0 0 A B f g`. -/
theorem second_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).secondInverse.code ⟨⟨(a, b), F⟩, G⟩ ∈
      I.ofType Γ 0 (secondInverse 0 0 A B f g) zeroOk := by
  let c := (M).arr b a
  let σ := (M).U.disp c
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem T I hb ha, _, ?_, rfl⟩
  exact laws_mem T I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := shift f) (g := shift g) (h := .bvar 0)
    (a := σ ≫ a) (b := σ ≫ b)
    ((M).along _ _ F σ) ((M).along _ _ G σ) (LowerEquiv.generic (M) b a)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (I.mem_ofTerm_wk (X := c) zeroOk hf) (I.mem_ofTerm_wk (X := c) zeroOk hg)
    (var_mem T I (Γ := Γ) zeroOk c)

/-- HoTTLean's interpreter evaluates `isEquiv 0 0 A B f` to the code `Operations.isEquivCode a b F`
of the interpreted predicate, whenever `a`, `b` and `F` interpret `A`, `B` and `f`. -/
theorem isEquiv_mem (F : (M).Tm ((M).arr a b))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) :
    (M).isEquivCode a b F ∈ I.ofType Γ 0 (isEquiv 0 0 A B f) zeroOk := by
  let c := (M).arr b a
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem T I hb ha, _, ?_, rfl⟩
  exact second_mem T I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := shift f) (g := .bvar 0)
    (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ b)
    ((M).along _ _ F ((M).U.disp c)) (LowerEquiv.generic (M) b a)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (I.mem_ofTerm_wk (X := c) zeroOk hf) (var_mem T I (Γ := Γ) zeroOk c)

/-- HoTTLean's interpreter evaluates the expanded type of equivalences `equiv A B` between types of
level 0 to the code `Operations.equivCode a b` of the interpreted type of equivalences, for any
`a` and `b` that interpret `A` and `B`. -/
theorem mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).equivCode a b ∈ I.ofType Γ 0 (equiv A B) zeroOk := by
  let c := (M).arr a b
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem T I ha hb, _, ?_, rfl⟩
  exact isEquiv_mem T I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := .bvar 0)
    (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ b)
    (LowerEquiv.generic (M) a b)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (var_mem T I (Γ := Γ) zeroOk c)

end SimplicialHoTT.KanUniverseTower.LowerEquiv

namespace SimplicialHoTT.LowerEquiv
open MixedPredicate
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    {Γ : (K.seq D).CObj} {A B f g h : Expr χ} {a b : (D 0).Ty Γ.1}

local notation "M" => Levels.operations (Cutoffs.lowerPair K D) (Cutoffs.embedding K D)
local notation "zeroOk" =>
  Nat.zero_lt_succ (Model.UnstructuredUniverse.UHomSeq.length (Cutoffs.seq K D))

theorem arrow_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).arr a b ∈ I.ofType Γ 0 (arrow 0 0 A B) zeroOk :=
  KanUniverseTower.LowerEquiv.arrow_mem ((K.kanUniverseTower D).truncate univMax) I ha hb

theorem section_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).sectionCode a ((M).composite a b F G) ∈ I.ofType Γ 0 (sectionLaw 0 0 A B f g) zeroOk :=
  KanUniverseTower.LowerEquiv.section_mem ((K.kanUniverseTower D).truncate univMax) I F G
    ha hb hf hg

theorem laws_mem (F : (M).Tm ((M).arr a b)) (G H : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk)
    (hh : H.val ∈ I.ofTerm Γ 0 h zeroOk) :
    (M).laws.code ⟨⟨⟨(a, b), F⟩, G⟩, H⟩ ∈ I.ofType Γ 0 (laws 0 0 A B f g h) zeroOk :=
  KanUniverseTower.LowerEquiv.laws_mem ((K.kanUniverseTower D).truncate univMax) I F G H
    ha hb hf hg hh

theorem second_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).secondInverse.code ⟨⟨(a, b), F⟩, G⟩ ∈
      I.ofType Γ 0 (secondInverse 0 0 A B f g) zeroOk :=
  KanUniverseTower.LowerEquiv.second_mem ((K.kanUniverseTower D).truncate univMax) I F G
    ha hb hf hg

/-- HoTTLean's interpreter evaluates `isEquiv 0 0 A B f` to the code `Operations.isEquivCode a b F`
of the interpreted predicate, whenever `a`, `b` and `F` interpret `A`, `B` and `f`. -/
theorem isEquiv_mem (F : (M).Tm ((M).arr a b))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) :
    (M).isEquivCode a b F ∈ I.ofType Γ 0 (isEquiv 0 0 A B f) zeroOk :=
  KanUniverseTower.LowerEquiv.isEquiv_mem ((K.kanUniverseTower D).truncate univMax) I F
    ha hb hf

/-- HoTTLean's interpreter evaluates the expanded type of equivalences `equiv A B` between types of
level 0 to the code `Operations.equivCode a b` of the interpreted type of equivalences, for any
`a` and `b` that interpret `A` and `B`. -/
theorem mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).equivCode a b ∈ I.ofType Γ 0 (equiv A B) zeroOk :=
  KanUniverseTower.LowerEquiv.mem ((K.kanUniverseTower D).truncate univMax) I ha hb

end SimplicialHoTT.LowerEquiv
