/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.SimplicialInterpretation
import SimplicialHoTT.Syntax.PredicateSyntax

/-!
# Interpreting the mixed-level predicate `isEquiv` over arbitrary parameters

Let `T` be a tower of Kan levels of length `univMax`, and `I` an interpretation of a signature on
its levels 0 through 3 (`T.toUHomSeq`). Let `A`, `B` and `f` be expressions that HoTTLean's
interpreter evaluates to a type `a` of level 1, a type `b` of level 0 and a term `F` of the
function type `a → b`. Then it evaluates the expanded predicate
`MixedPredicate.predicate A B f = isEquiv 1 0 A B f` of `PredicateSyntax` to the code
`KanLevelPair.isEquivCode a b F` of the mixed-level type of bi-inverse data (`MixedEquivalence`)
of the two lowest levels (`mem`). The parameters are arbitrary: nothing beyond these three
evaluations is assumed.

The first part of the module works at any two levels `i` and `j`. The variable of a context
extension interprets `.bvar 0` (`var_mem`). The two applications in a section law,
`g (f x)` at the bound variable `x`, are evaluated with the chosen Π-types of the tower between
the two levels (`applyAt_mem`, `composite_mem`), so that the body `Id(m x, x)` of the semantic
section law of a self-map `m` of a context extension `Γ.a` over `Γ` interprets the body of
HoTTLean's section law whenever `m x` is `g (f x)` (`sectionBody_mem`). The second part
interprets, for the levels 1 and 0, both function types, both section laws, the second inverse
with its laws and the predicate. The three Σ-types are interpreted over the generic variables of
the families of the semantic type of bi-inverse data: each Σ body is evaluated over the context
extension by the type of the bound component, at the generic term of the preceding family.

The results in the namespace `KanUniverseTower.MixedPredicate` are stated for any tower `T`. Those
in the namespace `MixedPredicate` are stated for the levels 0 through 3 of the simplicial tower of
a sequence of cutoffs `K` with classifiers `D` (`Cutoffs.seq`), where the code is
`Levels.isEquivCode`; they are those for the tower `(K.kanUniverseTower D).truncate univMax`.

## Main results

* `KanUniverseTower.MixedPredicate.var_mem`: the variable of a context extension interprets
  `.bvar 0`.
* `KanUniverseTower.MixedPredicate.applyAt_mem`, `KanUniverseTower.MixedPredicate.composite_mem`:
  an application, and the composite `g (f x)` at the bound variable.
* `KanUniverseTower.MixedPredicate.sectionBody_mem`: the body of a section law.
* `KanUniverseTower.MixedPredicate.arrow_mem`, `KanUniverseTower.MixedPredicate.back_mem`: the
  function types `A → B` and `B → A`.
* `KanUniverseTower.MixedPredicate.leftLaw_mem`, `KanUniverseTower.MixedPredicate.rightLaw_mem`,
  `KanUniverseTower.MixedPredicate.laws_mem`: the left section law at level 1, the right section
  law at level 0, and both.
* `KanUniverseTower.MixedPredicate.secondInverse_mem`: the second inverse with both section laws.
* `KanUniverseTower.MixedPredicate.mem`: the predicate `isEquiv f`.
* `MixedPredicate.var_mem`, `MixedPredicate.applyAt_mem`, `MixedPredicate.composite_mem`,
  `MixedPredicate.sectionBody_mem`, `MixedPredicate.arrow_mem`, `MixedPredicate.back_mem`,
  `MixedPredicate.leftLaw_mem`, `MixedPredicate.rightLaw_mem`, `MixedPredicate.laws_mem`,
  `MixedPredicate.secondInverse_mem`, `MixedPredicate.mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SynthLean
open Model.UnstructuredUniverse (UHomSeq)
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanUniverseTower.MixedPredicate
open SimplicialHoTT.MixedPredicate (shift arrow sectionLaw laws secondInverse predicate)
universe v

variable (T : KanUniverseTower.{v} univMax)
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq)
    {Γ : T.toUHomSeq.CObj} {A B f g h : Expr χ}

local notation "s" => T.toUHomSeq

/-- The variable of the extension of `Γ` by a type `a` of level `i` interprets `.bvar 0`. -/
theorem var_mem {i : ℕ} (hi : i < T.toUHomSeq.length + 1) (a : (T.level i).Ty Γ.1) :
    (T.level i).model.var a ∈ I.ofTerm (Γ.snoc hi a) i (.bvar 0) hi := by
  rw [Model.UnstructuredUniverse.Interpretation.ofTerm_bvar]
  exact UHomSeq.CObj.mem_var_zero.mpr ⟨rfl, rfl⟩

/-- The application of a function term `F` of the Π-type of the tower from the level `i` to the
level `j`, reindexed along `σ`, to a term `t` interprets `.app i j` of the interpretations. -/
theorem applyAt_mem {i j : ℕ} (hi : i < T.toUHomSeq.length + 1)
    (hj : j < T.toUHomSeq.length + 1)
    {a : (T.level i).Ty Γ.1} {b : (T.level j).Ty Γ.1}
    (F : (T.level (max i j)).Tm ((T.level i).arr (T.level j) ((s).polyPi i j hi hj) a b))
    {Δ : T.toUHomSeq.CObj} (σ : Δ.1 ⟶ Γ.1)
    (hf' : σ ≫ F.val ∈ I.ofTerm Δ (max i j) (shift f) (by omega))
    (hb' : σ ≫ b ∈ I.ofType Δ j (shift B) hj)
    (t : (T.level i).Tm (σ ≫ a)) (ht : t.val ∈ I.ofTerm Δ i g hi) :
    ((T.level i).applyAt (T.level j) ((s).polyPi i j hi hj) a b F σ t).val ∈
      I.ofTerm Δ j (.app i j (shift (shift B)) (shift f) g) hj := by
  have htF : (σ ≫ F.val) ≫ (T.level (max i j)).model.tp =
      (T.level i).arr (T.level j) ((s).polyPi i j hi hj) (σ ≫ a) (σ ≫ b) := by
    rw [Category.assoc, F.property, FibrantDisplay.arr_subst]
  exact I.mem_ofTerm_app.mpr ⟨hi, _, hf', _, ht, _, t.property,
    _, I.mem_ofType_wk hi (X := σ ≫ a) hb', htF, rfl⟩

/-- The composite `g (f x)` at the variable `x` of the extension of `Γ` by `a` interprets the
composite of the interpretations of `f` and `g`. -/
theorem composite_mem {i j : ℕ} (hi : i < T.toUHomSeq.length + 1)
    (hj : j < T.toUHomSeq.length + 1)
    {a : (T.level i).Ty Γ.1} {b : (T.level j).Ty Γ.1}
    (F : (T.level (max i j)).Tm ((T.level i).arr (T.level j) ((s).polyPi i j hi hj) a b))
    (G : (T.level (max j i)).Tm ((T.level j).arr (T.level i) ((s).polyPi j i hj hi) b a))
    (ha : a ∈ I.ofType Γ i A hi) (hb : b ∈ I.ofType Γ j B hj)
    (hf : F.val ∈ I.ofTerm Γ (max i j) f (by omega))
    (hg : G.val ∈ I.ofTerm Γ (max j i) g (by omega)) :
    ((T.level j).applyAt (T.level i) ((s).polyPi j i hj hi) b a G ((T.level i).model.disp a)
      ((T.level i).applyAt (T.level j) ((s).polyPi i j hi hj) a b F ((T.level i).model.disp a)
        ⟨(T.level i).model.var a, (T.level i).model.var_tp a⟩)).val ∈
      I.ofTerm (Γ.snoc hi a) i
        (.app j i (shift (shift A)) (shift g)
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) hi := by
  refine applyAt_mem T I hj hi G _ (I.mem_ofTerm_wk hi hg)
    (I.mem_ofType_wk hi ha) _ ?_
  exact applyAt_mem T I hi hj F _ (I.mem_ofTerm_wk hi hf)
    (I.mem_ofType_wk hi hb) _ (var_mem T I hi a)

/-- For a self-map `m` over `Γ` of the extension of `Γ` by `a`, whose value at the variable `x` is
`G (F x)`, the body `Id(m x, x)` of its section law interprets the body `Id(g (f x), x)` of
HoTTLean's section law, whenever `a`, `b`, `F` and `G` interpret `A`, `B`, `f` and `g`. -/
theorem sectionBody_mem {i j : ℕ} (hi : i < T.toUHomSeq.length + 1)
    (hj : j < T.toUHomSeq.length + 1)
    {a : (T.level i).Ty Γ.1} {b : (T.level j).Ty Γ.1}
    (F : (T.level (max i j)).Tm ((T.level i).arr (T.level j) ((s).polyPi i j hi hj) a b))
    (G : (T.level (max j i)).Tm ((T.level j).arr (T.level i) ((s).polyPi j i hj hi) b a))
    (ha : a ∈ I.ofType Γ i A hi) (hb : b ∈ I.ofType Γ j B hj)
    (hf : F.val ∈ I.ofTerm Γ (max i j) f (by omega))
    (hg : G.val ∈ I.ofTerm Γ (max j i) g (by omega))
    (m : (T.level i).Map (T.level i) a a)
    (hm : (T.level i).sectionValue a m =
      ((T.level j).applyAt (T.level i) ((s).polyPi j i hj hi) b a G ((T.level i).model.disp a)
        ((T.level i).applyAt (T.level j) ((s).polyPi i j hi hj) a b F ((T.level i).model.disp a)
          ⟨(T.level i).model.var a, (T.level i).model.var_tp a⟩)).val) :
    (T.ops ⟨i, hi⟩).sectionBody a m ∈
      I.ofType (Γ.snoc hi a) i (.Id i (shift A)
        (.app j i (shift (shift A)) (shift g)
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) (.bvar 0)) hi := by
  have hc := composite_mem T I hi hj F G ha hb hf hg
  rw [← hm] at hc
  exact I.mem_ofType_Id.mpr ⟨_, I.mem_ofType_wk hi (X := a) ha, _, hc, _,
    var_mem T I hi a, (T.ops ⟨i, hi⟩).sectionValue_tp a m,
    (T.level i).model.var_tp a, rfl⟩

local notation "lo" => Nat.zero_lt_succ 3
local notation "hi" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

variable {a : (T.level 1).Ty Γ.1} {b : (T.level 0).Ty Γ.1}
    (F : T.lowerPair.high.Tm (T.lowerPair.arrow a b))
    (G H : T.lowerPair.high.Tm (T.lowerPair.back a b))
    (ha : a ∈ I.ofType Γ 1 A hi) (hb : b ∈ I.ofType Γ 0 B lo)
    (hf : F.val ∈ I.ofTerm Γ 1 f hi) (hg : G.val ∈ I.ofTerm Γ 1 g hi)
    (hh : H.val ∈ I.ofTerm Γ 1 h hi)

include ha hb in
/-- The mixed-level function type `a → b` interprets `arrow 1 0 A B`. -/
theorem arrow_mem : T.lowerPair.arrow a b ∈ I.ofType Γ 1 (arrow 1 0 A B) hi :=
  I.mem_ofType_pi.mpr ⟨rfl, _, ha, _, I.mem_ofType_wk hi (X := a) hb, rfl⟩

include ha hb in
/-- The mixed-level function type `b → a` interprets `arrow 0 1 B A`. -/
theorem back_mem : T.lowerPair.back a b ∈ I.ofType Γ 1 (arrow 0 1 B A) hi :=
  I.mem_ofType_pi.mpr ⟨rfl, _, hb, _, I.mem_ofType_wk lo (X := b) ha, rfl⟩

include ha hb hf hg in
/-- The left section law of `F` and `G`, at level 1, interprets `sectionLaw 1 0 A B f g`. -/
theorem leftLaw_mem :
    (T.level 1).sectionCode (T.formers_self 1 hi) a
      ((T.level 1).composite (T.level 0) T.lowerPair.down T.lowerPair.up a b F G) ∈
      I.ofType Γ 1 (sectionLaw 1 0 A B f g) hi := by
  let m := (T.level 1).composite (T.level 0) T.lowerPair.down T.lowerPair.up a b F G
  have hm := (T.level 1).sectionValue_apply (T.level 0) T.lowerPair.down a b F
    T.lowerPair.up G
  have p := sectionBody_mem T I (i := 1) (j := 0) (a := a) (b := b) hi lo F G ha hb hf hg m hm
  exact I.mem_ofType_pi.mpr ⟨rfl, a, ha, _, p, rfl⟩

include ha hb hf hh in
/-- The right section law of `H` and `F`, at level 0, interprets `sectionLaw 0 1 B A h f`. -/
theorem rightLaw_mem :
    (T.level 0).sectionCode (T.formers_self 0 lo) b
      ((T.level 0).composite (T.level 1) T.lowerPair.up T.lowerPair.down b a H F) ∈
      I.ofType Γ 0 (sectionLaw 0 1 B A h f) lo := by
  let m := (T.level 0).composite (T.level 1) T.lowerPair.up T.lowerPair.down b a H F
  have hm := (T.level 0).sectionValue_apply (T.level 1) T.lowerPair.up b a H
    T.lowerPair.down F
  have p := sectionBody_mem T I (i := 0) (j := 1) (a := b) (b := a) lo hi H F hb ha hh hf m hm
  exact I.mem_ofType_pi.mpr ⟨rfl, b, hb, _, p, rfl⟩

include ha hb hf hg hh in
/-- Both section laws, as a Σ-type, interpret `laws 1 0 A B f g h`. -/
theorem laws_mem :
    T.lowerPair.laws.code ⟨⟨⟨(a, b), F⟩, G⟩, H⟩ ∈ I.ofType Γ 1 (laws 1 0 A B f g h) hi := by
  let z : T.lowerPair.inverse₂.Tm.obj (Opposite.op Γ.1) := ⟨⟨⟨(a, b), F⟩, G⟩, H⟩
  let X := T.lowerPair.leftLaw.code z
  have hr : (T.lowerPair.rightLaw.pull T.lowerPair.leftLaw.proj).code
      (T.lowerPair.leftLaw.generic z) ∈
      I.ofType (Γ.snoc hi X) 0 (shift (sectionLaw 0 1 B A h f)) lo := by
    change T.lowerPair.rightLaw.code
      (T.lowerPair.inverse₂.Tm.map ((T.level 1).model.disp X).op z) ∈ _
    rw [Family.naturality]
    exact I.mem_ofType_wk hi (X := X) (rightLaw_mem T I F H ha hb hf hh)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, leftLaw_mem T I F G ha hb hf hg, _, hr, rfl⟩

include ha hb hf hg in
/-- The second inverse with both section laws interprets `secondInverse 1 0 A B f g`. -/
theorem secondInverse_mem :
    T.lowerPair.secondInverse.code ⟨⟨(a, b), F⟩, G⟩ ∈
      I.ofType Γ 1 (secondInverse 1 0 A B f g) hi := by
  let z := T.lowerPair.inverse₂.generic (Γ := Γ.1) ⟨⟨(a, b), F⟩, G⟩
  let X := T.lowerPair.back a b
  have hh := laws_mem T I (Γ := Γ.snoc hi X)
    (a := (T.level 1).model.disp X ≫ a) (b := (T.level 1).model.disp X ≫ b)
    z.1.1.2 z.1.2 z.2
    (I.mem_ofType_wk hi (X := X) ha) (I.mem_ofType_wk hi (X := X) hb)
    (I.mem_ofTerm_wk hi (X := X) hf) (I.mem_ofTerm_wk hi (X := X) hg)
    (var_mem T I hi X)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, back_mem T I ha hb, _, hh, rfl⟩

include ha hb hf in
/-- HoTTLean's interpreter evaluates the expanded predicate `predicate A B f`, with source of
level 1 and target of level 0, to the code `KanLevelPair.isEquivCode a b F` of the mixed-level
type of bi-inverse data, for any source `a`, target `b` and function `F` that interpret `A`, `B`
and `f`. -/
theorem mem :
    T.lowerPair.isEquivCode a b F ∈ I.ofType Γ 1 (predicate A B f) hi := by
  let z := T.lowerPair.inverse₁.generic (Γ := Γ.1) ⟨(a, b), F⟩
  let X := T.lowerPair.back a b
  have hg := secondInverse_mem T I (Γ := Γ.snoc hi X)
    (a := (T.level 1).model.disp X ≫ a) (b := (T.level 1).model.disp X ≫ b)
    z.1.2 z.2
    (I.mem_ofType_wk hi (X := X) ha) (I.mem_ofType_wk hi (X := X) hb)
    (I.mem_ofTerm_wk hi (X := X) hf) (var_mem T I hi X)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, back_mem T I ha hb, _, hg, rfl⟩

end SimplicialHoTT.KanUniverseTower.MixedPredicate

namespace SimplicialHoTT.MixedPredicate
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    {Γ : (K.seq D).CObj} {A B f g h : Expr χ}

local notation "s" => K.seq D

/-- The variable of the extension of `Γ` by a type `a` of level `i` interprets `.bvar 0`. -/
theorem var_mem {i : ℕ} (hi : i < (K.seq D).length + 1) (a : (D i).Ty Γ.1) :
    (D i).model.var a ∈ I.ofTerm (Γ.snoc hi a) i (.bvar 0) hi :=
  KanUniverseTower.MixedPredicate.var_mem ((K.kanUniverseTower D).truncate univMax) I hi a

theorem applyAt_mem {i j : ℕ} (hi : i < (K.seq D).length + 1)
    (hj : j < (K.seq D).length + 1)
    {a : (D i).Ty Γ.1} {b : (D j).Ty Γ.1}
    (F : (D (max i j)).Tm ((D i).arr (D j) ((s).polyPi i j hi hj) a b))
    {Δ : (K.seq D).CObj} (σ : Δ.1 ⟶ Γ.1)
    (hf' : σ ≫ F.val ∈ I.ofTerm Δ (max i j) (shift f) (by omega))
    (hb' : σ ≫ b ∈ I.ofType Δ j (shift B) hj)
    (t : (D i).Tm (σ ≫ a)) (ht : t.val ∈ I.ofTerm Δ i g hi) :
    ((D i).applyAt (D j) ((s).polyPi i j hi hj) a b F σ t).val ∈
      I.ofTerm Δ j (.app i j (shift (shift B)) (shift f) g) hj :=
  KanUniverseTower.MixedPredicate.applyAt_mem ((K.kanUniverseTower D).truncate univMax) I hi hj
    F σ hf' hb' t ht

theorem composite_mem {i j : ℕ} (hi : i < (K.seq D).length + 1)
    (hj : j < (K.seq D).length + 1)
    {a : (D i).Ty Γ.1} {b : (D j).Ty Γ.1}
    (F : (D (max i j)).Tm ((D i).arr (D j) ((s).polyPi i j hi hj) a b))
    (G : (D (max j i)).Tm ((D j).arr (D i) ((s).polyPi j i hj hi) b a))
    (ha : a ∈ I.ofType Γ i A hi) (hb : b ∈ I.ofType Γ j B hj)
    (hf : F.val ∈ I.ofTerm Γ (max i j) f (by omega))
    (hg : G.val ∈ I.ofTerm Γ (max j i) g (by omega)) :
    ((D j).applyAt (D i) ((s).polyPi j i hj hi) b a G ((D i).model.disp a)
      ((D i).applyAt (D j) ((s).polyPi i j hi hj) a b F ((D i).model.disp a)
        ⟨(D i).model.var a, (D i).model.var_tp a⟩)).val ∈
      I.ofTerm (Γ.snoc hi a) i
        (.app j i (shift (shift A)) (shift g)
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) hi :=
  KanUniverseTower.MixedPredicate.composite_mem ((K.kanUniverseTower D).truncate univMax) I hi hj
    F G ha hb hf hg

/-- For a self-map `m` over `Γ` of the extension of `Γ` by `a`, whose value at the variable `x` is
`G (F x)`, the body `Id(m x, x)` of its section law interprets the body `Id(g (f x), x)` of
HoTTLean's section law, whenever `a`, `b`, `F` and `G` interpret `A`, `B`, `f` and `g`. -/
theorem sectionBody_mem {i j : ℕ} (hi : i < (K.seq D).length + 1)
    (hj : j < (K.seq D).length + 1)
    {a : (D i).Ty Γ.1} {b : (D j).Ty Γ.1}
    (F : (D (max i j)).Tm ((D i).arr (D j) ((s).polyPi i j hi hj) a b))
    (G : (D (max j i)).Tm ((D j).arr (D i) ((s).polyPi j i hj hi) b a))
    (ha : a ∈ I.ofType Γ i A hi) (hb : b ∈ I.ofType Γ j B hj)
    (hf : F.val ∈ I.ofTerm Γ (max i j) f (by omega))
    (hg : G.val ∈ I.ofTerm Γ (max j i) g (by omega))
    (m : (D i).Map (D i) a a)
    (hm : (D i).sectionValue a m =
      ((D j).applyAt (D i) ((s).polyPi j i hj hi) b a G ((D i).model.disp a)
        ((D i).applyAt (D j) ((s).polyPi i j hi hj) a b F ((D i).model.disp a)
          ⟨(D i).model.var a, (D i).model.var_tp a⟩)).val) :
    ((D i).ops (K.inaccessible i)).sectionBody a m ∈
      I.ofType (Γ.snoc hi a) i (.Id i (shift A)
        (.app j i (shift (shift A)) (shift g)
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) (.bvar 0)) hi :=
  KanUniverseTower.MixedPredicate.sectionBody_mem ((K.kanUniverseTower D).truncate univMax) I hi
    hj F G ha hb hf hg m hm

local notation "lo" => Nat.zero_lt_succ 3
local notation "hi" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

variable {a : (D 1).Ty Γ.1} {b : (D 0).Ty Γ.1}
    (F : (K.lowerPair D).high.Tm ((K.lowerPair D).arrow a b))
    (G H : (K.lowerPair D).high.Tm ((K.lowerPair D).back a b))
    (ha : a ∈ I.ofType Γ 1 A hi) (hb : b ∈ I.ofType Γ 0 B lo)
    (hf : F.val ∈ I.ofTerm Γ 1 f hi) (hg : G.val ∈ I.ofTerm Γ 1 g hi)
    (hh : H.val ∈ I.ofTerm Γ 1 h hi)

include ha hb in
theorem arrow_mem : (K.lowerPair D).arrow a b ∈ I.ofType Γ 1 (arrow 1 0 A B) hi :=
  KanUniverseTower.MixedPredicate.arrow_mem ((K.kanUniverseTower D).truncate univMax) I ha hb

include ha hb in
theorem back_mem : (K.lowerPair D).back a b ∈ I.ofType Γ 1 (arrow 0 1 B A) hi :=
  KanUniverseTower.MixedPredicate.back_mem ((K.kanUniverseTower D).truncate univMax) I ha hb

include ha hb hf hg in
theorem leftLaw_mem :
    (D 1).sectionCode (K.inaccessible 1) a
      ((D 1).composite (D 0) (K.lowerPair D).down (K.lowerPair D).up a b F G) ∈
      I.ofType Γ 1 (sectionLaw 1 0 A B f g) hi :=
  KanUniverseTower.MixedPredicate.leftLaw_mem ((K.kanUniverseTower D).truncate univMax) I F G
    ha hb hf hg

include ha hb hf hh in
theorem rightLaw_mem :
    (D 0).sectionCode (K.inaccessible 0) b
      ((D 0).composite (D 1) (K.lowerPair D).up (K.lowerPair D).down b a H F) ∈
      I.ofType Γ 0 (sectionLaw 0 1 B A h f) lo :=
  KanUniverseTower.MixedPredicate.rightLaw_mem ((K.kanUniverseTower D).truncate univMax) I F H
    ha hb hf hh

include ha hb hf hg hh in
theorem laws_mem :
    (K.lowerPair D).laws.code ⟨⟨⟨(a, b), F⟩, G⟩, H⟩ ∈ I.ofType Γ 1 (laws 1 0 A B f g h) hi :=
  KanUniverseTower.MixedPredicate.laws_mem ((K.kanUniverseTower D).truncate univMax) I F G H
    ha hb hf hg hh

include ha hb hf hg in
theorem secondInverse_mem :
    (K.lowerPair D).secondInverse.code ⟨⟨(a, b), F⟩, G⟩ ∈
      I.ofType Γ 1 (secondInverse 1 0 A B f g) hi :=
  KanUniverseTower.MixedPredicate.secondInverse_mem ((K.kanUniverseTower D).truncate univMax) I
    F G ha hb hf hg

include ha hb hf in
/-- HoTTLean's interpreter evaluates the expanded predicate `predicate A B f`, with source of
level 1 and target of level 0, to the code `Levels.isEquivCode a b F` of the mixed-level type of
bi-inverse data, for any source `a`, target `b` and function `F` that interpret `A`, `B` and
`f`. -/
theorem mem :
    (K.lowerPair D).isEquivCode a b F ∈ I.ofType Γ 1 (predicate A B f) hi :=
  KanUniverseTower.MixedPredicate.mem ((K.kanUniverseTower D).truncate univMax) I F ha hb hf

end SimplicialHoTT.MixedPredicate
