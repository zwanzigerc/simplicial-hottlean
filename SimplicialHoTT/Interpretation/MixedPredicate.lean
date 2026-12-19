/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.SimplicialInterpretation
import SimplicialHoTT.Syntax.PredicateSyntax

/-!
# Interpreting the mixed-level predicate `isEquiv` over arbitrary parameters

Let `K` be a strictly increasing sequence of inaccessible cardinals, `D i` a classifier of
`K.κ i`-small Kan fibrations for each `i`, and `I` an interpretation of a signature on the levels
0 through 3 of the simplicial tower (`Cutoffs.seq`). Let `A`, `B` and `f` be expressions that
HoTTLean's interpreter evaluates to a type `a` of level 1, a type `b` of level 0 and a term `F` of
the function type `a → b`. Then it evaluates the expanded predicate
`MixedPredicate.predicate A B f = isEquiv 1 0 A B f` of `PredicateSyntax` to the code
`Levels.isEquivCode a b F` of the mixed-level type of bi-inverse data (`MixedEquivalence`) of the
two lowest levels (`mem`). The parameters are arbitrary: nothing beyond these three evaluations is
assumed.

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

## Main results

* `MixedPredicate.var_mem`: the variable of a context extension interprets `.bvar 0`.
* `MixedPredicate.applyAt_mem`, `MixedPredicate.composite_mem`: an application, and the
  composite `g (f x)` at the bound variable.
* `MixedPredicate.sectionBody_mem`: the body of a section law.
* `MixedPredicate.arrow_mem`, `MixedPredicate.back_mem`: the function types `A → B` and `B → A`.
* `MixedPredicate.leftLaw_mem`, `MixedPredicate.rightLaw_mem`, `MixedPredicate.laws_mem`: the left
  section law at level 1, the right section law at level 0, and both.
* `MixedPredicate.secondInverse_mem`: the second inverse with both section laws.
* `MixedPredicate.mem`: the predicate `isEquiv f`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SynthLean
open Model.UnstructuredUniverse (UHomSeq)
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.MixedPredicate
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    {Γ : (K.seq D).CObj} {A B f g h : Expr χ}

local notation "s" => K.seq D

/-- The variable of the extension of `Γ` by a type `a` of level `i` interprets `.bvar 0`. -/
theorem var_mem {i : ℕ} (hi : i < (K.seq D).length + 1) (a : (D i).Ty Γ.1) :
    (D i).model.var a ∈ I.ofTerm (Γ.snoc hi a) i (.bvar 0) hi := by
  rw [Model.UnstructuredUniverse.Interpretation.ofTerm_bvar]
  exact UHomSeq.CObj.mem_var_zero.mpr ⟨rfl, rfl⟩

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
theorem applyAt_mem {i j : ℕ} (hi : i < (K.seq D).length + 1)
    (hj : j < (K.seq D).length + 1)
    {a : (D i).Ty Γ.1} {b : (D j).Ty Γ.1}
    (F : (D (max i j)).Tm ((D i).arr (D j) ((s).polyPi i j hi hj) a b))
    {Δ : (K.seq D).CObj} (σ : Δ.1 ⟶ Γ.1)
    (hf' : σ ≫ F.val ∈ I.ofTerm Δ (max i j) (shift f) (by omega))
    (hb' : σ ≫ b ∈ I.ofType Δ j (shift B) hj)
    (t : (D i).Tm (σ ≫ a)) (ht : t.val ∈ I.ofTerm Δ i g hi) :
    ((D i).applyAt (D j) ((s).polyPi i j hi hj) a b F σ t).val ∈
      I.ofTerm Δ j (.app i j (shift (shift B)) (shift f) g) hj := by
  have htF : (σ ≫ F.val) ≫ (D (max i j)).model.tp =
      (D i).arr (D j) ((s).polyPi i j hi hj) (σ ≫ a) (σ ≫ b) := by
    rw [Category.assoc, F.property, Classifier.arr_subst]
  exact I.mem_ofTerm_app.mpr ⟨hi, _, hf', _, ht, _, t.property,
    _, I.mem_ofType_wk hi (X := σ ≫ a) hb', htF, rfl⟩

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
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) hi := by
  refine applyAt_mem K D I hj hi G _ (I.mem_ofTerm_wk hi hg)
    (I.mem_ofType_wk hi ha) _ ?_
  exact applyAt_mem K D I hi hj F _ (I.mem_ofTerm_wk hi hf)
    (I.mem_ofType_wk hi hb) _ (var_mem K D I hi a)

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
          (.app i j (shift (shift B)) (shift f) (.bvar 0))) (.bvar 0)) hi := by
  have hc := composite_mem K D I hi hj F G ha hb hf hg
  rw [← hm] at hc
  exact I.mem_ofType_Id.mpr ⟨_, I.mem_ofType_wk hi (X := a) ha, _, hc, _,
    var_mem K D I hi a, ((D i).ops (K.inaccessible i)).sectionValue_tp a m,
    (D i).model.var_tp a, rfl⟩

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
  I.mem_ofType_pi.mpr ⟨rfl, _, ha, _, I.mem_ofType_wk hi (X := a) hb, rfl⟩

include ha hb in
theorem back_mem : (K.lowerPair D).back a b ∈ I.ofType Γ 1 (arrow 0 1 B A) hi :=
  I.mem_ofType_pi.mpr ⟨rfl, _, hb, _, I.mem_ofType_wk lo (X := b) ha, rfl⟩

include ha hb hf hg in
theorem leftLaw_mem :
    (D 1).sectionCode (K.inaccessible 1) a
      ((D 1).composite (D 0) (K.lowerPair D).down (K.lowerPair D).up a b F G) ∈
      I.ofType Γ 1 (sectionLaw 1 0 A B f g) hi := by
  let m := (D 1).composite (D 0) (K.lowerPair D).down (K.lowerPair D).up a b F G
  have hm := (D 1).sectionValue_apply (D 0) (K.lowerPair D).down a b F (K.lowerPair D).up G
  have p := sectionBody_mem K D I (i := 1) (j := 0) (a := a) (b := b) hi lo F G ha hb hf hg m hm
  exact I.mem_ofType_pi.mpr ⟨rfl, a, ha, _, p, rfl⟩

include ha hb hf hh in
theorem rightLaw_mem :
    (D 0).sectionCode (K.inaccessible 0) b
      ((D 0).composite (D 1) (K.lowerPair D).up (K.lowerPair D).down b a H F) ∈
      I.ofType Γ 0 (sectionLaw 0 1 B A h f) lo := by
  let m := (D 0).composite (D 1) (K.lowerPair D).up (K.lowerPair D).down b a H F
  have hm := (D 0).sectionValue_apply (D 1) (K.lowerPair D).up b a H (K.lowerPair D).down F
  have p := sectionBody_mem K D I (i := 0) (j := 1) (a := b) (b := a) lo hi H F hb ha hh hf m hm
  exact I.mem_ofType_pi.mpr ⟨rfl, b, hb, _, p, rfl⟩

include ha hb hf hg hh in
theorem laws_mem :
    (K.lowerPair D).laws.code ⟨⟨⟨(a, b), F⟩, G⟩, H⟩ ∈ I.ofType Γ 1 (laws 1 0 A B f g h) hi := by
  let z : (K.lowerPair D).inverse₂.Tm.obj (Opposite.op Γ.1) := ⟨⟨⟨(a, b), F⟩, G⟩, H⟩
  let X := (K.lowerPair D).leftLaw.code z
  have hr : ((K.lowerPair D).rightLaw.pull (K.lowerPair D).leftLaw.proj).code
      ((K.lowerPair D).leftLaw.generic z) ∈
      I.ofType (Γ.snoc hi X) 0 (shift (sectionLaw 0 1 B A h f)) lo := by
    change (K.lowerPair D).rightLaw.code
      ((K.lowerPair D).inverse₂.Tm.map ((D 1).model.disp X).op z) ∈ _
    rw [Family.naturality]
    exact I.mem_ofType_wk hi (X := X) (rightLaw_mem K D I F H ha hb hf hh)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, leftLaw_mem K D I F G ha hb hf hg, _, hr, rfl⟩

include ha hb hf hg in
theorem secondInverse_mem :
    (K.lowerPair D).secondInverse.code ⟨⟨(a, b), F⟩, G⟩ ∈
      I.ofType Γ 1 (secondInverse 1 0 A B f g) hi := by
  let z := (K.lowerPair D).inverse₂.generic (Γ := Γ.1) ⟨⟨(a, b), F⟩, G⟩
  let X := (K.lowerPair D).back a b
  have hh := laws_mem K D I (Γ := Γ.snoc hi X)
    (a := (D 1).model.disp X ≫ a) (b := (D 1).model.disp X ≫ b)
    z.1.1.2 z.1.2 z.2
    (I.mem_ofType_wk hi (X := X) ha) (I.mem_ofType_wk hi (X := X) hb)
    (I.mem_ofTerm_wk hi (X := X) hf) (I.mem_ofTerm_wk hi (X := X) hg)
    (var_mem K D I hi X)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, back_mem K D I ha hb, _, hh, rfl⟩

include ha hb hf in
/-- HoTTLean's interpreter evaluates the expanded predicate `predicate A B f`, with source of
level 1 and target of level 0, to the code `Levels.isEquivCode a b F` of the mixed-level type of
bi-inverse data, for any source `a`, target `b` and function `F` that interpret `A`, `B` and
`f`. -/
theorem mem :
    (K.lowerPair D).isEquivCode a b F ∈ I.ofType Γ 1 (predicate A B f) hi := by
  let z := (K.lowerPair D).inverse₁.generic (Γ := Γ.1) ⟨(a, b), F⟩
  let X := (K.lowerPair D).back a b
  have hg := secondInverse_mem K D I (Γ := Γ.snoc hi X)
    (a := (D 1).model.disp X ≫ a) (b := (D 1).model.disp X ≫ b)
    z.1.2 z.2
    (I.mem_ofType_wk hi (X := X) ha) (I.mem_ofType_wk hi (X := X) hb)
    (I.mem_ofTerm_wk hi (X := X) hf) (var_mem K D I hi X)
  exact I.mem_ofType_sigma.mpr ⟨rfl, _, back_mem K D I ha hb, _, hg, rfl⟩

end SimplicialHoTT.MixedPredicate
