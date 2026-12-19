/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Syntax.ReflSyntax
import SimplicialHoTT.Interpretation.LowerEquiv

/-!
# Evaluation of the two identity functions and both section laws

HoTTLean's `isEquiv₀₀_transport₀` proves by identity elimination that transport is an
equivalence. Its reflexivity branch `ReflBranch.proof A f` (`ReflSyntax`) uses the identity
function `ReflBranch.ident A` as both inverses and pointwise reflexivity `ReflBranch.refl A` as
both section laws. Let `T` be a tower of Kan levels of length `univMax`, and let `M` be the
operations `KanLevelPair.operations` of its two lowest levels, whose universe is that of level 0.
For a type `a` to which HoTTLean's interpreter evaluates an expression `A`, this module shows that
the interpreter evaluates `ident A` to the identity function `Operations.identityTerm a`
(`ident_mem`), `refl A` to the term `λ x, refl x` of its section law (`Operations.lawRefl`,
`refl_mem`), and `proof A f` to the proof `Operations.identityProof a` that the identity function
is an equivalence (`proof_mem`), whenever it evaluates `f` to the identity function. Pairs in the
iterated Σ-types are evaluated componentwise (`pair_mem`, `equiv_mem`).

The results in the namespace `KanUniverseTower.ReflBranch` are stated for any tower `T`. Those in
the namespace `ReflBranch` are stated for the simplicial tower of a sequence of cutoffs `K` with
classifiers `D`, where `M` is `Levels.operations`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main definitions

* `Operations.lawRefl`: the term `λ x, refl x` of the section law of the identity function.

## Main results

* `Operations.identityTerm_val`, `Operations.lawRefl_val`: the identity function and `lawRefl`
  as λ-abstractions of the variable and of its reflexivity, in the form that HoTTLean's
  interpreter produces.
* `KanUniverseTower.ReflBranch.ident_mem`, `KanUniverseTower.ReflBranch.refl_mem`: the
  interpretations of `ident A` and `refl A`.
* `KanUniverseTower.ReflBranch.pair_mem`, `KanUniverseTower.ReflBranch.equiv_mem`: pairs of a
  Σ-family of level 0, and of the interpreted type of equivalences, interpret HoTTLean's pairs.
* `KanUniverseTower.ReflBranch.proof_mem`: `Operations.identityProof a` interprets `proof A f`.
* `ReflBranch.ident_mem`, `ReflBranch.refl_mem`, `ReflBranch.pair_mem`, `ReflBranch.equiv_mem`,
  `ReflBranch.proof_mem`: the same for `Cutoffs`.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace Operations
variable (M : Operations.{v}) {Γ : Kan.{v}} (A : M.Ty Γ)

/-- The term `λ x, refl x` of the section law `Π x, Id(i (i x), x)` of the identity function `i`
of `A`, whose composite with itself is the identity (`twice_identity`). Both section laws of
`identityProof A` are this term. -/
abbrev lawRefl := M.sectionRefl A
  (M.composite A A (M.identityTerm A) (M.identityTerm A)) (M.twice_identity A)

theorem identityTerm_val :
    (M.identityTerm A).val =
      M.pi.lam (A := A) (M.U.var A ≫ M.U.tp) (M.U.var A) rfl := by
  rw [M.identityTerm_lam]
  congr 1
  exact (M.U.var_tp A).symm

theorem lawRefl_val :
    (M.lawRefl A).val =
      let r := M.D.idIntro.refl (M.U.var A) rfl
      M.pi.lam (A := A) (r ≫ M.U.tp) r rfl := by
  have hr : M.D.idIntro.refl (M.U.var A) (M.U.var_tp A) =
      M.D.idIntro.refl (M.U.var A) rfl := by
    congr 1
    exact (M.U.var_tp A).symm
  change M.pi.lam _ _ _ = _
  congr 1
  · rw [← hr, M.D.idIntro.refl_tp]
    simp only [sectionBody, M.sectionValue_id A _ (M.twice_identity A)]

end Operations

namespace KanUniverseTower.ReflBranch
open SimplicialHoTT.ReflBranch (ident refl proof)
open SimplicialHoTT.MixedPredicate (shift isEquiv)
open SimplicialHoTT.KanUniverseTower.MixedPredicate
variable (T : KanUniverseTower.{v} univMax)
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ T.toUHomSeq)
    {Γ : T.toUHomSeq.CObj} {A f : Expr χ} {a : (T.level 0).Ty Γ.1}

local notation "M" => KanLevelPair.operations T.lowerPair T.embedding
local notation "zeroOk" =>
  Nat.zero_lt_succ (Model.UnstructuredUniverse.UHomSeq.length T.toUHomSeq)

/-- If `a` interprets `A`, the identity function of `a` interprets `ident A`. -/
theorem ident_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) :
    ((M).identityTerm a).val ∈ I.ofTerm Γ 0 (ident A) zeroOk :=
  I.mem_ofTerm_lam.mpr ⟨rfl, a, ha, _, var_mem T I zeroOk a, (M).identityTerm_val a⟩

/-- If `a` interprets `A`, the term `λ x, refl x` of the section law of the identity function of
`a` interprets `refl A`. -/
theorem refl_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) :
    ((M).lawRefl a).val ∈ I.ofTerm Γ 0 (refl A) zeroOk :=
  I.mem_ofTerm_lam.mpr ⟨rfl, a, ha, _,
    I.mem_ofTerm_refl.mpr ⟨_, var_mem T I zeroOk a, rfl⟩, (M).lawRefl_val a⟩

/-- A pair in the Σ-family of families `U` and `V` of level 0 interprets HoTTLean's pair
`.pair 0 0 B t u` whenever its two components interpret `t` and `u` and the family `V`, at the
generic term of `U`, interprets `B`. -/
theorem pair_mem {P : Kan.{v}ᵒᵖ ⥤ Type v} (U : Family (M).U P)
    (V : Family (M).U U.Tm) (p : P.obj (op Γ.1)) (x : U.Term p) (y : V.Term ⟨p, x⟩)
    {B t u : Expr χ}
    (ht : x.val ∈ I.ofTerm Γ 0 t zeroOk)
    (hB : V.code (U.generic p) ∈ I.ofType (Γ.snoc zeroOk (U.code p)) 0 B zeroOk)
    (hu : y.val ∈ I.ofTerm Γ 0 u zeroOk) :
    ((U.sigmaEquiv V (M).sigma p).symm ⟨x, y⟩).val ∈ I.ofTerm Γ 0 (.pair 0 0 B t u) zeroOk :=
  I.mem_ofTerm_pair.mpr ⟨rfl, _, ht, _, x.property, _, hB, _, hu,
    y.property.trans (U.code_sec V p x), rfl⟩

/-- The pair of a function term `F : a → b` and a term `W` of its predicate `isEquiv`, a term of
the interpreted type of equivalences, interprets HoTTLean's pair of `t` and `u` in the type of
equivalences, whenever `a`, `b`, `F` and `W` interpret `A`, `B`, `t` and `u`. -/
theorem equiv_mem {B t u : Expr χ} {b : (T.level 0).Ty Γ.1}
    (F : (M).Tm ((M).arr a b)) (W : (M).Tm ((M).isEquivCode a b F))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (ht : F.val ∈ I.ofTerm Γ 0 t zeroOk) (hu : W.val ∈ I.ofTerm Γ 0 u zeroOk) :
    (((M).split a b).symm ⟨F, W⟩).val ∈ I.ofTerm Γ 0
      (.pair 0 0 (isEquiv 0 0 (shift A) (shift B) (.bvar 0)) t u) zeroOk := by
  let c := (M).arr a b
  refine pair_mem T I (M).forward (M).isEquiv (a, b) F W ht ?_ hu
  exact LowerEquiv.isEquiv_mem T I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := .bvar 0)
    (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ b)
    ((M).forward.generic (a, b)).2
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (var_mem T I (Γ := Γ) zeroOk c)

/-- If `a` interprets `A` and the identity function of `a` interprets `f`, the proof
`identityProof a` that the identity function is an equivalence interprets `proof A f`. -/
theorem proof_mem (ha : a ∈ I.ofType Γ 0 A zeroOk)
    (hf : ((M).identityTerm a).val ∈ I.ofTerm Γ 0 f zeroOk) :
    ((M).identityProof a).val ∈ I.ofTerm Γ 0 (proof A f) zeroOk := by
  let i := (M).identityTerm a
  let r := (M).lawRefl a
  let c := (M).arr a a
  let x : (M).forward.Tm.obj (op Γ.1) := ⟨(a, a), i⟩
  let y : (M).inverse₁.Tm.obj (op Γ.1) := ⟨x, i⟩
  let z : (M).inverse₂.Tm.obj (op Γ.1) := ⟨y, i⟩
  let u := ((M).leftLaw.sigmaEquiv ((M).rightLaw.pull (M).leftLaw.proj) (M).sigma z).symm ⟨r, r⟩
  let v := ((M).inverse₂.sigmaEquiv (M).laws (M).sigma y).symm ⟨i, u⟩
  have hi := ident_mem T I ha
  have hr := refl_mem T I ha
  have hw := I.mem_ofType_wk (X := c) zeroOk ha
  have hf' := I.mem_ofTerm_wk (X := c) zeroOk hf
  have hi' := I.mem_ofTerm_wk (X := c) zeroOk hi
  have hv := var_mem T I (Γ := Γ) zeroOk c
  refine pair_mem T I (M).inverse₁ (M).secondInverse x i v hi ?_ ?_
  · exact LowerEquiv.second_mem T I (Γ := Γ.snoc zeroOk c)
      (A := shift A) (B := shift A) (f := shift f) (g := .bvar 0)
      (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ a)
      ((M).along _ _ i ((M).U.disp c)) ((M).inverse₁.generic x).2 hw hw hf' hv
  refine pair_mem T I (M).inverse₂ (M).laws y i u hi ?_ ?_
  · exact LowerEquiv.laws_mem T I (Γ := Γ.snoc zeroOk c)
      (A := shift A) (B := shift A) (f := shift f) (g := shift (ident A)) (h := .bvar 0)
      (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ a)
      ((M).along _ _ i ((M).U.disp c)) ((M).along _ _ i ((M).U.disp c))
      ((M).inverse₂.generic y).2 hw hw hf' hi' hv
  refine pair_mem T I (M).leftLaw ((M).rightLaw.pull (M).leftLaw.proj) z r r hr ?_ hr
  change (M).rightLaw.code ((M).inverse₂.Tm.map ((M).U.disp ((M).leftLaw.code z)).op z) ∈ _
  rw [(M).rightLaw.naturality]
  exact I.mem_ofType_wk (X := (M).leftLaw.code z) zeroOk
    (LowerEquiv.section_mem T I i i ha ha hi hf)

end KanUniverseTower.ReflBranch

namespace ReflBranch
open MixedPredicate
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    {Γ : (K.seq D).CObj} {A f : Expr χ} {a : (D 0).Ty Γ.1}

local notation "M" => Levels.operations (Cutoffs.lowerPair K D) (Cutoffs.embedding K D)
local notation "zeroOk" =>
  Nat.zero_lt_succ (Model.UnstructuredUniverse.UHomSeq.length (Cutoffs.seq K D))

/-- If `a` interprets `A`, the identity function of `a` interprets `ident A`. -/
theorem ident_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) :
    ((M).identityTerm a).val ∈ I.ofTerm Γ 0 (ident A) zeroOk :=
  KanUniverseTower.ReflBranch.ident_mem ((K.kanUniverseTower D).truncate univMax) I ha

/-- If `a` interprets `A`, the term `λ x, refl x` of the section law of the identity function of
`a` interprets `refl A`. -/
theorem refl_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) :
    ((M).lawRefl a).val ∈ I.ofTerm Γ 0 (refl A) zeroOk :=
  KanUniverseTower.ReflBranch.refl_mem ((K.kanUniverseTower D).truncate univMax) I ha

/-- A pair in the Σ-family of families `U` and `V` of level 0 interprets HoTTLean's pair
`.pair 0 0 B t u` whenever its two components interpret `t` and `u` and the family `V`, at the
generic term of `U`, interprets `B`. -/
theorem pair_mem {P : Kan.{v}ᵒᵖ ⥤ Type v} (U : Family (M).U P)
    (V : Family (M).U U.Tm) (p : P.obj (op Γ.1)) (x : U.Term p) (y : V.Term ⟨p, x⟩)
    {B t u : Expr χ}
    (ht : x.val ∈ I.ofTerm Γ 0 t zeroOk)
    (hB : V.code (U.generic p) ∈ I.ofType (Γ.snoc zeroOk (U.code p)) 0 B zeroOk)
    (hu : y.val ∈ I.ofTerm Γ 0 u zeroOk) :
    ((U.sigmaEquiv V (M).sigma p).symm ⟨x, y⟩).val ∈ I.ofTerm Γ 0 (.pair 0 0 B t u) zeroOk :=
  KanUniverseTower.ReflBranch.pair_mem ((K.kanUniverseTower D).truncate univMax) I U V p x y
    ht hB hu

/-- The pair of a function term `F : a → b` and a term `W` of its predicate `isEquiv`, a term of
the interpreted type of equivalences, interprets HoTTLean's pair of `t` and `u` in the type of
equivalences, whenever `a`, `b`, `F` and `W` interpret `A`, `B`, `t` and `u`. -/
theorem equiv_mem {B t u : Expr χ} {b : (D 0).Ty Γ.1}
    (F : (M).Tm ((M).arr a b)) (W : (M).Tm ((M).isEquivCode a b F))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (ht : F.val ∈ I.ofTerm Γ 0 t zeroOk) (hu : W.val ∈ I.ofTerm Γ 0 u zeroOk) :
    (((M).split a b).symm ⟨F, W⟩).val ∈ I.ofTerm Γ 0
      (.pair 0 0 (isEquiv 0 0 (shift A) (shift B) (.bvar 0)) t u) zeroOk :=
  KanUniverseTower.ReflBranch.equiv_mem ((K.kanUniverseTower D).truncate univMax) I F W
    ha hb ht hu

/-- If `a` interprets `A` and the identity function of `a` interprets `f`, the proof
`identityProof a` that the identity function is an equivalence interprets `proof A f`. -/
theorem proof_mem (ha : a ∈ I.ofType Γ 0 A zeroOk)
    (hf : ((M).identityTerm a).val ∈ I.ofTerm Γ 0 f zeroOk) :
    ((M).identityProof a).val ∈ I.ofTerm Γ 0 (proof A f) zeroOk :=
  KanUniverseTower.ReflBranch.proof_mem ((K.kanUniverseTower D).truncate univMax) I ha hf

end ReflBranch
end SimplicialHoTT
