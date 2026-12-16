import SimplicialHoTT.Syntax.LowerSyntax
import SimplicialHoTT.Interpretation.MixedPredicate

/-!
# Interpreting the lower equivalence type

Each Σ body is evaluated at the generic element of the preceding
family. In the two section laws, evaluate both applications at the
bound variable and use the lower identity introduction operation.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.LowerEquiv
open MixedPredicate
universe v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable (N : Operations.{v}) {Γ : Kan.{v}} (a b : N.Ty Γ)

private def generic : N.Tm (N.arr (N.U.disp (N.arr a b) ≫ a) (N.U.disp (N.arr a b) ≫ b)) :=
  ⟨N.U.var _, (N.U.var_tp _).trans (N.arr_subst _ _ _).symm⟩

end

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (K.seq D))
    {Γ : (K.seq D).CObj} {A B f g h : Expr χ} {a b : (D 0).Ty Γ.1}

local notation "M" => Levels.operations (Cutoffs.lowerPair K D) (Cutoffs.embedding K D)
local notation "zeroOk" => Nat.zero_lt_succ (Model.UnstructuredUniverse.UHomSeq.length (Cutoffs.seq K D))

theorem arrow_mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).arr a b ∈ I.ofType Γ 0 (arrow 0 0 A B) zeroOk := by
  exact I.mem_ofType_pi.mpr ⟨rfl, a, ha, _, I.mem_ofType_wk (X := a) zeroOk hb, rfl⟩

theorem section_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).sectionCode a ((M).composite a b F G) ∈ I.ofType Γ 0 (sectionLaw 0 0 A B f g) zeroOk := by
  exact I.mem_ofType_pi.mpr ⟨rfl, _, ha, _,
    sectionBody_mem K D I zeroOk zeroOk F G ha hb hf hg ((M).composite a b F G)
      ((M).sectionValue_apply a b F G), rfl⟩

theorem laws_mem (F : (M).Tm ((M).arr a b)) (G H : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk)
    (hh : H.val ∈ I.ofTerm Γ 0 h zeroOk) :
    (M).laws.code ⟨⟨⟨(a,b),F⟩,G⟩,H⟩ ∈ I.ofType Γ 0 (laws 0 0 A B f g h) zeroOk := by
  let z : (M).inverse₂.Tm.obj (.op Γ.1) := ⟨⟨⟨(a,b),F⟩,G⟩,H⟩
  have left := section_mem K D I F G ha hb hf hg
  have right := section_mem K D I H F hb ha hh hf
  have w := I.mem_ofType_wk (X := (M).leftLaw.code z) zeroOk right
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, left, _, ?_, rfl⟩
  change (M).rightLaw.code ((M).inverse₂.Tm.map ((M).U.disp ((M).leftLaw.code z)).op z) ∈ _
  rw [(M).rightLaw.naturality]
  exact w

theorem second_mem (F : (M).Tm ((M).arr a b)) (G : (M).Tm ((M).arr b a))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) (hg : G.val ∈ I.ofTerm Γ 0 g zeroOk) :
    (M).secondInverse.code ⟨⟨(a,b),F⟩,G⟩ ∈
      I.ofType Γ 0 (secondInverse 0 0 A B f g) zeroOk := by
  let c := (M).arr b a
  let σ := (M).U.disp c
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem K D I hb ha, _, ?_, rfl⟩
  exact laws_mem K D I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := shift f) (g := shift g) (h := .bvar 0)
    (a := σ ≫ a) (b := σ ≫ b)
    ((M).along _ _ F σ) ((M).along _ _ G σ) (generic (M) b a)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (I.mem_ofTerm_wk (X := c) zeroOk hf) (I.mem_ofTerm_wk (X := c) zeroOk hg)
    (var_mem K D I (Γ := Γ) zeroOk c)

theorem isEquiv_mem (F : (M).Tm ((M).arr a b))
    (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk)
    (hf : F.val ∈ I.ofTerm Γ 0 f zeroOk) :
    (M).isEquivCode a b F ∈ I.ofType Γ 0 (isEquiv 0 0 A B f) zeroOk := by
  let c := (M).arr b a
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem K D I hb ha, _, ?_, rfl⟩
  exact second_mem K D I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := shift f) (g := .bvar 0)
    (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ b)
    ((M).along _ _ F ((M).U.disp c)) (generic (M) b a)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (I.mem_ofTerm_wk (X := c) zeroOk hf) (var_mem K D I (Γ := Γ) zeroOk c)

/-- The expanded sum of lower equivalences evaluates to the target of the J comparison. -/
theorem mem (ha : a ∈ I.ofType Γ 0 A zeroOk) (hb : b ∈ I.ofType Γ 0 B zeroOk) :
    (M).equivCode a b ∈ I.ofType Γ 0 (equiv A B) zeroOk := by
  let c := (M).arr a b
  refine I.mem_ofType_sigma.mpr ⟨rfl, _, arrow_mem K D I ha hb, _, ?_, rfl⟩
  exact isEquiv_mem K D I (Γ := Γ.snoc zeroOk c)
    (A := shift A) (B := shift B) (f := .bvar 0)
    (a := (M).U.disp c ≫ a) (b := (M).U.disp c ≫ b)
    (generic (M) a b)
    (I.mem_ofType_wk (X := c) zeroOk ha) (I.mem_ofType_wk (X := c) zeroOk hb)
    (var_mem K D I (Γ := Γ) zeroOk c)

end SimplicialHoTT.LowerEquiv
