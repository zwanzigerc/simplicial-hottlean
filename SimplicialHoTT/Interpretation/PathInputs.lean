import SimplicialHoTT.Syntax.NormalForm
import SimplicialHoTT.Interpretation.JBridge
import SimplicialHoTT.Interpretation.PathArgument

/-! # The two endpoints and the bound path under weakening and path induction -/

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


structure Inputs (I : Model.UnstructuredUniverse.Interpretation χ (S))
    (Γ : (S).CObj) (z : Γ.1 ⟶ (M).pathCtx) (x y p : Expr χ) : Prop where
  left : FrontJ.left K D z ∈ I.ofTerm Γ 1 x ok₁
  right : FrontJ.right K D z ∈ I.ofTerm Γ 1 y ok₁
  path : z ≫ FrontJ.pathTerm K D ∈ I.ofTerm Γ 1 p ok₁

namespace Inputs
variable {z : Γ.1 ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx} (h : Inputs I Γ z x y p)

include h

theorem src : z ≫ (M).src ∈ I.ofType Γ 0 (.el x) ok₀ :=
  I.mem_ofType_el.mpr ⟨Nat.zero_lt_succ 2, _, h.left,
    FrontJ.left_tp K D z, ((S).el_code (i := 0) (Nat.zero_lt_succ 2) (z ≫ (M).src)).symm⟩

theorem tgt : z ≫ (M).tgt ∈ I.ofType Γ 0 (.el y) ok₀ :=
  I.mem_ofType_el.mpr ⟨Nat.zero_lt_succ 2, _, h.right,
    FrontJ.right_tp K D z, ((S).el_code (i := 0) (Nat.zero_lt_succ 2) (z ≫ (M).tgt)).symm⟩

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
theorem wk (a : (D 0).Ty Γ.1) :
    Inputs I (Γ.snoc ok₀ a) ((M).U.disp a ≫ z) (shift x) (shift y) (shift p) := by
  constructor
  · rw [FrontJ.left, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.left
  · rw [FrontJ.right, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.right
  · rw [Category.assoc]
    exact I.mem_ofTerm_wk (X := a) ok₀ h.path

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
theorem underJ : Inputs I (FrontJ.motiveCtx K D (Γ := Γ) z) (FrontJ.decode K D z)
    (shift (shift x)) (.bvar 1) (.bvar 0) := by
  constructor
  · rw [FrontJ.left, FrontJ.decode_src, Category.assoc, Category.assoc]
    exact I.mem_ofTerm_wk (X := FrontJ.paths K D z) ok₁
      (I.mem_ofTerm_wk (X := FrontJ.lower K D Γ.1) ok₁ h.left)
  · rw [FrontJ.right, Category.assoc, FrontJ.decode_tgt]
    exact I.mem_ofTerm_wk (X := FrontJ.paths K D z) ok₁
      (var_mem K D I (Γ := Γ) ok₁ (FrontJ.lower K D Γ.1))
  · rw [FrontJ.decode_pathTerm]
    exact var_mem K D I (Γ := FamilySyntax.extend (S) (K.length_ok D) Γ) ok₁ _

end Inputs

variable (K D I)

-- Elaborating this proof takes more than Lean's default heartbeat limit.
set_option maxHeartbeats 1000000 in
-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The third binder in the frontend definition names the path between the first two. -/
theorem bound_inputs :
    let ρ := (L).readPair (E)
    let Δ := FamilySyntax.pairCtx (S) (K.length_ok D)
    Inputs I (Δ.snoc ok₁ (ρ ≫ (L).sourceCode (E))) ((L).pathArgument (E) ρ)
      (.bvar 2) (.bvar 1) (.bvar 0) := by
  intro ρ Δ
  let c := ρ ≫ (L).sourceCode (E)
  constructor
  · rw [FrontJ.left, Levels.pathArgument_src, Category.assoc]
    have eq : (ρ ≫ (D 0).first) ≫ (E).asTm = (S).firstCode (K.length_ok D) :=
      Univalence.first_code K D
    erw [eq]
    exact I.mem_ofTerm_wk (X := c) ok₁ (FamilySyntax.first_mem (S) (K.length_ok D) I)
  · rw [FrontJ.right, Levels.pathArgument_tgt, Category.assoc]
    have eq : (ρ ≫ (D 0).second) ≫ (E).asTm = (S).secondCode (K.length_ok D) :=
      Univalence.second_code K D
    erw [eq]
    exact I.mem_ofTerm_wk (X := c) ok₁ (FamilySyntax.second_mem (S) (K.length_ok D) I)
  · rw [show (L).pathArgument (E) ρ ≫ FrontJ.pathTerm K D = (V).var c from
      ObjectProperty.hom_ext _ ((L).pathArgument_var (E) ρ)]
    exact var_mem K D I (Γ := Δ) ok₁ c

end SimplicialHoTT.Expanded
