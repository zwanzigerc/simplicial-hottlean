/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.TermFamilies

/-!
# Strict dependent sums of parameterized families

Let `A` be a family of types of a universe `U` over a presheaf `P` of parameters, `B` a family of
types of `V` over the presheaf `A.Tm` of pairs of a parameter and a term of `A` at it, and `S`
HoTTLean's Σ-types with first components in `U`, second components in `V` and sums in `W`. The
family `Family.sigma` of types of `W` over `P` evaluates the dependent family `B` at the generic
variable of `A` and takes its Σ-type. HoTTLean's introduction, elimination and conversion rules
yield the corresponding bijection on typed terms (`Family.sigmaEquiv`) and its substitution
equation (`Family.sigmaEquiv_reindex`).

## Main definitions

* `Family.wk`: the weakening of a substitution to the context extensions by the codes of `A`.
* `Family.sigma`: the family of Σ-types of `B` over `A`.
* `Family.sigmaEquiv`: terms of `Family.sigma` correspond to pairs of a term of `A` and a term of
  `B` over it.

## Main results

* `Family.sigmaEquiv_reindex`: `Family.sigmaEquiv` commutes with substitution.
-/

noncomputable section
open CategoryTheory Opposite Model Model.UnstructuredUniverse
namespace SimplicialHoTT.Family
universe u v
variable {C : Type u} [Category.{v} C] {U V W : UnstructuredUniverse C}
  {P : Cᵒᵖ ⥤ Type v} (A : Family U P) (B : Family V A.Tm)
  {Γ Δ : C}

/-- The weakening of `σ : Δ ⟶ Γ` from the context extension by the code of `A` at the reindexed
parameter to the context extension by the code of `A` at `p`. -/
abbrev wk (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) :
    U.ext (A.code (P.map σ.op p)) ⟶ U.ext (A.code p) :=
  U.substWk σ (A.code p) _ (A.naturality σ p).symm

theorem generic_reindex (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) :
    A.generic (P.map σ.op p) = A.Tm.map (A.wk σ p).op (A.generic p) := by
  apply A.total_ext
  · change P.map (U.disp (A.code (P.map σ.op p))).op (P.map σ.op p) =
      P.map (A.wk σ p).op (P.map (U.disp (A.code p)).op p)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, wk, U.substWk_disp]
  · exact (U.substWk_var σ _ _ (A.naturality σ p).symm).symm

theorem generic_sec (p : P.obj (op Γ)) (a : A.Term p) :
    (⟨p, a⟩ : A.Tm.obj (op Γ)) = A.Tm.map (U.sec _ a.val a.property).op (A.generic p) := by
  apply A.total_ext
  · change p = P.map (U.sec _ a.val a.property).op (P.map (U.disp (A.code p)).op p)
    rw [← Functor.map_comp_apply, ← op_comp, U.sec_disp, op_id, P.map_id]
    rfl
  · exact (U.sec_var _ _ a.property).symm

theorem code_generic_reindex (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) :
    B.code (A.generic (P.map σ.op p)) = A.wk σ p ≫ B.code (A.generic p) := by
  rw [A.generic_reindex, B.naturality]

theorem code_sec (p : P.obj (op Γ)) (a : A.Term p) :
    B.code ⟨p, a⟩ = U.sec _ a.val a.property ≫ B.code (A.generic p) := by
  rw [A.generic_sec p a, B.naturality]

section Sum
variable (S : U.PolymorphicSigma V W)

/-- The family of Σ-types of `B` over `A`: its code at a parameter `p` is the Σ-type, formed by
`S`, of the code of `B` at the generic term of `A` at `p`. -/
def sigma : Family W P where
  code p := S.Sig (B.code (A.generic p))
  naturality σ p := by
    rw [A.code_generic_reindex B σ p]
    exact S.Sig_comp σ _ (A.naturality σ p).symm _

theorem fibre_ext (p : P.obj (op Γ))
    {x y : Σ a : A.Term p, B.Term ⟨p, a⟩}
    (ea : x.1.val = y.1.val) (eb : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have e : a = c := Subtype.ext ea
  subst c
  exact congrArg (Sigma.mk a) (Subtype.ext eb)

/-- Terms of the Σ-type at `p` correspond to pairs of a term `a` of `A` at `p` and a term of `B` at
the parameter `(p, a)`, by the projections and the pairing of `S`. -/
def sigmaEquiv (p : P.obj (op Γ)) :
    (A.sigma B S).Term p ≃ Σ a : A.Term p, B.Term ⟨p, a⟩ where
  toFun s :=
    let a : A.Term p :=
      ⟨S.fst (B.code (A.generic p)) s.val s.property, S.fst_tp ..⟩
    ⟨a, ⟨S.snd (B.code (A.generic p)) s.val s.property,
      (S.snd_tp _ _ _).trans (A.code_sec B p a).symm⟩⟩
  invFun z :=
    ⟨S.pair (B.code (A.generic p)) z.1.val z.1.property z.2.val
      (z.2.property.trans (A.code_sec B p z.1)), S.pair_tp ..⟩
  left_inv _ := Subtype.ext (S.pair_fst_snd _ _ _)
  right_inv _ := A.fibre_ext B p (S.fst_pair ..) (S.snd_pair ..)

theorem sigmaEquiv_fst_reindex (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) (t : (A.sigma B S).Term p) :
    (A.sigmaEquiv B S (P.map σ.op p) ((A.sigma B S).reindex σ t)).1.val =
      σ ≫ (A.sigmaEquiv B S p t).1.val := by
  change S.fst (B.code (A.generic (P.map σ.op p))) (σ ≫ t.val)
      ((A.sigma B S).reindex σ t).property =
    σ ≫ S.fst (B.code (A.generic p)) t.val t.property
  rw! [A.code_generic_reindex B σ p]
  exact S.fst_comp σ (A.naturality σ p).symm t.val t.property

theorem sigmaEquiv_snd_reindex (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) (t : (A.sigma B S).Term p) :
    (A.sigmaEquiv B S (P.map σ.op p) ((A.sigma B S).reindex σ t)).2.val =
      σ ≫ (A.sigmaEquiv B S p t).2.val := by
  change S.snd (B.code (A.generic (P.map σ.op p))) (σ ≫ t.val)
      ((A.sigma B S).reindex σ t).property =
    σ ≫ S.snd (B.code (A.generic p)) t.val t.property
  rw! [A.code_generic_reindex B σ p]
  exact S.snd_comp σ (A.naturality σ p).symm t.val t.property

theorem sigmaEquiv_reindex (σ : Δ ⟶ Γ) (p : P.obj (op Γ)) (t : (A.sigma B S).Term p) :
    A.sigmaEquiv B S (P.map σ.op p) ((A.sigma B S).reindex σ t) =
      ⟨A.reindex σ (A.sigmaEquiv B S p t).1,
       B.reindex σ (p := ⟨p, (A.sigmaEquiv B S p t).1⟩) (A.sigmaEquiv B S p t).2⟩ :=
  A.fibre_ext B _ (A.sigmaEquiv_fst_reindex B S σ p t) (A.sigmaEquiv_snd_reindex B S σ p t)

end Sum
end SimplicialHoTT.Family
