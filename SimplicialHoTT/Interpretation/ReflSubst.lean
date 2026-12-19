/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.ReflBranch

/-!
# Substitution of the reflexivity branch at an arbitrary code

The proof `Operations.identityProof A` that the identity function of a type `A` is an equivalence
(`IdentityEquivalence`) is natural in `A`. For a substitution `σ`, the identity function, the
term `λ x, refl x` of its section law (`Operations.lawRefl`) and `identityProof` at `A`,
reindexed along `σ`, are those at `σ ≫ A` (`identityTerm_subst`, `lawRefl_subst`,
`identityProof_subst`). In particular, the proof at a type `A`, a map from a Kan complex to the
codes, is the proof at the generic code, the identity of the Kan complex of codes, reindexed along
`A` (`identityProof_generic`). The reflexivity branch of the second identity elimination in
`Identity.toEquiv₀₀` has this generic form (`FrontJ.transportProof_eq`); `PathEvaluation`
rewrites it with `identityProof_generic` to evaluate it at the source code of a path. Naturality
of the nested pairs in `identityProof` follows from `Family.pair_subst`: a pair of a Σ-family is
reindexed componentwise.

## Main results

* `Family.pair_subst`: reindexing a pair of a Σ-family reindexes both components.
* `Operations.identityTerm_subst`, `Operations.lawRefl_subst`, `Operations.identityProof_subst`:
  naturality of the identity function, of `λ x, refl x` and of `identityProof`.
* `Operations.identityProof_generic`: `identityProof A` is the generic proof reindexed along `A`.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe u v

namespace Family
variable {C : Type u} [Category.{v} C] {U V W : UnstructuredUniverse C}
  {P : Cᵒᵖ ⥤ Type v} (A : Family U P) (B : Family V A.Tm)
  (S : U.PolymorphicSigma V W) {Γ Δ : C}

/-- The two components determine a dependent pair after reindexing: reindexing the pair `⟨x, y⟩`
of the Σ-family `A.sigma B S` along `σ` gives the pair `⟨x', y'⟩` of any two terms over the
reindexed parameter that agree with the reindexed components. -/
theorem pair_subst (σ : Δ ⟶ Γ) {p : P.obj (op Γ)} {q : P.obj (op Δ)} (hp : P.map σ.op p = q)
    (x : A.Term p) (x' : A.Term q) (y : B.Term ⟨p, x⟩) (y' : B.Term ⟨q, x'⟩)
    (hx : σ ≫ x.val = x'.val) (hy : σ ≫ y.val = y'.val) :
    σ ≫ ((A.sigmaEquiv B S p).symm ⟨x, y⟩).val = ((A.sigmaEquiv B S q).symm ⟨x', y'⟩).val := by
  subst q
  let r := (A.sigmaEquiv B S p).symm ⟨x, y⟩
  suffices h : (A.sigma B S).reindex σ (p := p) r =
      (A.sigmaEquiv B S _).symm ⟨x', y'⟩ from congrArg Subtype.val h
  apply (A.sigmaEquiv B S _).injective
  refine (A.sigmaEquiv_reindex B S σ p r).trans ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact A.fibre_ext B _ hx hy

end Family

namespace Operations
variable (M : Operations.{v}) {Γ Δ : Kan.{v}} (A : M.Ty Γ) (σ : Δ ⟶ Γ)

/-- Reindexed along `σ`, the identity function of `A` is the identity function of `σ ≫ A`. -/
theorem identityTerm_subst :
    σ ≫ (M.identityTerm A).val = (M.identityTerm (σ ≫ A)).val := by
  rw [M.identityTerm_lam, M.identityTerm_lam, ← M.pi.lam_comp σ rfl]
  congr 1
  · rw [substWk_disp_assoc]
  · exact M.U.substWk_var σ A _ rfl

/-- Reindexed along `σ`, the term `λ x, refl x` of the section law of the identity function of
`A` is the corresponding term for `σ ≫ A`. -/
theorem lawRefl_subst :
    σ ≫ (M.lawRefl A).val = (M.lawRefl (σ ≫ A)).val := by
  have hr : M.U.substWk σ A ≫ M.D.idIntro.refl (M.U.var A) rfl =
      M.D.idIntro.refl (M.U.var (σ ≫ A)) rfl := by
    rw [← M.D.idIntro.refl_comp]
    congr 1
    · rw [substWk_var]
    · exact M.U.substWk_var σ A _ rfl
  rw [M.lawRefl_val, M.lawRefl_val, ← M.pi.lam_comp σ rfl]
  congr 1
  rw [← Category.assoc, hr]

/-- Reindexed along `σ`, the proof that the identity function of `A` is an equivalence is the
corresponding proof for `σ ≫ A`. -/
theorem identityProof_subst :
    σ ≫ (M.identityProof A).val = (M.identityProof (σ ≫ A)).val := by
  let i := M.identityTerm A
  let j := M.identityTerm (σ ≫ A)
  let r := M.lawRefl A
  let s := M.lawRefl (σ ≫ A)
  let x : M.forward.Tm.obj (op Γ) := ⟨(A, A), i⟩
  let x' : M.forward.Tm.obj (op Δ) := ⟨(σ ≫ A, σ ≫ A), j⟩
  let y : M.inverse₁.Tm.obj (op Γ) := ⟨x, i⟩
  let y' : M.inverse₁.Tm.obj (op Δ) := ⟨x', j⟩
  let z : M.inverse₂.Tm.obj (op Γ) := ⟨y, i⟩
  let z' : M.inverse₂.Tm.obj (op Δ) := ⟨y', j⟩
  let u := (M.leftLaw.sigmaEquiv (M.rightLaw.pull M.leftLaw.proj) M.sigma z).symm ⟨r, r⟩
  let u' := (M.leftLaw.sigmaEquiv (M.rightLaw.pull M.leftLaw.proj) M.sigma z').symm ⟨s, s⟩
  let w := (M.inverse₂.sigmaEquiv M.laws M.sigma y).symm ⟨i, u⟩
  let w' := (M.inverse₂.sigmaEquiv M.laws M.sigma y').symm ⟨j, u'⟩
  have hi := M.identityTerm_subst A σ
  have hr := M.lawRefl_subst A σ
  have hx : M.forward.Tm.map σ.op x = x' := M.forward.total_ext rfl hi
  have hy : M.inverse₁.Tm.map σ.op y = y' := M.inverse₁.total_ext hx hi
  have hz : M.inverse₂.Tm.map σ.op z = z' := M.inverse₂.total_ext hy hi
  refine M.inverse₁.pair_subst M.secondInverse M.sigma σ hx i j w w' hi ?_
  refine M.inverse₂.pair_subst M.laws M.sigma σ hy i j u u' hi ?_
  exact M.leftLaw.pair_subst (M.rightLaw.pull M.leftLaw.proj) M.sigma σ hz r s r s hr hr

/-- The proof that the identity function of `A` is an equivalence is the generic proof, at the
identity of the Kan complex of codes, reindexed along `A`. -/
theorem identityProof_generic :
    A ≫ (M.identityProof (𝟙 M.U.Ty)).val = (M.identityProof A).val := by
  rw [M.identityProof_subst, Category.comp_id]

end Operations
end SimplicialHoTT
