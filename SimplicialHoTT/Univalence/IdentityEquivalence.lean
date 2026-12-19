/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.EquivalenceCode
import SimplicialHoTT.Univalence.JTransport
import SimplicialHoTT.Simplicial.Homotopy.BiInverse

/-!
# The reflexivity branch of `Identity.toEquiv₀₀`

In HoTTLean's `test/hott0.lean`, `isEquiv₀₀_transport₀` is defined by path induction; its case
for reflexivity proves that the identity function is an equivalence.
Use two copies of the identity function and two lambda abstractions of
reflexivity. Decode all of them, including the actual interval maps: they are the identity maps
and the constant homotopies.

## Main definitions

* `Operations.identityProof`: the proof that the identity function is an equivalence.
* `Operations.identityPair`: the identity function paired with `identityProof`.

## Main results

* `Operations.identityTerm_lam`: the identity term is the λ-abstraction of the variable.
* `Operations.read_identityProof`, `Operations.read_identityPair`: both decode to the identity
  maps with constant homotopies.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v
variable (M : Operations.{v}) {Γ : Kan.{v}} (A : M.Ty Γ)

theorem identityTerm_lam :
    (M.identityTerm A).val = M.pi.lam (M.U.disp A ≫ A) (M.U.var A) (M.U.var_tp A) := by
  change M.pi.lam _ _ _ = _
  congr 1

lemma twice_identity :
    (M.composite A A (M.identityTerm A) (M.identityTerm A)).val = 𝟙 (M.X A) := by
  dsimp only [composite]
  rw [M.read_identity, Category.id_comp]

/-- The proof that the identity function of `A` is an equivalence, as a term of the interpreted
`isEquiv₀₀`: both inverses are the identity function and both section laws are `λ a. refl a`. -/
def identityProof : M.Tm (M.isEquivCode A A (M.identityTerm A)) :=
  let i := M.identityTerm A
  let r := M.sectionRefl A (M.composite A A i i) (M.twice_identity A)
  (M.unpack A A i).symm ⟨i, i, r, r⟩

/-- The identity function of `A` paired with `identityProof`, as a term of the interpreted type
`Σ f, isEquiv₀₀ f` of equivalences from `A` to `A`. -/
def identityPair : M.Tm (M.equivCode A A) :=
  (M.split A A).symm ⟨M.identityTerm A, M.identityProof A⟩

theorem read_identityProof :
    M.readIsEquiv A A (M.identityTerm A) (M.identityProof A) =
      identityData (M.p A) _ (M.read_identity A) := by
  unfold readIsEquiv identityProof
  dsimp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  apply Labelled.BiInverse.ext
  · exact M.read_identity A
  · exact M.read_identity A
  · exact M.readSection_refl A _ (M.twice_identity A)
  · exact M.readSection_refl A _ (M.twice_identity A)

private lemma identityData_eq (f : M.X A ⟶ M.X A) (h : f = 𝟙 _) :
    (⟨f, identityData (M.p A) f h⟩ :
      Σ g : M.X A ⟶ M.X A, Labelled.BiInverse (M.p A) (M.p A) g) =
      ⟨𝟙 _, identityData (M.p A) (𝟙 _) rfl⟩ := by
  subst f
  rfl

theorem read_identityPair : M.readEquiv A A (M.identityPair A) =
    ⟨𝟙 _, identityData (M.p A) (𝟙 _) rfl⟩ := by
  rw [identityPair, M.readEquiv_pair, M.read_identityProof]
  exact identityData_eq M A _ (M.read_identity A)

end SimplicialHoTT.Operations
