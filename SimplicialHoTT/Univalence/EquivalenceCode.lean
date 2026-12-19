/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.FunctionPairs
import SimplicialHoTT.Univalence.SimplicialSections

/-!
# The interpretation of `isEquiv₀₀`

In HoTTLean's `test/hott0.lean`, `isEquiv₀₀ f` is the iterated dependent sum
`Σ (g : B → A) (h : B → A) (_ : isSection₀₀ f g), isSection₀₀ h f`, where `isSection₀₀ f g` is
`∀ a, Identity (g (f a)) a`. This module interprets `isEquiv₀₀ f`, and the type
`Σ f, isEquiv₀₀ f` of equivalences, by nested dependent sums of families (`Family.sigma`) over
the parameters `(A, B)` of `Operations.pairs` and `(A, B, f)`, `(A, B, f, g)` and
`(A, B, f, g, h)` of the presheaves of terms of `Operations.forward`, `Operations.inverse₁` and
`Operations.inverse₂`. A term of the interpreted type of equivalences between `A` and `B` is the
same as a map of context extensions with bi-inverse data over the context
(`Operations.readEquiv`).

## Main definitions

* `Operations.isEquiv`, `Operations.equivFamily`: the families interpreting `isEquiv₀₀ f` and
  `Σ f, isEquiv₀₀ f`, with codes `Operations.isEquivCode` and `Operations.equivCode`.
* `Operations.readIsEquiv`: terms of `isEquiv₀₀ f` correspond to bi-inverse data for the map of
  context extensions decoded from `f`.
* `Operations.readEquiv`: terms of the type of equivalences correspond to maps of context
  extensions with bi-inverse data over the context.

## Main results

* `Operations.readEquiv_pair`: on a pair, `Operations.readEquiv` gives the decoded function and
  the decoded witness.
* `Operations.equivCode_subst`: the code of the type of equivalences is stable under
  substitution.

## Implementation notes

The nested sums preserve the binder order in HoTTLean's `test/hott0.lean`. The second section law
uses the second inverse and has the opposite composite.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v
variable (M : Operations.{v}) {Γ Δ : Kan.{v}} (A B : M.Ty Γ)

/-- The family of first section laws `isSection₀₀ f g`, that is `∀ a, Identity (g (f a)) a`,
over the parameters `(A, B, f, g, h)`. -/
def leftLaw : Family M.U M.inverse₂.Tm where
  code z := M.sectionCode z.1.1.1.1 (M.composite _ _ z.1.1.2 z.1.2)
  naturality σ z := M.sectionCode_subst _ _ σ _
    (M.composite_subst _ _ σ z.1.1.2 z.1.2
      (M.forward.reindex σ z.1.1.2) (M.inverse₁.reindex σ z.1.2) rfl rfl)

/-- The family of second section laws `isSection₀₀ h f`, that is `∀ b, Identity (f (h b)) b`,
over the parameters `(A, B, f, g, h)`. -/
def rightLaw : Family M.U M.inverse₂.Tm where
  code z := M.sectionCode z.1.1.1.2 (M.composite _ _ z.2 z.1.1.2)
  naturality σ z := M.sectionCode_subst _ _ σ _
    (M.composite_subst _ _ σ z.2 z.1.1.2
      (M.inverse₂.reindex σ z.2) (M.forward.reindex σ z.1.1.2) rfl rfl)

/-- The family of pairs of section laws `Σ (_ : isSection₀₀ f g), isSection₀₀ h f` over the
parameters `(A, B, f, g, h)`. -/
def laws := M.leftLaw.sigma (M.rightLaw.pull M.leftLaw.proj) M.sigma
/-- The family `Σ (h : B → A) (_ : isSection₀₀ f g), isSection₀₀ h f` over the parameters
`(A, B, f, g)`. -/
def secondInverse := M.inverse₂.sigma M.laws M.sigma
/-- The family interpreting `isEquiv₀₀ f` over the parameters `(A, B, f)`. -/
def isEquiv := M.inverse₁.sigma M.secondInverse M.sigma
/-- The family interpreting the type `Σ (f : A → B), isEquiv₀₀ f` of equivalences over pairs of
types `(A, B)`. -/
def equivFamily := M.forward.sigma M.isEquiv M.sigma

/-- The code of `isEquiv₀₀ f` for a term `f` of the function type `A → B`. -/
abbrev isEquivCode (f : M.Tm (M.arr A B)) := M.isEquiv.code ⟨(A, B), f⟩
/-- The code of the type `Σ (f : A → B), isEquiv₀₀ f` of equivalences between `A` and `B`. -/
abbrev equivCode := M.equivFamily.code (A, B)

variable (f : M.Tm (M.arr A B))

/-- The four fields of `isEquiv₀₀ f` before decoding the two functions and two proofs. -/
abbrev Fields :=
  Σ g : M.Tm (M.arr B A), Σ h : M.Tm (M.arr B A),
    Σ _ : M.Tm (M.sectionCode A (M.composite A B f g)),
      M.Tm (M.sectionCode B (M.composite B A h f))

/-- Terms of `isEquiv₀₀ f` correspond to their four fields: the two inverses and the two section
laws. -/
def unpack : M.Tm (M.isEquivCode A B f) ≃ M.Fields A B f :=
  (M.inverse₁.sigmaEquiv M.secondInverse M.sigma ⟨(A, B), f⟩).trans
    (Equiv.sigmaCongrRight fun g =>
      (M.inverse₂.sigmaEquiv M.laws M.sigma ⟨⟨(A, B), f⟩, g⟩).trans
        (Equiv.sigmaCongrRight fun h =>
          M.leftLaw.sigmaEquiv (M.rightLaw.pull M.leftLaw.proj) M.sigma
            ⟨⟨⟨(A, B), f⟩, g⟩, h⟩))

/-- Terms of the type of equivalences between `A` and `B` correspond to pairs of a term `t` of
`A → B` and a term of `isEquiv₀₀ t`. -/
def split : M.Tm (M.equivCode A B) ≃
    Σ t : M.Tm (M.arr A B), M.Tm (M.isEquivCode A B t) :=
  M.forward.sigmaEquiv M.isEquiv M.sigma (A, B)

open SimplicialHoTT.Labelled (SliceHomotopy BiInverse)

/-- For a map `F` of context extensions over the context, two maps `G` and `H` back over the
context with homotopies over the context from `F ≫ G` and from `H ≫ F` to the identities are the
same as bi-inverse data for `F`. -/
def biData (F : M.Map A B) :
    (Σ G : M.Map B A, Σ H : M.Map B A,
      Σ _ : SliceHomotopy (M.p A) (M.p A) (F.val ≫ G.val) (𝟙 _),
        SliceHomotopy (M.p B) (M.p B) (H.val ≫ F.val) (𝟙 _)) ≃
      BiInverse (M.p A) (M.p B) F.val where
  toFun z := ⟨F.property, z.1.val, z.1.property, z.2.2.1, z.2.1.val, z.2.1.property, z.2.2.2⟩
  invFun w := ⟨⟨w.leftInv, w.leftInv_over⟩, ⟨w.rightInv, w.rightInv_over⟩, w.left, w.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The decoding of the four fields of `isEquiv₀₀ f`: the two inverses as maps of context
extensions over the context, and the two section laws as homotopies over the context. Together
they are bi-inverse data for the map decoded from `f`. -/
def readFields : M.Fields A B f ≃ BiInverse (M.p A) (M.p B) (M.readMap A B f).val :=
  Equiv.trans (Equiv.sigmaCongr (M.readMap B A) fun g =>
    Equiv.sigmaCongr (M.readMap B A) fun h =>
      Equiv.sigmaCongr (M.readSection A (M.composite A B f g)) fun _ =>
        M.readSection B (M.composite B A h f)) (M.biData A B (M.readMap A B f))

/-- Terms of `isEquiv₀₀ f` correspond to bi-inverse data, over the context, for the map of
context extensions decoded from `f`. -/
def readIsEquiv : M.Tm (M.isEquivCode A B f) ≃
    BiInverse (M.p A) (M.p B) (M.readMap A B f).val :=
  (M.unpack A B f).trans (M.readFields A B f)

/-- Bi-inverse data contain the condition that the map lies over the context, so maps over the
context with bi-inverse data are the same as arbitrary maps `M.X A ⟶ M.X B` with bi-inverse
data. -/
def includeOver :
    (Σ F : M.Map A B, BiInverse (M.p A) (M.p B) F.val) ≃
    Σ F : M.X A ⟶ M.X B, BiInverse (M.p A) (M.p B) F where
  toFun z := ⟨z.1.val, z.2⟩
  invFun z := ⟨⟨z.1, z.2.over⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Terms of the type of equivalences between `A` and `B` correspond to maps of context
extensions `M.X A ⟶ M.X B` with bi-inverse data over the context. -/
def readEquiv : M.Tm (M.equivCode A B) ≃
    Σ F : M.X A ⟶ M.X B, BiInverse (M.p A) (M.p B) F :=
  (M.split A B).trans ((Equiv.sigmaCongr (M.readMap A B)
    (M.readIsEquiv A B)).trans (M.includeOver A B))

theorem readEquiv_pair (w : M.Tm (M.isEquivCode A B f)) :
    M.readEquiv A B ((M.split A B).symm ⟨f, w⟩) =
      ⟨(M.readMap A B f).val, M.readIsEquiv A B f w⟩ := by
  unfold readEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem equivCode_subst (σ : Δ ⟶ Γ) :
    M.equivCode (σ ≫ A) (σ ≫ B) = σ ≫ M.equivCode A B :=
  M.equivFamily.naturality σ (A, B)

end SimplicialHoTT.Operations
