import SimplicialHoTT.Univalence.FunctionPairs
import SimplicialHoTT.Univalence.SimplicialSections

/-!
# The interpretation of isEquiv₀₀

Preserve the binder order in HoTTLean's test/hott0.lean. The second
section law uses the second inverse and has the opposite composite.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : Operations.{v}) {Γ Δ : Kan.{v}} (A B : M.Ty Γ)

def leftLaw : Family M.U M.inverse₂.Tm where
  code z := M.sectionCode z.1.1.1.1 (M.composite _ _ z.1.1.2 z.1.2)
  naturality σ z := M.sectionCode_subst _ _ σ _
    (M.composite_subst _ _ σ z.1.1.2 z.1.2
      (M.forward.reindex σ z.1.1.2) (M.inverse₁.reindex σ z.1.2) rfl rfl)

def rightLaw : Family M.U M.inverse₂.Tm where
  code z := M.sectionCode z.1.1.1.2 (M.composite _ _ z.2 z.1.1.2)
  naturality σ z := M.sectionCode_subst _ _ σ _
    (M.composite_subst _ _ σ z.2 z.1.1.2
      (M.inverse₂.reindex σ z.2) (M.forward.reindex σ z.1.1.2) rfl rfl)

def laws := M.leftLaw.sigma (M.rightLaw.pull M.leftLaw.proj) M.sigma
def secondInverse := M.inverse₂.sigma M.laws M.sigma
def isEquiv := M.inverse₁.sigma M.secondInverse M.sigma
def equivFamily := M.forward.sigma M.isEquiv M.sigma

abbrev isEquivCode (f : M.Tm (M.arr A B)) := M.isEquiv.code ⟨(A,B), f⟩
abbrev equivCode := M.equivFamily.code (A,B)

variable (f : M.Tm (M.arr A B))

/-- The four fields of isEquiv₀₀ before decoding the two functions and two proofs. -/
abbrev Fields :=
  Σ g : M.Tm (M.arr B A), Σ h : M.Tm (M.arr B A),
    Σ _ : M.Tm (M.sectionCode A (M.composite A B f g)),
      M.Tm (M.sectionCode B (M.composite B A h f))

def unpack : M.Tm (M.isEquivCode A B f) ≃ M.Fields A B f :=
  (M.inverse₁.sigmaEquiv M.secondInverse M.sigma ⟨(A,B),f⟩).trans
    (Equiv.sigmaCongrRight fun g =>
      (M.inverse₂.sigmaEquiv M.laws M.sigma ⟨⟨(A,B),f⟩,g⟩).trans
        (Equiv.sigmaCongrRight fun h =>
          M.leftLaw.sigmaEquiv (M.rightLaw.pull M.leftLaw.proj) M.sigma
            ⟨⟨⟨(A,B),f⟩,g⟩,h⟩))

def split : M.Tm (M.equivCode A B) ≃
    Σ t : M.Tm (M.arr A B), M.Tm (M.isEquivCode A B t) :=
  M.forward.sigmaEquiv M.isEquiv M.sigma (A,B)

open SimplicialHoTT.Labelled (SliceHomotopy BiInverse)

def biData (F : M.Map A B) :
    (Σ G : M.Map B A, Σ H : M.Map B A,
      Σ _ : SliceHomotopy (M.p A) (M.p A) (F.val ≫ G.val) (𝟙 _),
        SliceHomotopy (M.p B) (M.p B) (H.val ≫ F.val) (𝟙 _)) ≃
      BiInverse (M.p A) (M.p B) F.val where
  toFun z := ⟨F.property, z.1.val, z.1.property, z.2.2.1, z.2.1.val, z.2.1.property, z.2.2.2⟩
  invFun w := ⟨⟨w.leftInv,w.leftInv_over⟩,⟨w.rightInv,w.rightInv_over⟩,w.left,w.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

def readFields : M.Fields A B f ≃ BiInverse (M.p A) (M.p B) (M.readMap A B f).val :=
  Equiv.trans (Equiv.sigmaCongr (M.readMap B A) fun g =>
    Equiv.sigmaCongr (M.readMap B A) fun h =>
      Equiv.sigmaCongr (M.readSection A (M.composite A B f g)) fun _ =>
        M.readSection B (M.composite B A h f)) (M.biData A B (M.readMap A B f))


def readIsEquiv : M.Tm (M.isEquivCode A B f) ≃
    BiInverse (M.p A) (M.p B) (M.readMap A B f).val :=
  (M.unpack A B f).trans (M.readFields A B f)

def includeOver :
    (Σ F : M.Map A B, BiInverse (M.p A) (M.p B) F.val) ≃
    Σ F : M.X A ⟶ M.X B, BiInverse (M.p A) (M.p B) F where
  toFun z := ⟨z.1.val,z.2⟩
  invFun z := ⟨⟨z.1,z.2.over⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def readEquiv : M.Tm (M.equivCode A B) ≃
    Σ F : M.X A ⟶ M.X B, BiInverse (M.p A) (M.p B) F :=
  (M.split A B).trans ((Equiv.sigmaCongr (M.readMap A B)
    (M.readIsEquiv A B)).trans (M.includeOver A B))

theorem readEquiv_pair (w : M.Tm (M.isEquivCode A B f)) :
    M.readEquiv A B ((M.split A B).symm ⟨f,w⟩) =
      ⟨(M.readMap A B f).val, M.readIsEquiv A B f w⟩ := by
  unfold readEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem equivCode_subst (σ : Δ ⟶ Γ) :
    M.equivCode (σ ≫ A) (σ ≫ B) = σ ≫ M.equivCode A B :=
  M.equivFamily.naturality σ (A,B)

end SimplicialHoTT.Operations
