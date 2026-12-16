import SimplicialHoTT.Univalence.FamilyFormers
import SimplicialHoTT.Univalence.MixedSections

/-!
# HoTTLean's mixed-level bi-inverse type

For f : A → B with A in the higher and B in the lower universe, the
final section law still lives in the lower universe. Use the heterogeneous
Σ only at this innermost binder. Both choices of inverse are retained.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

structure Levels where
  κ : Cardinal.{v}
  μ : Cardinal.{v}
  hκ : κ.IsInaccessible
  hμ : μ.IsInaccessible
  le : κ ≤ μ
  low : Classifier κ
  high : Classifier μ

namespace Levels
variable (L : Levels.{v}) {Γ Δ : Kan.{v}}

abbrev down := L.high.pi L.low L.high L.hμ le_rfl L.le
abbrev up := L.low.pi L.high L.high L.hμ L.le le_rfl
abbrev mixed := L.high.sigma L.low L.high L.hμ le_rfl L.le
abbrev same := L.high.sigma L.high L.high L.hμ le_rfl le_rfl

def pairs : Kan.{v}ᵒᵖ ⥤ Type v where
  obj Γ := L.high.Ty Γ.unop × L.low.Ty Γ.unop
  map σ := ↾fun ab => (σ.unop ≫ ab.1, σ.unop ≫ ab.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.id_comp _) (Category.id_comp _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.assoc ..) (Category.assoc ..)

def forward : Family L.high.model L.pairs where
  code ab := L.high.arr L.low L.down ab.1 ab.2
  naturality σ _ := L.high.arr_subst L.low L.down _ _ σ

def inverse₁ : Family L.high.model L.forward.Tm where
  code x := L.low.arr L.high L.up x.1.2 x.1.1
  naturality σ _ := L.low.arr_subst L.high L.up _ _ σ

def inverse₂ := L.inverse₁.pull L.inverse₁.proj

end Levels

namespace Classifier
open Model.UnstructuredUniverse
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
    (P : PolymorphicPi D.model F.model G.model) (Q : PolymorphicPi F.model D.model G.model)
    {Γ Δ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ)

def composite (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A)) : D.Map D A A :=
  ⟨(D.readMap F P A B f).val ≫ (F.readMap D Q B A g).val, by
    rw [Category.assoc, (F.readMap D Q B A g).property, (D.readMap F P A B f).property]⟩

lemma composite_subst (σ : Δ ⟶ Γ)
    (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A))
    (f' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (g' : G.Tm (F.arr D Q (σ ≫ B) (σ ≫ A)))
    (hf : f'.val = σ ≫ f.val) (hg : g'.val = σ ≫ g.val) :
    (D.composite F P Q _ _ f' g').val ≫ D.wk A σ =
      D.wk A σ ≫ (D.composite F P Q A B f g).val := by
  dsimp only [composite]
  rw [Category.assoc, F.readMap_subst D Q B A σ g g' hg, ← Category.assoc,
    D.readMap_subst F P A B σ f f' hf, Category.assoc]

end Classifier

namespace Levels
variable (L : Levels.{v}) {Γ Δ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

def leftLaw : Family L.high.model L.inverse₂.Tm where
  code z := L.high.sectionCode L.hμ z.1.1.1.1
    (L.high.composite L.low L.down L.up _ _ z.1.1.2 z.1.2)
  naturality σ z := L.high.sectionCode_subst L.hμ _ _ σ _
    (L.high.composite_subst L.low L.down L.up _ _ σ z.1.1.2 z.1.2
      (L.forward.reindex σ z.1.1.2) (L.inverse₁.reindex σ z.1.2) rfl rfl)

def rightLaw : Family L.low.model L.inverse₂.Tm where
  code z := L.low.sectionCode L.hκ z.1.1.1.2
    (L.low.composite L.high L.up L.down _ _ z.2 z.1.1.2)
  naturality σ z := L.low.sectionCode_subst L.hκ _ _ σ _
    (L.low.composite_subst L.high L.up L.down _ _ σ z.2 z.1.1.2
      (L.inverse₂.reindex σ z.2) (L.forward.reindex σ z.1.1.2) rfl rfl)

def laws := L.leftLaw.sigma (L.rightLaw.pull L.leftLaw.proj) L.mixed
def secondInverse := L.inverse₂.sigma L.laws L.same
def isEquiv := L.inverse₁.sigma L.secondInverse L.same

abbrev arrow := L.high.arr L.low L.down A B
abbrev back := L.low.arr L.high L.up B A
abbrev read := L.high.readMap L.low L.down A B
abbrev readBack := L.low.readMap L.high L.up B A

variable (f : L.high.Tm (L.arrow A B))

abbrev isEquivCode := L.isEquiv.code ⟨(A,B), f⟩

abbrev Fields :=
  Σ g : L.high.Tm (L.back A B), Σ h : L.high.Tm (L.back A B),
    Σ _ : L.high.Tm (L.high.sectionCode L.hμ A (L.high.composite L.low L.down L.up A B f g)),
      L.low.Tm (L.low.sectionCode L.hκ B (L.low.composite L.high L.up L.down B A h f))

def unpack : L.high.Tm (L.isEquivCode A B f) ≃ L.Fields A B f :=
  (L.inverse₁.sigmaEquiv L.secondInverse L.same ⟨(A,B),f⟩).trans
    (Equiv.sigmaCongrRight fun g =>
      (L.inverse₂.sigmaEquiv L.laws L.same ⟨⟨(A,B),f⟩,g⟩).trans
        (Equiv.sigmaCongrRight fun h =>
          L.leftLaw.sigmaEquiv (L.rightLaw.pull L.leftLaw.proj) L.mixed ⟨⟨⟨(A,B),f⟩,g⟩,h⟩))

open SimplicialHoTT.Labelled (SliceHomotopy BiInverse)

def biData (m : L.high.Map L.low A B) :
    (Σ g : L.low.Map L.high B A, Σ h : L.low.Map L.high B A,
      Σ _ : SliceHomotopy (L.high.pairMap A) (L.high.pairMap A) (m.val ≫ g.val) (𝟙 _),
        SliceHomotopy (L.low.pairMap B) (L.low.pairMap B) (h.val ≫ m.val) (𝟙 _)) ≃
      BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val where
  toFun z := ⟨m.property, z.1.val, z.1.property, z.2.2.1, z.2.1.val, z.2.1.property, z.2.2.2⟩
  invFun w := ⟨⟨w.leftInv,w.leftInv_over⟩,⟨w.rightInv,w.rightInv_over⟩,w.left,w.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

def readFields : L.Fields A B f ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  Equiv.trans (Equiv.sigmaCongr (L.readBack A B) fun g =>
    Equiv.sigmaCongr (L.readBack A B) fun h =>
      Equiv.sigmaCongr (L.high.readSection L.hμ A
        (L.high.composite L.low L.down L.up A B f g)) fun _ =>
        L.low.readSection L.hκ B (L.low.composite L.high L.up L.down B A h f))
    (L.biData A B (L.read A B f))

/-- This is an equivalence of witness types, with no truncation. -/
def readIsEquiv : L.high.Tm (L.isEquivCode A B f) ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  (L.unpack A B f).trans (L.readFields A B f)

theorem isEquivCode_subst (σ : Δ ⟶ Γ) :
    L.isEquivCode (σ ≫ A) (σ ≫ B) (L.forward.reindex σ (p := (A,B)) f) =
      σ ≫ L.isEquivCode A B f :=
  L.isEquiv.naturality σ ⟨(A,B),f⟩

end Levels
end SimplicialHoTT
