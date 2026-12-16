import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Labelled families in simplicial sets

A fibre is a subset of a fixed type of labels. Restriction acts on the support and
fixes all unused labels. This convention makes the action determined by its values
on the support, even when the fibre is empty.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

/-- Ordinary degreewise smallness, with no chosen presentation of the fibres. -/
def SmallMap (κ : Cardinal.{u}) {X B : SSet.{u}} (p : X ⟶ B) : Prop :=
  ∀ n (b : B.obj n), Cardinal.mk {x : X.obj n // p.app n x = b} < κ

@[ext] structure Family (B : SSet.{u}) (L : Type u) where
  supp : ∀ n, B.obj n → Set L
  act : ∀ {n m}, (n ⟶ m) → B.obj n → L → L
  mem : ∀ {n m} (i : n ⟶ m) (b : B.obj n) (l : L), l ∈ supp n b →
    act i b l ∈ supp m (B.map i b)
  off : ∀ {n m} (i : n ⟶ m) (b : B.obj n) (l : L), l ∉ supp n b → act i b l = l
  id : ∀ {n} (b : B.obj n) (l : L), l ∈ supp n b → act (𝟙 n) b l = l
  comp : ∀ {n m k} (i : n ⟶ m) (j : m ⟶ k) (b : B.obj n) (l : L), l ∈ supp n b →
    act (i ≫ j) b l = act j (B.map i b) (act i b l)

namespace Family
variable {X A B : SSet.{u}} {L : Type u} (F : Family B L)

def Small (κ : Cardinal.{u}) : Prop := ∀ n b, Cardinal.mk (F.supp n b) < κ

def total : SSet.{u} where
  obj n := {z : B.obj n × L // z.2 ∈ F.supp n z.1}
  map i := ↾fun z => ⟨(B.map i z.1.1, F.act i z.1.1 z.1.2), F.mem i _ _ z.2⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · simp
    · exact F.id _ _ z.2
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact B.map_comp_apply i j _
    · exact F.comp i j _ _ z.2

def proj : F.total ⟶ B where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

def reindex (f : A ⟶ B) : Family A L where
  supp n a := F.supp n (f.app n a)
  act i a := F.act i (f.app _ a)
  mem i a l h := by
    rw [NatTrans.naturality_apply]
    exact F.mem i _ l h
  off i a l h := F.off i _ l h
  id a l h := F.id _ l h
  comp i j a l h := by
    rw [NatTrans.naturality_apply]
    exact F.comp i j _ l h

@[simp] theorem reindex_id : F.reindex (𝟙 B) = F := rfl

theorem reindex_comp (f : A ⟶ B) (g : X ⟶ A) :
    (F.reindex f).reindex g = F.reindex (g ≫ f) := rfl

def comparison (f : A ⟶ B) : (F.reindex f).total ⟶ F.total where
  app n := ↾fun z => ⟨(f.app n z.1.1, z.1.2), z.2⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact f.naturality_apply i _
    · rfl

end Family
end SimplicialHoTT.Labelled
