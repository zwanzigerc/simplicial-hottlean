import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen

/-!
# Discrete lifting operations for the two Kan–Quillen generating families

The enlarged set of generating cofibrations contains the horn indices
as a summand. Restricting the actual diagonals gives a functor over the
arrow category. Constructing algebraically free AWFSs is a further step.
-/

noncomputable section
open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.SimplicialLifts
universe u
variable {K H : Type} (G : K → Arrow SSet.{u})

theorem square {a p : Arrow SSet.{u}} (s : a ⟶ p) :
    CommSq s.left a.hom p.hom s.right := ⟨s.w⟩

/-- A choice of diagonal for every square against every indexed generator. -/
abbrev Choices (p : Arrow SSet.{u}) :=
  ∀ k, (s : G k ⟶ p) → (square s).LiftStruct

theorem choices_iff (p : Arrow SSet.{u}) :
    Nonempty (Choices G p) ↔ ∀ k, HasLiftingProperty (G k).hom p.hom := by
  constructor
  · rintro ⟨c⟩ k
    refine ⟨fun {a b} h => ?_⟩
    exact ⟨⟨c k (Arrow.homMk a b h.w)⟩⟩
  · intro h
    refine ⟨fun k s => ?_⟩
    have := h k
    exact ⟨(square s).lift, (square s).fac_left, (square s).fac_right⟩

structure Equipped where
  p : Arrow SSet.{u}
  lifts : Choices G p

namespace Equipped
variable {G}

def Preserves {X Y : Equipped G} (f : X.p ⟶ Y.p) : Prop :=
  ∀ k (s : G k ⟶ X.p), (X.lifts k s).l ≫ f.left = (Y.lifts k (s ≫ f)).l

instance instCategory : Category (Equipped G) where
  Hom X Y := { f : X.p ⟶ Y.p // Preserves (X := X) (Y := Y) f }
  id X := ⟨𝟙 X.p, fun k s => by
    rw [Arrow.id_left, Category.comp_id]
    exact congrArg (fun z => (X.lifts k z).l) (Category.comp_id s).symm⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun k s => by
    rw [Arrow.comp_left, ← Category.assoc, f.2, g.2]
    exact congrArg (fun z => (Z.lifts k z).l) (Category.assoc s f.val g.val)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

def forget (G : K → Arrow SSet.{u}) : Equipped G ⥤ Arrow SSet.{u} where
  obj X := X.p
  map f := f.val

def restrict (G : K → Arrow SSet.{u}) (i : H → K) : Equipped G ⥤ Equipped (G ∘ i) where
  obj X := ⟨X.p, fun h => X.lifts (i h)⟩
  map f := ⟨f.val, fun h s => f.property (i h) s⟩

theorem restrict_forget (G : K → Arrow SSet.{u}) (i : H → K) :
    restrict G i ⋙ forget (G ∘ i) = forget G := rfl

end Equipped

abbrev HornIndex := Σ n : ℕ, Fin (n + 2)

def horns : HornIndex → Arrow SSet.{u} :=
  fun ⟨n,i⟩ => Arrow.mk Λ[n+1,i].ι

def boundaries : ℕ → Arrow SSet.{u} :=
  fun n => Arrow.mk ∂Δ[n].ι

def enlarged : ℕ ⊕ HornIndex → Arrow SSet.{u} := Sum.elim boundaries horns

theorem horns_iff (p : Arrow SSet.{u}) :
    Nonempty (Choices horns p) ↔ Fibration p.hom := by
  rw [choices_iff, SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro h X Y j hj
    simp only [J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact h ⟨n,i⟩
  · intro h k
    rcases k with ⟨n,i⟩
    exact h _ (horn_ι_mem_J (n + 1) i)

theorem boundaries_iff (p : Arrow SSet.{u}) :
    Nonempty (Choices boundaries p) ↔ trivialFibrations SSet p.hom := by
  rw [choices_iff, trivialFibrations_eq_rlp_monomorphisms, SSet.rlp_monomorphisms]
  constructor
  · rintro h X Y j ⟨n⟩
    exact h n
  · intro h n
    exact h _ (boundary_ι_mem_I n)

theorem enlarged_iff (p : Arrow SSet.{u}) :
    Nonempty (Choices enlarged p) ↔ trivialFibrations SSet p.hom := by
  constructor
  · rintro ⟨c⟩
    exact (boundaries_iff p).mp ⟨fun n => c (.inl n)⟩
  · intro hp
    obtain ⟨b⟩ := (boundaries_iff p).mpr hp
    obtain ⟨h⟩ := (horns_iff p).mpr ((mem_trivialFibrations_iff _).mp hp).1
    exact ⟨fun k => by
      cases k with
      | inl n => exact b n
      | inr i => exact h i⟩

def restrictToHorns : Equipped enlarged.{u} ⥤ Equipped horns.{u} :=
  Equipped.restrict enlarged Sum.inr

theorem restrictToHorns_forget :
    restrictToHorns.{u} ⋙ Equipped.forget horns = Equipped.forget enlarged := rfl

theorem restrictToHorns_filler (X : Equipped enlarged.{u}) (k : HornIndex)
    (s : horns k ⟶ X.p) :
    ((restrictToHorns.obj X).lifts k s).l = (X.lifts (.inr k) s).l := rfl

#print axioms choices_iff
#print axioms Equipped.restrict_forget
#print axioms horns_iff
#print axioms boundaries_iff
#print axioms enlarged_iff
#print axioms restrictToHorns
#print axioms restrictToHorns_forget
#print axioms restrictToHorns_filler

end SimplicialHoTT.SimplicialLifts
