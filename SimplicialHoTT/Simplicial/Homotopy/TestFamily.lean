import SimplicialHoTT.Simplicial.Homotopy.Whitehead

/-!
# Testing a simplicial map on a change of base

Use a concrete pullback to keep both the parameter and the simplex of the
original family visible. Restriction of a witness only changes its parameter.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
universe u
variable {B X Y T S R : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}


namespace TestFamily

def obj (p : X ⟶ B) (a : T ⟶ B) : SSet.{u} where
  obj n := {z : T.obj n × X.obj n // a.app n z.1 = p.app n z.2}
  map i := ↾fun z => ⟨(T.map i z.1.1, X.map i z.1.2), by
    dsimp
    rw [a.naturality_apply, p.naturality_apply, z.2]⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext <;> simp
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact T.map_comp_apply _ _ _
    · exact X.map_comp_apply _ _ _

def orig (p : X ⟶ B) (a : T ⟶ B) : obj p a ⟶ X where
  app _ := ↾fun z => z.1.2
  naturality _ _ _ := rfl

def proj (p : X ⟶ B) (a : T ⟶ B) : obj p a ⟶ T where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

theorem square (p : X ⟶ B) (a : T ⟶ B) : IsPullback (orig p a) (proj p a) p a := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Types.isPullback_iff ..).mpr ⟨by apply ConcreteCategory.hom_ext; intro z; exact z.2.symm, ?_, ?_⟩
  · rintro x y ⟨h, e⟩
    apply Subtype.ext
    apply Prod.ext
    · exact e
    · exact h
  · intro x t e
    exact ⟨⟨(t,x),e.symm⟩,rfl,rfl⟩

instance instFibrationSSetProj (p : X ⟶ B) [Fibration p] (a : T ⟶ B) : Fibration (proj p a) :=
  (fibration_iff _).mpr ((fibrations SSet).of_isPullback (square p a) (mem_fibrations _))

def restrict (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) : obj p (i ≫ a) ⟶ obj p a where
  app n := ↾fun z => ⟨(i.app n z.1.1, z.1.2),z.2⟩
  naturality n m j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact i.naturality_apply _ _
    · rfl

@[reassoc (attr := simp)] theorem restrict_orig (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    restrict p a i ≫ orig p a = orig p (i ≫ a) := rfl

@[reassoc (attr := simp)] theorem restrict_proj (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    restrict p a i ≫ proj p a = proj p (i ≫ a) ≫ i := rfl

theorem restrict_square (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) :
    IsPullback (restrict p a i) (proj p (i ≫ a)) (proj p a) i :=
  IsPullback.of_right (square p (i ≫ a)) (restrict_proj p a i) (square p a)

instance instMonoSSetRestrict (p : X ⟶ B) (a : T ⟶ B) (i : S ⟶ T) [Mono i] :
    Mono (restrict p a i) :=
  (restrict_square p a i).flip.mono_snd_of_mono

def map (w : f ≫ q = p) (a : T ⟶ B) : obj p a ⟶ obj q a where
  app n := ↾fun z => ⟨(z.1.1, f.app n z.1.2),
    z.2.trans (congrArg (fun g : X ⟶ B => g.app n z.1.2) w.symm)⟩
  naturality n m j := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact f.naturality_apply _ _

@[reassoc (attr := simp)] theorem map_orig (w : f ≫ q = p) (a : T ⟶ B) :
    map w a ≫ orig q a = orig p a ≫ f := rfl

@[reassoc (attr := simp)] theorem map_proj (w : f ≫ q = p) (a : T ⟶ B) :
    map w a ≫ proj q a = proj p a := rfl

theorem map_square (w : f ≫ q = p) (a : T ⟶ B) :
    IsPullback (orig p a) (map w a) f (orig q a) := by
  apply IsPullback.of_bot _ (map_orig w a).symm (square q a)
  rw [w]
  exact square _ _

theorem restrict_map_square (w : f ≫ q = p) (a : T ⟶ B) (i : S ⟶ T) :
    IsPullback (restrict p a i) (map w (i ≫ a)) (map w a) (restrict q a i) := by
  exact IsPullback.of_bot (restrict_square p a i) rfl (restrict_square q a i)

end TestFamily
end SimplicialHoTT.Labelled
