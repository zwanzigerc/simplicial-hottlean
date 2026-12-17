import SimplicialHoTT.Univalence.CardinalClassifier

/-!
# Identity types and mixed-level J at cardinal cutoffs

A simplex of the endpoint fibre gives a map from a simplex times the
interval to E over the base. The source endpoint is fixed, so that map
already determines the original simplex.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet SimplicialHoTT.Labelled.RelativePath SimplicialHoTT.ClanPresentation
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Vertical

universe v
variable {κ : Cardinal.{v}} {E B : SSet.{v}} (p : E ⟶ B)

/-- The size bound for the two-endpoint map does not require fibrancy. -/
theorem endpoints_lt (hκ : κ.IsInaccessible) (hp : Labelled.SmallMap κ p) :
    Labelled.SmallMap κ (endpoints p) := by
  intro n y
  let b := (SSet.yonedaEquiv (X := pullback p p) (n := n.unop)).symm y
  let a := b ≫ pullback.fst p p
  let T := Over.mk (fst (SSet.stdSimplex.obj n.unop) Δ[1] ≫ a ≫ p)
  have ht : ∀ m, HasCardinalLT (T.left.obj m) κ := by
    intro m
    change HasCardinalLT ((SSet.stdSimplex.{v}.obj n.unop).obj m × (Δ[1] : SSet.{v}).obj m) κ
    exact hasCardinalLT_of_finite _ _ hκ.aleph0_lt.le
  have h := KanBelow.over hκ (T := T) (Q := Over.mk p) ht hp
  let ev := (SSet.yonedaEquiv (X := paths p) (n := n.unop)).symm
  have hs (x : {x // (endpoints p).app n x = y}) :
      ev x.val ≫ source p (𝟙 E) = a := by
    rw [← endpoints_fst, ← Category.assoc,
      show ev x.val ≫ endpoints p = _ from SSet.yonedaEquiv_symm_comp _ _, x.property]
  let c : {x // (endpoints p).app n x = y} → (T ⟶ Over.mk p) :=
    fun x => Over.homMk (ev x.val ▷ Δ[1] ≫ trace p (𝟙 E)) (by
      dsimp only [T, Over.mk_hom]
      rw [Category.assoc _ (trace p (𝟙 E)) p, trace_over, whiskerRight_fst_assoc, Category.id_comp,
        ← Category.assoc (ev x.val), hs x])
  refine (hasCardinalLT_iff_cardinal_mk_lt _ _).mp (h.of_injective c ?_)
  intro x z e
  apply Subtype.ext
  apply ev.injective
  apply Labelled.RelativePath.ext ((hs x).trans (hs z).symm)
  exact congrArg (fun g => g.left) e

end SimplicialHoTT.Vertical

open Model Model.UnstructuredUniverse

namespace SimplicialHoTT.Classifier

variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)

theorem small_endpoints (hκ : κ.IsInaccessible) : KanBelow κ (Vertical.endpoints D.p) := by
  have := D.small.1
  exact ⟨Vertical.endpoints_fibration D.p, Vertical.endpoints_lt D.p hκ D.small.2⟩

/-- Classify vertical paths once over the object of endpoint pairs. -/
def pathType (hκ : κ.IsInaccessible) : PathType cylinder D.ambient :=
  let sq := (D.classify _).mp (D.small_endpoints hκ)
  classifiedPath D.ambient sq.choose sq.choose_spec.choose sq.choose_spec.choose_spec

def liftTp : cylinder.Hurewicz D.ambient.tp := by
  letI : Fibration D.p := D.small.1
  exact cleavage D.p

instance instIsUniformSSetLiftTp : D.liftTp.IsUniform := by
  have : Fibration D.p := D.small.1
  exact cleavage_uniform D.p

instance instIsNormalSSetLiftTp : D.liftTp.IsNormal := by
  have : Fibration D.p := D.small.1
  exact cleavage_normal D.p

def idIntro (hκ : κ.IsInaccessible) : PolymorphicIdIntro D.model D.model :=
  D.closed.introOn (D.pathType hκ).polymorphicIdIntro

/-- Ambient J, shared by the strict model and recursion on paths of codes. -/
def ambientElim (hκ : κ.IsInaccessible) :
    PolymorphicIdElim (D.pathType hκ).polymorphicIdIntro F.ambient :=
  (D.pathType hκ).polymorphicIdElim D.liftTp F.ambient F.liftTp

/-- The motive can lie at a smaller or larger level. -/
def idElim (hκ : κ.IsInaccessible) : PolymorphicIdElim (D.idIntro hκ) F.model :=
  D.closed.elimOn F.closed (D.pathType hκ).polymorphicIdIntro
    (D.ambientElim F hκ)

end SimplicialHoTT.Classifier
