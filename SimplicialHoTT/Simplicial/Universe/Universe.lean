import SimplicialHoTT.Simplicial.Universe.Pullback

/-!
# The universe of labelled small Kan fibrations

A code on a simplex is a family on that simplex. The universal family evaluates
each code at the identity. Strict restriction and Yoneda give literal decoding
equalities, with no transports in the simplicial identities.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

variable {B : SSet.{u}} (κ : Cardinal.{u}) (L : Type u)

abbrev Code (n : SimplexCategoryᵒᵖ) :=
  {F : Family (SSet.stdSimplex.obj n.unop) L // F.Small κ ∧ Fibration F.proj}

def universeSet : SSet.{u} where
  obj n := Code κ L n
  map i := ↾fun c => ⟨c.1.reindex (SSet.stdSimplex.map i.unop),
    fun n a => c.2.1 n _, c.1.fibration_reindex _ c.2.2⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change c.1.reindex (SSet.stdSimplex.map (𝟙 n.unop)) = c.1
    rw [CategoryTheory.Functor.map_id, Family.reindex_id]
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change c.1.reindex (SSet.stdSimplex.map (j.unop ≫ i.unop)) =
      (c.1.reindex (SSet.stdSimplex.map i.unop)).reindex (SSet.stdSimplex.map j.unop)
    rw [Functor.map_comp, Family.reindex_comp]

variable {κ L}

def classify (F : Family B L) (hs : F.Small κ) (hf : Fibration F.proj) :
    B ⟶ universeSet κ L where
  app n := ↾fun b => ⟨F.reindex ((SSet.yonedaEquiv (n := n.unop) (X := B)).symm b),
    fun m x => hs m _, F.fibration_reindex _ hf⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    change F.reindex ((SSet.yonedaEquiv (n := m.unop) (X := B)).symm (B.map i b)) =
      (F.reindex ((SSet.yonedaEquiv (n := n.unop) (X := B)).symm b)).reindex
        (SSet.stdSimplex.map i.unop)
    rw [Family.reindex_comp, SSet.yonedaEquiv_symm_naturality_left]
    rfl

def vertex (n : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj n.unop).obj n :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

theorem vertex_naturality {n m : SimplexCategoryᵒᵖ} (i : n ⟶ m) :
    (SSet.stdSimplex.{u}.map i.unop).app m (vertex m) =
    (SSet.stdSimplex.obj n.unop).map i (vertex n) := by
  apply SSet.stdSimplex.objEquiv.injective
  change 𝟙 m.unop ≫ i.unop = i.unop ≫ 𝟙 n.unop
  simp

/-- Evaluation at the generic simplex gives the labelled decoding family. -/
def El (κ : Cardinal.{u}) (L : Type u) : Family (universeSet κ L) L where
  supp n c := c.1.supp n (vertex n)
  act {n _} i c := c.1.act i (vertex n)
  mem {n m} i c l h := by
    change _ ∈ c.1.supp m ((SSet.stdSimplex.map i.unop).app m (vertex m))
    rw [vertex_naturality]
    exact c.1.mem _ _ _ h
  off i c l h := c.1.off _ _ _ h
  id c l h := c.1.id _ _ h
  comp {n m k} i j c l h := by
    change _ = c.1.act j ((SSet.stdSimplex.map i.unop).app m (vertex m)) _
    rw [vertex_naturality]
    exact c.1.comp _ _ _ _ h

theorem decode_classify (F : Family B L) (hs : F.Small κ) (hf : Fibration F.proj) :
    (El κ L).reindex (classify F hs hf) = F := by
  apply Family.ext
  · funext n b
    change F.supp n (B.map (𝟙 n) b) = F.supp n b
    simp
  · funext n m i b
    change F.act i (B.map (𝟙 n) b) = F.act i b
    simp

theorem classify_code {n : SimplexCategory} (c : Code κ L (op n)) :
    classify c.1 c.2.1 c.2.2 = (SSet.yonedaEquiv (X := universeSet κ L) (n := n)).symm c := by
  refine (SSet.yonedaEquiv (n := n) (X := universeSet κ L)).injective ?_
  refine Eq.trans ?_ ((SSet.yonedaEquiv (n := n) (X := universeSet κ L)).apply_symm_apply c).symm
  apply Subtype.ext
  change c.1.reindex ((SSet.yonedaEquiv (X := SSet.stdSimplex.obj n) (n := n)).symm (vertex (op n))) = c.1
  unfold vertex
  rw [SSet.yonedaEquiv_symm_stdSimplex_id, Family.reindex_id]

end SimplicialHoTT.Labelled
