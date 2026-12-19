/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Universe.Pullback

/-!
# The universe of labelled small Kan fibrations

Fix a cardinal `κ` and a type `L` of labels. A code on a simplex is a family on that simplex: a
labelled family over the standard simplex `Δ[n]` whose supports have cardinality below `κ` and
whose projection is a Kan fibration. The codes form the simplicial set `universeSet κ L`, on
which simplicial operators act by reindexing. The universal family `El κ L` evaluates each code
at the identity, the `n`-simplex of `Δ[n]` given by the identity of `[n]`. A labelled family `F`
over `B` with the same two properties has the classifying map `classify`, which sends a simplex
of `B` to the reindexing of `F` along the corresponding map from a standard simplex. Strict
restriction and Yoneda give literal decoding equalities, with no transports in the simplicial
identities: reindexing `El κ L` along the classifying map of `F` gives back `F` itself.

The labels replace the well-orderings of Kapulkin and Lumsdaine (Section 2.1), whose universe
(Definition 2.1.9) has as `n`-simplices isomorphism classes of small well-ordered fibrations over
`Δ[n]`. Since every fibre here is a subset of the fixed type `L`, the codes on `Δ[n]` form a type
in the same universe as `L`, and reindexing is functorial on the nose, without passing to
isomorphism classes.

## Main definitions

* `Code`: the codes on `Δ[n]`.
* `universeSet`: the simplicial set of codes.
* `El`: the universal labelled family over `universeSet κ L`.
* `classify`: the classifying map of a labelled family whose supports have cardinality below `κ`
  and whose projection is a Kan fibration.

## Main results

* `decode_classify`: reindexing `El κ L` along `classify F` gives `F`.
* `classify_code`: the classifying map of the family stored in a code on `Δ[n]` is the map from
  `Δ[n]` corresponding to that code under the Yoneda bijection.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

variable {B : SSet.{u}} (κ : Cardinal.{u}) (L : Type u)

/-- The codes on the standard simplex `Δ[n]`, the `n`-simplices of the universe: labelled
families over `Δ[n]` whose supports have cardinality below `κ` and whose projections are Kan
fibrations. -/
abbrev Code (n : SimplexCategoryᵒᵖ) :=
  {F : Family (SSet.stdSimplex.obj n.unop) L // F.Small κ ∧ Fibration F.proj}

/-- The universe of labelled Kan fibrations with supports of cardinality below `κ`. Its
`n`-simplices are the codes on `Δ[n]`, and a simplicial operator acts by reindexing along the
corresponding map of standard simplices. -/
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

/-- The classifying map of a labelled family `F` over `B` whose supports have cardinality below
`κ` and whose projection is a Kan fibration. It sends an `n`-simplex of `B` to the reindexing of
`F` along the corresponding map `Δ[n] ⟶ B`. -/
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

/-- The generic simplex: the `n`-simplex of `Δ[n]` given by the identity of `[n]`, at which
`El` evaluates a code. -/
def vertex (n : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj n.unop).obj n :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

/-- The map of standard simplices induced by `i` sends the generic simplex to the restriction of
the generic simplex along `i`. -/
theorem vertex_naturality {n m : SimplexCategoryᵒᵖ} (i : n ⟶ m) :
    (SSet.stdSimplex.{u}.map i.unop).app m (vertex m) =
    (SSet.stdSimplex.obj n.unop).map i (vertex n) := by
  apply SSet.stdSimplex.objEquiv.injective
  change 𝟙 m.unop ≫ i.unop = i.unop ≫ 𝟙 n.unop
  simp

/-- The universal labelled family over `universeSet κ L`: the support over a code is the support
of the stored family at the generic simplex. Evaluation at the generic simplex gives the labelled
decoding family. -/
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

/-- Reindexing the universal family along the classifying map of `F` gives `F` itself, as an
equality of labelled families. -/
theorem decode_classify (F : Family B L) (hs : F.Small κ) (hf : Fibration F.proj) :
    (El κ L).reindex (classify F hs hf) = F := by
  apply Family.ext
  · funext n b
    change F.supp n (B.map (𝟙 n) b) = F.supp n b
    simp
  · funext n m i b
    change F.act i (B.map (𝟙 n) b) = F.act i b
    simp

/-- The classifying map of the family stored in a code `c` on `Δ[n]` is the map
`Δ[n] ⟶ universeSet κ L` corresponding to `c` under the Yoneda bijection. -/
theorem classify_code {n : SimplexCategory} (c : Code κ L (op n)) :
    classify c.1 c.2.1 c.2.2 = (SSet.yonedaEquiv (X := universeSet κ L) (n := n)).symm c := by
  refine (SSet.yonedaEquiv (n := n) (X := universeSet κ L)).injective ?_
  refine Eq.trans ?_ ((SSet.yonedaEquiv (n := n) (X := universeSet κ L)).apply_symm_apply c).symm
  apply Subtype.ext
  change c.1.reindex
      ((SSet.yonedaEquiv (X := SSet.stdSimplex.obj n) (n := n)).symm (vertex (op n))) = c.1
  unfold vertex
  rw [SSet.yonedaEquiv_symm_stdSimplex_id, Family.reindex_id]

end SimplicialHoTT.Labelled
