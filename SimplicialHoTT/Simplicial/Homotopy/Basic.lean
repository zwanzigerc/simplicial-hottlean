/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Labelled families in simplicial sets

A labelled family `F : Family B L` presents a simplicial set over `B` whose fibres are sets of
labels. A fibre is a subset of a fixed type of labels `L`: over an `n`-simplex `b` of `B` it is the
support `F.supp n b`. A simplicial operator `i` acts on labels by `F.act i b`, sending the support
over `b` into the support over `B.map i b`, functorially on supports. The total simplicial set
`F.total` and its projection `F.proj` form the simplicial set over `B` that the family presents.
Reindexing along `f : A ⟶ B` reads supports and the action at the image under `f`, and
`F.comparison f` maps the total space of the reindexed family to that of `F`.

The `n`-simplices of the universe of labelled small Kan fibrations (`Labelled.universeSet`, in
`SimplicialHoTT.Simplicial.Universe.Universe`) are the `κ`-small labelled families over `Δ[n]`
whose projection is a Kan fibration, and `SimplicialHoTT.Simplicial.Universe.Pullback` shows that
`F.comparison f`, the two projections and `f` form a pullback square.

## Main definitions

* `SmallMap κ p`: over each `n`-simplex of the base, `p` has fewer than `κ` `n`-simplices.
* `Family B L`: a family over `B` whose fibres are sets of labels in `L`.
* `Family.Small κ`: every support of a labelled family has cardinality less than `κ`.
* `Family.total`, `Family.proj`: the total simplicial set of a family and its projection.
* `Family.reindex`: reindexing a family along a map of bases.
* `Family.comparison`: the map from the total space of a reindexed family to the original one.

## Main results

* `Family.reindex_id`, `Family.reindex_comp`: reindexing is functorial by definition.

## Implementation notes

Restriction acts on the support and fixes all unused labels. This convention makes the action
determined by its values on the support, even when the fibre is empty. Reindexing only
precomposes the supports and the action with the map of bases, so `reindex_id` and
`reindex_comp` hold by `rfl`.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

/-- A map `p : X ⟶ B` is `κ`-small if, for every `n`-simplex `b` of `B`, the set of `n`-simplices
of `X` over `b` has cardinality less than `κ`. This is ordinary degreewise smallness, with no
chosen presentation of the fibres. -/
def SmallMap (κ : Cardinal.{u}) {X B : SSet.{u}} (p : X ⟶ B) : Prop :=
  ∀ n (b : B.obj n), Cardinal.mk {x : X.obj n // p.app n x = b} < κ

/-- A family over `B` labelled by `L`: over each `n`-simplex `b` of `B` the fibre is a set of
labels, the support `supp n b`, and each simplicial operator acts on labels, sending the support
over `b` into the support over the restricted simplex. The action is functorial on supports and
fixes every label outside the support. -/
@[ext] structure Family (B : SSet.{u}) (L : Type u) where
  /-- The support over an `n`-simplex `b`: the labels that form the fibre over `b`. -/
  supp : ∀ n, B.obj n → Set L
  /-- The action of a simplicial operator `i : n ⟶ m` on the labels over an `n`-simplex `b`. -/
  act : ∀ {n m}, (n ⟶ m) → B.obj n → L → L
  /-- The action sends the support over `b` into the support over `B.map i b`. -/
  mem : ∀ {n m} (i : n ⟶ m) (b : B.obj n) (l : L), l ∈ supp n b →
    act i b l ∈ supp m (B.map i b)
  /-- The action fixes every label outside the support. -/
  off : ∀ {n m} (i : n ⟶ m) (b : B.obj n) (l : L), l ∉ supp n b → act i b l = l
  /-- Identity operators act trivially on the support. -/
  id : ∀ {n} (b : B.obj n) (l : L), l ∈ supp n b → act (𝟙 n) b l = l
  /-- On the support, acting by `i ≫ j` is acting by `i` and then by `j`. -/
  comp : ∀ {n m k} (i : n ⟶ m) (j : m ⟶ k) (b : B.obj n) (l : L), l ∈ supp n b →
    act (i ≫ j) b l = act j (B.map i b) (act i b l)

namespace Family
variable {X A B : SSet.{u}} {L : Type u} (F : Family B L)

/-- Every support of the family has cardinality less than `κ`. -/
def Small (κ : Cardinal.{u}) : Prop := ∀ n b, Cardinal.mk (F.supp n b) < κ

/-- The total simplicial set of the family: an `n`-simplex is an `n`-simplex `b` of `B` together
with a label in the support over `b`, and simplicial operators act on both components. -/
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

/-- The projection from the total simplicial set to the base. -/
def proj : F.total ⟶ B where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

/-- Reindexing along `f : A ⟶ B`: the support over a simplex `a` of `A`, and the action on it,
are those of `F` over `f a`. -/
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

/-- Reindexing along the identity is the identity, by definition. -/
@[simp] theorem reindex_id : F.reindex (𝟙 B) = F := rfl

/-- Reindexing along a composite is iterated reindexing, by definition. -/
theorem reindex_comp (f : A ⟶ B) (g : X ⟶ A) :
    (F.reindex f).reindex g = F.reindex (g ≫ f) := rfl

/-- The map from the total space of the reindexed family to the total space of `F` that applies
`f` to the simplex of the base and keeps the label. With the two projections and `f` it forms a
pullback square (`Family.isPullback`). -/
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
