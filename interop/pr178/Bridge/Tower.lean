/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Clan
import SimplicialHoTT.Direct.Hierarchy
import HoTTLean.Model.Structured.UHom

/-!
# Towers of universes in HoTTLean's structured semantics

A classifier supplies a chosen pullback for every code and a proof that its projection is a Kan
fibration. Keep those choices at every level, including the two pullback squares of each Russell
embedding. The structured universe `level D` of the pull request has the extensions and
projections of the classifier `D`. For classifiers `D` at the cutoffs `K`, `sequence K D n` is the
prefix through level `n` of their tower as a structured universe sequence, with Π, Σ and identity
types obtained from the existing operations. Forgetting the structure recovers the existing
tower, including its composite Russell embeddings.

These choices need no classifier. For a fibrant display `L` (`FibrantDisplay`: a Kan fibration onto
a Kan complex), `displayLevel L` has the extensions and projections of the universe of `L` on Kan
complexes. For a tower `T` of Kan levels `0, …, n` (`KanUniverseTower n`), `towerSequence T` is
the sequence `T.toUHomSeq` of the tower as a structured universe sequence, with its Π, Σ and
identity types. For classifiers the two constructions agree by `rfl` (`tests/Tower.lean`):
`level D` is `displayLevel D.toFibrantDisplay`, and `sequence K D n`, with its Π, Σ and identity
types, is `towerSequence ((K.kanUniverseTower D).truncate n)`.

## Main definitions

* `PR178.naturalModel`: the chosen representable pullbacks of the Yoneda image of a universe's
  projection.
* `PR178.level`: a classifier as a structured universe of Kan displays.
* `PR178.sequence`: the finite prefixes of the tower, with the instances `PR178.piSeq`,
  `PR178.sigSeq` and `PR178.idSeq`.
* `PR178.direct`: the prefixes of the tower of the direct classifiers.
* `PR178.displayLevel`: a fibrant display as a structured universe of Kan displays.
* `PR178.towerSequence`: a finite tower of Kan levels as a structured universe sequence, with the
  instances `PR178.towerSequence.piSeq`, `PR178.towerSequence.sigSeq` and
  `PR178.towerSequence.idSeq`.

## Main results

* `PR178.classified_iff`: for a classifier `D` at κ, the maps classified by `level D` are the
  degreewise κ-small Kan fibrations.
* `PR178.forget_sequence`, `PR178.forget_step`, `PR178.forget_embedding`, `PR178.direct_forget`:
  forgetting the structure gives the existing tower, its successor embeddings and its composite
  embeddings.
* `PR178.coherent`: the identity eliminators of the prefixes are coherent.
* `PR178.towerSequence.forget`, `PR178.towerSequence.forget_step`,
  `PR178.towerSequence.forget_embedding`: forgetting the structure of `towerSequence T` gives the
  sequence `T.toUHomSeq`, its successor embeddings and its composite embeddings.
* `PR178.towerSequence.coherent`: the identity eliminators of `towerSequence T` are coherent.
-/

noncomputable section
open CategoryTheory Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.PR178
universe u v

/-- The corresponding natural model on the original category of contexts.
Each presheaf code is represented by a map into the type object. Its
extension is the chosen extension of that map in the given universe. -/
def naturalModel {C : Type u} [Category.{v} C] (U : UnstructuredUniverse C) :
    RepresentableChosenPullbacks (yoneda.map U.tp) where
  ext A := U.ext (yoneda.preimage A)
  disp A := U.disp (yoneda.preimage A)
  var A := yoneda.map (U.var (yoneda.preimage A))
  disp_pullback A := by
    simpa only [Functor.map_preimage] using (U.disp_pullback (yoneda.preimage A)).map yoneda

/-- The native structured universe has the original extensions and projections. -/
def level {κ : Cardinal.{v}} (D : Classifier κ) : StructuredUniverse KanDisplay.{v} where
  toUnstructuredUniverse := D.model
  morphismProperty := D.universeOf.morphismProperty

/-- For a classifier `D` at a cardinal κ, a map of Kan complexes is a pullback of the projection of
`level D` if and only if it is a degreewise κ-small Kan fibration. -/
theorem classified_iff {κ : Cardinal.{v}} (D : Classifier κ)
    {X Y : Kan.{v}} (p : X ⟶ Y) :
    (∃ (A : Y ⟶ (level D).Ty) (a : X ⟶ (level D).Tm),
      IsPullback a p (level D).tp A) ↔ KanBelow κ p.hom :=
  D.principal p

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- Every finite prefix of the same infinite tower, including the one-level case. -/
def sequence (n : ℕ) : StructuredUniverse.UHomSeq KanDisplay.{v} where
  length := n
  objs i _ := level (D i)
  homSucc' i _ := StructuredUniverse.UHom.ofUnstructured ((K.tower D).step i)

variable (n : ℕ)

/-- Forgetting the structure of `sequence K D n` gives the prefix through level `n` of the
tower. -/
theorem forget_sequence :
    (sequence K D n).toUnstructured = (K.tower D).truncate n := rfl

/-- Restricting a longer prefix does not change its universes. -/
theorem same_level {m i : ℕ} (h : i < n + 1) (h' : i < m + 1) :
    (sequence K D n).objs i h = (sequence K D m).objs i h' := rfl

/-- Forgetting the structure of a successor embedding gives the tower's embedding. -/
theorem forget_step (i : ℕ) (hi : i < n) :
    ((sequence K D n).homSucc i hi).toUnstructured = (K.tower D).step i := rfl

/-- Forgetting the structure of the composite embedding of level `i` into level `j` gives the
tower's composite embedding. -/
theorem forget_embedding (i j : ℕ) (ij : i < j) (jn : j ≤ n) :
    ((sequence K D n).hom i j ij (Nat.lt_succ_of_le jn)).toUnstructured =
      (K.tower D).hom i j ij := by
  rw [← StructuredUniverse.UHomSeq.toUnstructured_hom (sequence K D n) i j ij
    (Nat.lt_succ_of_le jn)]
  exact (K.tower D).truncate_hom ij jn

/-- The polynomial pullback squares are obtained from the existing mixed-level
operations. All indices and upper-bound proofs are retained. -/
instance piSeq : (sequence K D n).PiSeq :=
  StructuredUniverse.UHomSeq.PiSeq.ofUnstructured _ ((K.formers D).piSeq n)

/-- The polynomial pullback squares of Σ, obtained from the existing mixed-level operations. -/
instance sigSeq : (sequence K D n).SigSeq :=
  StructuredUniverse.UHomSeq.SigSeq.ofUnstructured _ ((K.formers D).sigSeq n)

/-- Turn substitution-stable simplicial J into a coherent weak pullback. -/
instance idSeq : (sequence K D n).IdSeq :=
  StructuredUniverse.UHomSeq.IdSeq.ofUnstructured _ ((K.formers D).idSeq n)

/-- The identity eliminators of `idSeq` are coherent: their chosen lifts commute with
precomposition. -/
theorem coherent (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) :
    (StructuredUniverse.UHomSeq.IdSeq.idElim (sequence K D n) i j hi hj).IsCoherent :=
  StructuredUniverse.UHomSeq.IdSeq.coherent (sequence K D n) i j hi hj

/-- The labelled model of the direct presentation uses the classifier of all degreewise small Kan
fibrations at each of the supplied inaccessible cardinals. -/
abbrev direct (n : ℕ) : StructuredUniverse.UHomSeq KanDisplay.{v} :=
  sequence K (fun i => Direct.classifier _ (K.inaccessible i)) n

/-- Forgetting the structure of `direct K n` gives the prefix through level `n` of the direct
tower. -/
theorem direct_forget :
    (direct K n).toUnstructured = (Direct.tower K).truncate n :=
  forget_sequence K _ n

end

/-! ### Towers of Kan levels -/

/-- A fibrant display as a native structured universe: the extensions and projections of its
universe on Kan complexes, with the proof that the projection is a Kan fibration. -/
def displayLevel (L : FibrantDisplay.{v}) : StructuredUniverse KanDisplay.{v} where
  toUnstructuredUniverse := L.model
  morphismProperty := L.universeOf.morphismProperty

/-- The levels `0, …, n` of a tower as a structured universe sequence, with the successor
embeddings of the tower. -/
def towerSequence {n : ℕ} (T : KanUniverseTower.{v} n) :
    StructuredUniverse.UHomSeq KanDisplay.{v} where
  length := n
  objs i _ := displayLevel (T.level i)
  homSucc' i h := StructuredUniverse.UHom.ofUnstructured (T.successor i h).toUHom

namespace towerSequence

/-- Two truncations of an infinite tower have the same universe at each common level. -/
theorem same_level (T : KanUniverseTower.Infinite.{v}) {m n i : ℕ} (h : i < n + 1)
    (h' : i < m + 1) :
    (towerSequence (T.truncate n)).objs i h = (towerSequence (T.truncate m)).objs i h' := rfl

variable {n : ℕ} (T : KanUniverseTower.{v} n)

/-- Forgetting the structure of `towerSequence T` gives the sequence of the tower. -/
theorem forget : (towerSequence T).toUnstructured = T.toUHomSeq := rfl

/-- Forgetting the structure of a successor embedding gives the embedding of the tower. -/
theorem forget_step (i : ℕ) (hi : i < n) :
    ((towerSequence T).homSucc i hi).toUnstructured = (T.successor i hi).toUHom := rfl

/-- Forgetting the structure of the composite embedding of level `i` into level `j` gives the
composite embedding of the sequence of the tower. -/
theorem forget_embedding (i j : ℕ) (ij : i < j) (hj : j < n + 1) :
    ((towerSequence T).hom i j ij hj).toUnstructured = T.toUHomSeq.hom i j ij hj :=
  (StructuredUniverse.UHomSeq.toUnstructured_hom (towerSequence T) i j ij hj).symm

/-- The polynomial pullback squares of Π, obtained from the Π-types of the tower. All indices and
upper-bound proofs are retained. -/
instance piSeq : (towerSequence T).PiSeq :=
  StructuredUniverse.UHomSeq.PiSeq.ofUnstructured _ (KanUniverseTower.piSeq T)

/-- The polynomial pullback squares of Σ, obtained from the Σ-types of the tower. -/
instance sigSeq : (towerSequence T).SigSeq :=
  StructuredUniverse.UHomSeq.SigSeq.ofUnstructured _ (KanUniverseTower.sigSeq T)

/-- The identity types of the tower, with its substitution-stable J as a coherent weak
pullback. -/
instance idSeq : (towerSequence T).IdSeq :=
  StructuredUniverse.UHomSeq.IdSeq.ofUnstructured _ (KanUniverseTower.idSeq T)

/-- The identity eliminators of `towerSequence.idSeq` are coherent: their chosen lifts commute with
precomposition. -/
theorem coherent (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) :
    (StructuredUniverse.UHomSeq.IdSeq.idElim (towerSequence T) i j hi hj).IsCoherent :=
  StructuredUniverse.UHomSeq.IdSeq.coherent (towerSequence T) i j hi hj

end towerSequence

end SimplicialHoTT.PR178
