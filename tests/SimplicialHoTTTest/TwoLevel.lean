/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# The two-level layer at the classifiers

Tests for the constructions of the two-level layer (the modules `MixedMaps`, `HigherCodePaths`,
`HigherRec`, `MixedSections`, `MixedEquivalence`, `HigherComparison`, `MixedApplication`,
`MixedUnivalence` and `HierarchyContract` of `SimplicialHoTT.Univalence`, and
`SimplicialHoTT.Interpretation.ClosedUnivalence`). They are made for fibrant displays, Kan levels,
pairs of Kan levels and infinite towers of Kan levels (`FibrantDisplay.readMap`,
`KanLevel.sectionCode`, `KanLevelPair.univalenceTerm`, `KanUniverseTower.Infinite.univalenceAt`,
…), and the library states those for classifiers, for pairs of classifiers (`Levels`) and for
sequences of cutoffs (`Cutoffs`) at their instances `Classifier.toFibrantDisplay`,
`Classifier.toKanLevel`, `Classifier.kanFormers`, `Levels.toKanLevelPair` and
`Cutoffs.kanUniverseTower`.

Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a theorem proved by `rfl`, that a
construction for the interfaces at an instance is definitionally the construction of the library
for classifiers, `Levels` or `Cutoffs`. Each `check_corollary` states the statement of a theorem
of the library, proved by the theorem for the interfaces at the instance. The sections:

1. One or two classifiers: function terms read as maps, section laws, the higher identity type
   of lower codes and its paths, the Russell paths data, the higher recursor and the isomorphism
   of identity spaces.
2. Identity elimination with motives in another classifier.
3. Two classifiers `L : Levels`: the presheaf of pairs, the mixed-level bi-inverse type, the
   higher comparison and its bi-inverse data, the univalence term and its closed form.
4. A sequence of cutoffs: the univalence term between two levels of the tower.
5. Any tower of length `univMax`: the operations of its lower pair, with the embedding of the
   tower, have the display of the level 0, so that a bridge at the level 0 is one for them.
-/

open CategoryTheory SimplicialHoTT SimplicialHoTT.ClanPresentation Model.UnstructuredUniverse
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SimplicialHoTTTest.TwoLevel

universe v

/-! ## 1. One or two classifiers -/

section
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
  (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible)
  (P : PolymorphicPi D.model F.model G.model) {Γ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ)
  (e : D.model.UHom F.model) (m : D.Map D A A)
  {Δ : Kan.{v}} (σ : Δ ⟶ Γ) (t : G.Tm (D.arr F P A B))
  (t' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val)

check_defeq arr : D.toFibrantDisplay.arr F.toFibrantDisplay P A B ≟ D.arr F P A B
check_defeq readMap :
  D.toFibrantDisplay.readMap F.toFibrantDisplay P A B ≟ D.readMap F P A B
check_defeq sectionCode :
  (D.toKanLevel hκ).sectionCode (D.kanFormers D D hκ le_rfl le_rfl) A m ≟ D.sectionCode hκ A m
check_defeq readSection :
  (D.toKanLevel hκ).readSection (D.kanFormers D D hκ le_rfl le_rfl) A m ≟ D.readSection hκ A m
check_defeq higherId : D.toFibrantDisplay.higherId (F.toKanLevel hμ) e ≟ D.higherId F e hμ
check_defeq pathTerm : D.toFibrantDisplay.pathTerm (F.toKanLevel hμ) e ≟ D.pathTerm F e hμ
check_defeq russellPaths :
  D.toFibrantDisplay.russellPaths (F.toKanLevel hμ) e ≟ D.russellPaths F e hμ
check_defeq higherRecursor :
  D.toFibrantDisplay.higherRecursor (F.toKanLevel hμ) e ≟ D.higherRecursor F e hμ
check_defeq identityIso :
  D.toFibrantDisplay.identityIso (F.toKanLevel hμ) e ≟ D.identityIso F e hμ
check_defeq pairs : D.toFibrantDisplay.pairs ≟ D.pairs
check_corollary asTerm_tp : D.asTerm_tp F e (Γ := Γ) A :=
  D.toFibrantDisplay.asTerm_tp F.toFibrantDisplay e A
check_corollary ambient_codes : D.ambient_codes F e :=
  D.toFibrantDisplay.ambient_codes F.toFibrantDisplay e
check_corollary pathTerm_refl : D.pathTerm_refl F e hμ :=
  D.toFibrantDisplay.pathTerm_refl (F.toKanLevel hμ) e
check_corollary higherId_square : D.higherId_square F e hμ :=
  D.toFibrantDisplay.higherId_square (F.toKanLevel hμ) e
check_corollary identityIso_refl : D.identityIso_refl F e hμ :=
  D.toFibrantDisplay.identityIso_refl (F.toKanLevel hμ) e
include ht in
check_corollary readMap_subst : D.readMap_subst F P A B σ t t' ht :=
  D.toFibrantDisplay.readMap_subst F.toFibrantDisplay P A B σ t t' ht

end

/-! ## 2. Identity elimination with motives in another classifier -/

section
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) (hκ : κ.IsInaccessible)
  {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ) {A : Γ ⟶ D.model.Ty} (a : Γ ⟶ D.model.Tm)
  (ha : a ≫ D.model.tp = A) (C : (D.idIntro hκ).motiveCtx a ha ⟶ F.model.Ty)
  (r : Γ ⟶ F.model.Tm) (hr : r ≫ F.model.tp = (D.idIntro hκ).reflInst a ha ≫ C)

check_corollary j_refl : D.j_refl F hκ a ha C r hr :=
  (D.toKanLevel hκ).j_refl F.toFibrantDisplay a ha C r hr
check_corollary j_subst : D.j_subst F hκ σ a ha C r hr :=
  (D.toKanLevel hκ).j_subst F.toFibrantDisplay σ a ha C r hr

end

/-! ## 3. Two classifiers as a pair of levels -/

section
variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model) (b : Bridge (L.low.ops L.hκ))
  {Γ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ) (f : L.high.Tm (L.arrow A B))
  (σ : Γ ⟶ L.low.pairs) {Δ : Kan.{v}} (τ : Δ ⟶ Γ)

check_defeq levelsPairs : L.toKanLevelPair.pairs ≟ L.pairs
check_defeq isEquiv : L.toKanLevelPair.isEquiv ≟ L.isEquiv
check_defeq readIsEquiv : L.toKanLevelPair.readIsEquiv A B f ≟ L.readIsEquiv A B f
check_defeq operations : L.toKanLevelPair.operations e ≟ L.operations e
check_defeq higherMap : L.toKanLevelPair.higherMap e ≟ L.higherMap e
check_defeq higherUnivalence : L.toKanLevelPair.higherUnivalence e b ≟ L.higherUnivalence e b
check_defeq comparisonTerm : L.toKanLevelPair.comparisonTerm e b ≟ L.comparisonTerm e b
check_defeq univalenceTerm : L.toKanLevelPair.univalenceTerm e b ≟ L.univalenceTerm e b
check_defeq readPair : L.toKanLevelPair.readPair e ≟ L.readPair e
check_defeq closedUnivalence : L.toKanLevelPair.closedUnivalence e b ≟ L.closedUnivalence e b
check_corollary univalenceTerm_decode : L.univalenceTerm_decode e b :=
  L.toKanLevelPair.univalenceTerm_decode e b
check_corollary isEquivCode_subst : L.isEquivCode_subst A B f τ :=
  L.toKanLevelPair.isEquivCode_subst A B f τ
check_corollary closedUnivalence_apply : L.closedUnivalence_apply e b σ :=
  L.toKanLevelPair.closedUnivalence_apply e b σ

end

/-! ## 4. A sequence of cutoffs -/

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
  (B : ∀ i, Bridge ((D i).ops (K.inaccessible i))) {i j : ℕ} (ij : i < j)

check_defeq univalenceAt : (K.kanUniverseTower D).univalenceAt B ij ≟ K.univalenceAt D B ij

end

/-! ## 5. Any tower of length `univMax`: the lower pair and its bridge

The operations `KanLevelPair.operations` of the lower pair of a tower, with the embedding of the
tower, are those of the level 0 with path induction on codes from the level 1. They have the
display of the level 0, so that `KanLevelPair.bridge` turns a bridge at the level 0 into one for
them. -/

section
variable (T : KanUniverseTower.{v} univMax)

check_defeq lower_operations_D : (T.lowerPair.operations T.embedding).D ≟ (T.ops 0).D

/-- A bridge at level 0 of any tower of length `univMax` is one for the operations of its lower
pair with the embedding of the tower. -/
example (b : Bridge (T.ops 0)) : Bridge (T.lowerPair.operations T.embedding) :=
  T.lowerPair.bridge T.embedding b

end

end SimplicialHoTTTest.TwoLevel

end
