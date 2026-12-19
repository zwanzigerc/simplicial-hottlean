/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DefEq

/-!
# Kan levels and towers of Kan levels

Tests for the interfaces of `SimplicialHoTT.Univalence.KanLevel` and
`SimplicialHoTT.Univalence.KanTower` (fibrant displays, Kan levels, their formers and successors,
pairs of levels, finite and infinite towers of levels) at the classifiers, which are their
instances: `Classifier.toFibrantDisplay`, `Classifier.toKanLevel`, `Classifier.kanFormers`,
`Classifier.kanSuccessor`, `Levels.toKanLevelPair`, `Cutoffs.kanUniverseTower` and
`KanUniverseTower.ofClassifiers`.

The library defines operations on classifiers, on pairs of classifiers (`Levels`) and on
sequences of cutoffs (`Cutoffs`), some through the interfaces and some directly, and its proofs
close goals about them by `rfl`. Each `check_defeq` (`SimplicialHoTTTest.DefEq`) states, as a
theorem proved by `rfl`, either that an operation of the interfaces at an instance is
definitionally the operation of the library, so that a proof about one is a proof about the other,
or that an equation which the interpretation closes by `rfl` holds for every tower of levels. The
negative controls show that the checks are not vacuous; the last two sections check instance
selection and statements with inferred types. The sections:

1. One classifier: its universes, cleavage, path types, identity types, J, Π, Σ, operations and
   successor embeddings are those of `D.toFibrantDisplay`, `D.toKanLevel hκ`, `D.kanFormers …`
   and `D.kanSuccessor …`.
2. Two classifiers `L : Levels`: the Π- and Σ-types between them and their operations are those
   of the pair of levels `L.toKanLevelPair`.
3. The classifiers at a sequence of cutoffs: the tower, its formers, steps, operations and pairs
   are those of the infinite tower `K.kanUniverseTower D`. The sequence `K.seq D` of Russell
   embeddings that the interpretation uses, with its Π, Σ and identity instances, its operations at
   the levels 0 and 1, its lower pair and its embedding, is the truncation of that tower at
   `univMax`; the truncation at any `n` is `KanUniverseTower.ofClassifiers`.
4. Any infinite tower: the sequence of its truncation at `n` is the truncation of its `Tower`,
   with the same Π, Σ and identity instances, and the operations and pairs of the truncation are
   those of the tower.
5. Any tower `T` of length `univMax`: the operations of the levels 0 and 1 and of the lower pair,
   and the embedding of the level 0 into the level 1, are the formers and the embedding of the
   sequence `T.toUHomSeq` that HoTTLean's interpreter uses.
6. Negative controls, enforced by `#guard_msgs`.
7. Instance selection on `K.seq D`, with the instances of the towers in scope.
8. Statements with inferred types.
-/

open SimplicialHoTT Model.UnstructuredUniverse
open SynthLean (univMax)

noncomputable section

namespace SimplicialHoTTTest.KanLevels

universe v

/-! ## 1. One classifier -/

section
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) (G : Classifier ν)
  (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (hν : ν.IsInaccessible) (l : κ ≤ ν)
  (r : μ ≤ ν) (lt : κ < μ)

check_defeq family : D.toFibrantDisplay.family ≟ D.family
check_defeq ambient : D.toFibrantDisplay.ambient ≟ D.ambient
check_defeq universeOf : D.toFibrantDisplay.universeOf ≟ D.universeOf
check_defeq model : D.toFibrantDisplay.model ≟ D.model
check_defeq liftTp : D.toFibrantDisplay.liftTp ≟ D.liftTp
check_defeq pathType : (D.toKanLevel hκ).pathType ≟ D.pathType hκ
check_defeq idIntro : (D.toKanLevel hκ).idIntro ≟ D.idIntro hκ
check_defeq ambientElim :
  (D.toKanLevel hκ).ambientElim F.toFibrantDisplay ≟ D.ambientElim F hκ
check_defeq idElim : (D.toKanLevel hκ).idElim F.toFibrantDisplay ≟ D.idElim F hκ
check_defeq polynomialPi :
  (D.kanFormers F G hν l r).polynomialPi ≟ D.polynomialPi F G hν l r
check_defeq polynomialSigma :
  (D.kanFormers F G hν l r).polynomialSigma ≟ D.polynomialSigma F G hν l r
check_defeq pi : (D.kanFormers F G hν l r).pi ≟ D.pi F G hν l r
check_defeq sigma : (D.kanFormers F G hν l r).sigma ≟ D.sigma F G hν l r
check_defeq ops : (D.toKanLevel hκ).ops (D.kanFormers D D hκ le_rfl le_rfl) ≟ D.ops hκ
check_defeq toPathDisplay : (D.toKanLevel hκ).toPathDisplay ≟ (D.ops hκ).D
check_defeq successor : (D.kanSuccessor F hκ hμ lt).toUHom ≟ D.successor F hκ hμ lt

end

/-! ## 2. Two classifiers as a pair of levels -/

section
variable (L : Levels.{v})

check_defeq pair_down : L.toKanLevelPair.down ≟ L.down
check_defeq pair_up : L.toKanLevelPair.up ≟ L.up
check_defeq pair_mixed : L.toKanLevelPair.mixed ≟ L.mixed
check_defeq pair_same : L.toKanLevelPair.same ≟ L.same
check_defeq pair_upperPi : L.toKanLevelPair.upperPi ≟ L.upperPi
check_defeq pair_lowOps : L.toKanLevelPair.lowOps ≟ L.low.ops L.hκ
check_defeq pair_highOps : L.toKanLevelPair.highOps ≟ L.high.ops L.hμ

end

/-! ## 3. The classifiers at a sequence of cutoffs

The infinite tower of the classifiers, and its truncation at `univMax`, which is the sequence
`K.seq D` of the interpretation with its instances. -/

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i)) (i n : ℕ) {j k : ℕ} (jk : j < k)

check_defeq tower : (K.kanUniverseTower D).toTower ≟ K.tower D
check_defeq towerFormers : (K.kanUniverseTower D).towerFormers ≟ K.formers D
check_defeq towerStep :
  ((K.kanUniverseTower D).successor i).toUHom ≟
    (D i).successor (D (i + 1)) (K.inaccessible i) (K.inaccessible (i + 1))
      (K.increasing (Nat.lt_succ_self i))
check_defeq towerOps : (K.kanUniverseTower D).ops i ≟ (D i).ops (K.inaccessible i)
check_defeq towerPair : (K.kanUniverseTower D).pair jk.le ≟ (K.levels D jk).toKanLevelPair
check_defeq seq : ((K.kanUniverseTower D).truncate univMax).toUHomSeq ≟ K.seq D
check_defeq piSeq : ((K.kanUniverseTower D).truncate univMax).piSeq ≟ K.piSeq D
check_defeq sigSeq : ((K.kanUniverseTower D).truncate univMax).sigSeq ≟ K.sigSeq D
check_defeq idSeq : ((K.kanUniverseTower D).truncate univMax).idSeq ≟ K.idSeq D
check_defeq ops_zero :
  ((K.kanUniverseTower D).truncate univMax).ops 0 ≟ (D 0).ops (K.inaccessible 0)
check_defeq ops_one :
  ((K.kanUniverseTower D).truncate univMax).ops 1 ≟ (D 1).ops (K.inaccessible 1)
check_defeq lowerPair :
  ((K.kanUniverseTower D).truncate univMax).lowerPair ≟ (K.lowerPair D).toKanLevelPair
check_defeq embedding : ((K.kanUniverseTower D).truncate univMax).embedding ≟ K.embedding D
check_defeq ofClassifiers :
  (K.kanUniverseTower D).truncate n ≟
    KanUniverseTower.ofClassifiers (n := n) K.κ K.inaccessible (K.increasing.strictMonoOn _) D

end

/-! ## 4. Any infinite tower: its truncations are its finite prefixes -/

section
variable (T : KanUniverseTower.Infinite.{v}) (n : ℕ) {i j : ℕ} (ij : i ≤ j) (hj : j < n + 1)

check_defeq truncate_seq : (T.truncate n).toUHomSeq ≟ T.toTower.truncate n
check_defeq truncate_piSeq : (T.truncate n).piSeq ≟ T.towerFormers.piSeq n
check_defeq truncate_sigSeq : (T.truncate n).sigSeq ≟ T.towerFormers.sigSeq n
check_defeq truncate_idSeq : (T.truncate n).idSeq ≟ T.towerFormers.idSeq n
check_defeq truncate_ops : (T.truncate n).ops ⟨j, hj⟩ ≟ T.ops j
check_defeq truncate_pair : (T.truncate n).pair ij hj ≟ T.pair ij
check_defeq pair_lowOps_inf : (T.pair ij).lowOps ≟ T.ops i
check_defeq pair_highOps_inf : (T.pair ij).highOps ≟ T.ops j

end

/-! ## 5. Any tower of length `univMax`: the equations of the interpretation

The modules `Interpretation.LowerEquiv`, `MixedPredicate`, `ReflBranch`, `JBridge` and
`AbstractPath` close by `rfl` equations between the operations of the levels 0 and 1, or of the
lower pair, and the formers of the sequence that HoTTLean's interpreter uses, for the sequence
`K.seq D`. These equations hold for every tower `T` of length `univMax`: at the numerals 0 and 1,
and for identity types at a variable level. -/

section
variable (T : KanUniverseTower.{v} univMax) {i : ℕ} (hi : i < univMax + 1)

/-- The level 0 is below the length. -/
local notation "ok₀" => Nat.zero_lt_succ 3
/-- The level 1 is below the length. -/
local notation "ok₁" => Nat.succ_lt_succ (Nat.zero_lt_succ 2)

check_defeq ops_U : (T.ops 0).U ≟ T.toUHomSeq[0]
check_defeq level_one : T.toUHomSeq[1]'ok₁ ≟ (T.level 1).model
check_defeq ops_pi : (T.ops 0).pi ≟ T.toUHomSeq.polyPi 0 0
check_defeq ops_sigma : (T.ops 0).sigma ≟ T.toUHomSeq.polySig 0 0
check_defeq ops_idIntro : (T.ops 0).D.idIntro ≟ T.toUHomSeq.idIntro 0
check_defeq ops_one_pi : (T.ops 1).pi ≟ T.toUHomSeq.polyPi 1 1 ok₁ ok₁
check_defeq ops_one_sigma : (T.ops 1).sigma ≟ T.toUHomSeq.polySig 1 1 ok₁ ok₁
check_defeq ops_var_idIntro : (T.ops ⟨i, hi⟩).D.idIntro ≟ T.toUHomSeq.idIntro i hi
check_defeq lower_low : T.lowerPair.low ≟ T.level 0
check_defeq lower_lowOps : T.lowerPair.lowOps ≟ T.ops 0
check_defeq lower_highOps : T.lowerPair.highOps ≟ T.ops 1
check_defeq lower_down : T.lowerPair.down ≟ T.toUHomSeq.polyPi 1 0 ok₁ ok₀
check_defeq lower_up : T.lowerPair.up ≟ T.toUHomSeq.polyPi 0 1 ok₀ ok₁
check_defeq lower_mixed : T.lowerPair.mixed ≟ T.toUHomSeq.polySig 1 0 ok₁ ok₀
check_defeq lower_same : T.lowerPair.same ≟ T.toUHomSeq.polySig 1 1 ok₁ ok₁
check_defeq lower_upperPi : T.lowerPair.upperPi ≟ T.toUHomSeq.polyPi 1 1 ok₁ ok₁
check_defeq lower_idIntro : T.lowerPair.high.idIntro ≟ T.toUHomSeq.idIntro 1 ok₁
check_defeq lower_idElim :
  T.lowerPair.high.idElim T.lowerPair.low ≟ T.toUHomSeq.idElim 1 0 ok₁ ok₀
check_defeq idElim_restrict :
  T.toUHomSeq.idElim 1 0 ok₁ ok₀ ≟
    (T.level 1).closed.elimOn (T.level 0).closed (T.level 1).pathType.polymorphicIdIntro
      ((T.level 1).ambientElim (T.level 0))
check_defeq embedding_homSucc : T.embedding ≟ T.toUHomSeq.homSucc 0 (Nat.zero_lt_succ 2)

end

/-! ## 6. Negative controls

Each control succeeds only if the two terms are not definitionally equal, so the build stops if
one of them becomes definitionally true. N1 and N2 compare terms of one type: the operations of
the level 1 are not those of the level 0. N3 and N4 record a limit, for every tower and for the
sequence `K.seq D`: at a variable level `i`, the Π-type of the sequence at `(i, i)` lands in the
level `max i i`, which is not definitionally `i`, so it is not the Π-type of the level's own
operations. The interpretation uses the numerals 0 and 1 only, where `max` reduces. N5: at the
numerals, the Π-type of the level 0 is not that of the level 1. -/

-- N1
/-- info: not definitionally equal, as expected -/
#guard_msgs in
#not_defeq fun (K : Cutoffs.{0}) (D : ∀ i, Classifier (K.κ i)) =>
    (K.kanUniverseTower D).ops 1,
  fun (K : Cutoffs.{0}) (D : ∀ i, Classifier (K.κ i)) => (D 0).ops (K.inaccessible 0)

-- N2
/-- info: not definitionally equal, as expected -/
#guard_msgs in
#not_defeq fun (T : KanUniverseTower.{0} univMax) => T.ops 0,
  fun (T : KanUniverseTower.{0} univMax) => T.ops 1

-- N3
/-- info: not definitionally equal, as expected -/
#guard_msgs in
#not_defeq fun (T : KanUniverseTower.{0} univMax) (i : ℕ) (hi : i < univMax + 1) =>
    HEq (T.toUHomSeq.polyPi i i hi hi),
  fun (T : KanUniverseTower.{0} univMax) (i : ℕ) (hi : i < univMax + 1) => HEq (T.ops ⟨i, hi⟩).pi

-- N4
/-- info: not definitionally equal, as expected -/
#guard_msgs in
#not_defeq fun (K : Cutoffs.{0}) (D : ∀ i, Classifier (K.κ i)) (i : ℕ)
      (hi : i < univMax + 1) => HEq ((K.seq D).polyPi i i hi hi),
  fun (K : Cutoffs.{0}) (D : ∀ i, Classifier (K.κ i)) (i : ℕ) (_ : i < univMax + 1) =>
    HEq ((D i).ops (K.inaccessible i)).pi

-- N5
/-- info: not definitionally equal, as expected -/
#guard_msgs in
#not_defeq fun (T : KanUniverseTower.{0} univMax) => HEq (T.ops 0).pi,
  fun (T : KanUniverseTower.{0} univMax) =>
    HEq (T.toUHomSeq.polyPi 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
      (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))

/-! ## 7. Instance selection on the sequence of the interpretation

The instances `KanUniverseTower.piSeq`, `sigSeq` and `idSeq` of the towers are in scope, and
`K.seq D` is definitionally the sequence of a tower (`seq` above). The instances found for
`K.seq D` are its own, `Cutoffs.piSeq`, `Cutoffs.sigSeq` and `Cutoffs.idSeq`, so that statements
elaborated over `K.seq D` mention these instances and not those of a tower. -/

section
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- info: K.piSeq D -/
#guard_msgs in
#synth (K.seq D).PiSeq

/-- info: K.sigSeq D -/
#guard_msgs in
#synth (K.seq D).SigSeq

/-- info: K.idSeq D -/
#guard_msgs in
#synth (K.seq D).IdSeq

end

/-! ## 8. Statements with inferred types

A declaration without a type ascription takes its type from its body. `Levels.down` has an
inferred type; stated through the pair of levels with an inferred type (`down₁`), it has another
type, syntactically, although the two are definitionally equal (`pair_down`). With the type of
`Levels.down` written out (`down₂`), the statement is the same. -/

/-- The Π-types of `Levels.down` through the pair of levels, with an inferred type. -/
abbrev down₁ (L : Levels.{v}) := L.toKanLevelPair.down

/-- The Π-types of `Levels.down` through the pair of levels, with the type of `Levels.down`. -/
abbrev down₂ (L : Levels.{v}) : PolymorphicPi L.high.model L.low.model L.high.model :=
  L.toKanLevelPair.down

/-- info: different types -/
#guard_msgs in
#same_type Levels.down down₁

/-- info: same type -/
#guard_msgs in
#same_type Levels.down down₂

end SimplicialHoTTTest.KanLevels

end
