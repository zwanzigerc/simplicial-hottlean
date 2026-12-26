/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import SimplicialHoTTTest.DiscreteUniverse

/-!
# A tower of universe levels that fails the univalence criterion

The univalence results for a tower `T : KanUniverseTower univMax` of universe levels in Kan
complexes have one hypothesis besides the tower, the univalence criterion `Bridge (T.ops 0)`. This
module constructs a tower for which the criterion fails. So the criterion does not follow from the
interface, that is, from the endpoint squares of the levels, the Π- and Σ-squares and the
successor squares.

For an inaccessible cardinal κ, the codes of the discrete universe of sets of cardinality less than
κ are the elements of the initial ordinal of κ, as a constant simplicial set. A code `a` stands for
the set `Set.Iio a` of its predecessors, and every set of cardinality less than κ is in bijection
with one of these sets (`exists_equiv_Iio`). Hence every map of discrete simplicial sets with fibres
of cardinality less than κ is a pullback of the display (`exists_isPullback`). A classifier
(`Classifier κ`) has this property for all Kan fibrations, but the interface needs it only for
discrete simplicial sets: vertical paths, the polynomial functors and context extensions take
discrete simplicial sets to discrete simplicial sets (`SimplicialHoTTTest.DiscreteSets`), and the
fibres of the generic maps are bounded as they are for classifiers. So the discrete universe is a
universe level (`level`), and the discrete universes at inaccessible cardinals `κ 0 < … < κ n` are
the levels of a tower (`tower`).

A two-element set has an automorphism besides the identity, but all paths between codes are
constant. So no level of the tower satisfies the criterion (`isEmpty_bridge`, by
`DiscreteUniverse.isEmpty_witnessSemantics_of_not_injective`). For any operations the criterion is
also necessary for its conclusion (`Operations.nonempty_bridge_iff`), so at no level of the tower
is the comparison defined by identity elimination bi-invertible (`isEmpty_univalence`). These
statements concern the semantic comparison `Operations.comparison`; the type of the univalence
declaration in the interpretation of HoTTLean's syntax is not treated here.

At the cutoffs `univCutoff` the tower has no hypotheses (`univTower`), which gives the existence
statement `exists_isEmpty_bridge`. Like every tower of length `univMax`, it interprets HoTTLean's
syntax without constants, with Π-, Σ- and identity types and universes (`univTower_sound`). The
tower of the direct classifiers at the same cutoffs satisfies the criterion, which is therefore
independent of the interface (`bridge_independent`).

## Main definitions

* `DiscreteTower.display`: the display of the discrete universe of sets of cardinality less than κ.
* `DiscreteTower.level`: this universe as a `KanLevel`.
* `DiscreteTower.tower`: the discrete universes at inaccessible cardinals that increase strictly on
  `0, …, n`, as a `KanUniverseTower n`.
* `DiscreteTower.infiniteTower`: the discrete universes at a sequence `Cutoffs`, as an infinite
  tower.
* `DiscreteTower.univTower`: the discrete tower of length `univMax` at the cutoffs `univCutoff`.

## Main results

* `DiscreteTower.exists_isPullback`: the display classifies the maps of discrete simplicial sets
  with fibres of cardinality less than κ.
* `DiscreteTower.kanFormers`, `DiscreteTower.kanSuccessor`: the Π-, Σ- and successor squares.
* `DiscreteTower.isEmpty_bridge`: no level of a discrete tower satisfies the univalence criterion.
* `DiscreteTower.isEmpty_univalence`: at no level of a discrete tower does the comparison defined
  by identity elimination have bi-inverse data.
* `DiscreteTower.exists_isEmpty_bridge`: there is a tower of length `univMax` whose level 0 does not
  satisfy the criterion.
* `DiscreteTower.bridge_independent`: there are towers of length `univMax` with and without the
  criterion.
* `DiscreteTower.univTower_sound`: the interpretation without constants in `univTower` is sound.
-/

universe v

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open Model.UnstructuredUniverse
open SimplicialHoTT.ClanPresentation SimplicialHoTT.ClanPresentation.KanPolynomial
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen Simplicial Cardinal Ordinal

noncomputable section

namespace SimplicialHoTT.DiscreteTower

variable {κ μ ν : Cardinal.{v}}

/-! ## The classification of maps of sets with small fibres -/

/-- Every set of cardinality less than κ is in bijection with the set of elements smaller than `a`,
for some element `a` of the initial ordinal of κ. -/
theorem exists_equiv_Iio {S : Type v} (h : #S < κ) :
    ∃ a : κ.ord.ToType, Nonempty (S ≃ Set.Iio a) := by
  have h' : (#S).ord < typeLT κ.ord.ToType := by
    rwa [Ordinal.type_toType, Cardinal.ord_lt_ord]
  refine ⟨Ordinal.enum (α := κ.ord.ToType) (· < ·) ⟨_, h'⟩, Cardinal.eq.mp ?_⟩
  have := congrArg Ordinal.card (Ordinal.typein_enum (α := κ.ord.ToType) (· < ·) h')
  rw [Cardinal.card_ord, Ordinal.card_typein] at this
  exact this.symm

/-- A map of sets whose fibres have cardinality less than κ is a pullback of the projection of the
pairs of an element `a` of the initial ordinal of κ and an element smaller than `a`. The square
chooses, for each fibre, such an `a` and a bijection. -/
theorem exists_isPullback_sigma {S T : Type v} (f : S ⟶ T) (h : ∀ t : T, #{s // f s = t} < κ) :
    ∃ (χ : T ⟶ κ.ord.ToType) (e : S ⟶ Σ a : κ.ord.ToType, Set.Iio a),
      IsPullback e f (↾Sigma.fst) χ := by
  choose c φ using fun t ↦ exists_equiv_Iio (h t)
  let ψ t := (φ t).some
  let e (s : S) : Σ a : κ.ord.ToType, Set.Iio a := ⟨c (f s), ψ (f s) ⟨s, rfl⟩⟩
  have he (t : T) (z : {s // f s = t}) : e z = ⟨c t, ψ t z⟩ := by
    obtain ⟨s, rfl⟩ := z
    rfl
  refine ⟨↾c, ↾e, (Types.isPullback_iff ..).mpr ⟨rfl, ?_, ?_⟩⟩
  · rintro s s' ⟨h₁, h₂⟩
    have h₃ : e s = e s' := h₁
    rw [he (f s) ⟨s', h₂.symm⟩, he (f s) ⟨s, rfl⟩] at h₃
    exact congrArg Subtype.val ((ψ (f s)).injective (eq_of_heq (Sigma.mk.inj h₃).2))
  · rintro ⟨a, x⟩ t rfl
    refine ⟨((ψ t).symm x).1, (he t _).trans ?_, ((ψ t).symm x).2⟩
    rw [Equiv.apply_symm_apply]
    rfl

/-! ## The discrete universe of sets of cardinality less than κ -/

variable (κ) in
/-- The codes of the discrete universe of sets of cardinality less than κ: the constant simplicial
set on the initial ordinal of κ, a set of cardinality κ. -/
abbrev codes : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj κ.ord.ToType

variable (κ) in
/-- The terms of the discrete universe: the constant simplicial set on the pairs of a code `a` and
an element of the set `Set.Iio a` that `a` codes. -/
abbrev elements : SSet.{v} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (Σ a : κ.ord.ToType, Set.Iio a)

variable (κ) in
/-- The display of the discrete universe: the projection of a pair to its code. -/
abbrev display : elements κ ⟶ codes κ := (Functor.const SimplexCategoryᵒᵖ).map (↾Sigma.fst)

/-- Each code has fewer than κ elements. -/
theorem display_small : Labelled.SmallMap κ (display κ) := by
  intro n (a : κ.ord.ToType)
  change #{x : Σ a : κ.ord.ToType, Set.Iio a // x.1 = a} < κ
  rw [Cardinal.mk_congr (Equiv.sigmaSubtype a)]
  exact (Cardinal.mk_Iio_lt a (by simp)).trans_eq (Cardinal.mk_ord_toType κ)

/-- The display classifies the maps of discrete simplicial sets whose fibres have cardinality less
than κ. The classifying map is found on vertices, by `exists_isPullback_sigma`. -/
theorem exists_isPullback {X Y : SSet.{v}} (hX : IsDiscreteSSet X) (hY : IsDiscreteSSet Y)
    (f : X ⟶ Y) (h : Labelled.SmallMap κ f) :
    ∃ (χ : Y ⟶ codes κ) (t : X ⟶ elements κ), IsPullback t f (display κ) χ := by
  obtain ⟨χ, t, sq⟩ := exists_isPullback_sigma (f.app (op ⦋0⦌)) (h _)
  exact ⟨_, _, (hX.isPullback_toVertices hY f).paste_horiz (isPullback_const sq)⟩

/-- The discrete universe of sets of cardinality less than κ as a universe level, for κ
inaccessible. The endpoint map of the vertical paths of the display is a map of discrete simplicial
sets with fibres of cardinality less than κ, so the display classifies it. -/
def level (hκ : κ.IsInaccessible) : KanLevel.{v} where
  base := codes κ
  total := elements κ
  p := display κ
  fibrant := SSet.kanComplex_const _
  fibration := (isDiscreteSSet_const _).fibration _
  endpoints_square := exists_isPullback ((isDiscreteSSet_const _).paths _)
    (.of_isPullback (IsPullback.of_hasPullback _ _) (isDiscreteSSet_const _)
      (isDiscreteSSet_const _)) _ (Vertical.endpoints_lt _ hκ display_small)

/-! ## Type formers and successors -/

section Formers

variable (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (hν : ν.IsInaccessible)

/-- The display of the level at κ is a κ-small Kan fibration. -/
theorem level_small : KanBelow κ (level hκ).p :=
  ⟨(level hκ).fibration, display_small⟩

/-- The level at κ classifies the maps of discrete Kan complexes whose fibres have cardinality less
than κ. -/
theorem classifiedBy_level {X Y : Kan.{v}} (hX : IsDiscreteSSet X.obj) (hY : IsDiscreteSSet Y.obj)
    (f : X ⟶ Y) (h : Labelled.SmallMap κ f.hom) : ClassifiedBy f (level hκ).universeOf :=
  (kan.classified_iff (display κ) (level hκ).fibrant
    ((fibration_iff _).mp (level hκ).fibration) f).mpr (exists_isPullback hX hY f.hom h)

/-- The display maps of the context extensions of the level at κ are κ-small Kan fibrations. -/
theorem level_small_disp {Γ : Kan.{v}} (A : Γ ⟶ (level hκ).model.Ty) :
    KanBelow κ ((level hκ).model.disp A).hom :=
  KanBelow.baseChange (KanPolynomial.ambient (level hκ).universeOf A) (level_small hκ)

/-- Context extensions of discrete contexts are discrete. -/
theorem isDiscreteSSet_ext {Γ : Kan.{v}} (hΓ : IsDiscreteSSet Γ.obj) (A : Γ ⟶ (level hκ).model.Ty) :
    IsDiscreteSSet ((level hκ).model.ext A).obj :=
  .of_isPullback (KanPolynomial.ambient (level hκ).universeOf A) (isDiscreteSSet_const _) hΓ

/-- The polynomial functor of a level takes discrete Kan complexes to discrete Kan complexes. -/
theorem isDiscreteSSet_ptp {X : Kan.{v}} (hX : IsDiscreteSSet X.obj) :
    IsDiscreteSSet ((level hκ).universeOf.Ptp.obj X).obj :=
  .of_adjunction (isDiscreteSSet_const _) (ssetPiAdjunction _)
    (.of_isPullback (IsPullback.of_hasPullback _ _) hX (isDiscreteSSet_const _))

/-- Π- and Σ-types with domains in the level at κ, families in the level at μ and results in the
level at ν, for κ ≤ ν and μ ≤ ν. The generic maps are maps of discrete Kan complexes, and their
fibres are bounded as for the classifiers (`Classifier.pi_square`, `Classifier.sigma_square`). -/
theorem kanFormers (l : κ ≤ ν) (r : μ ≤ ν) :
    KanFormers (level hκ).toFibrantDisplay (level hμ).toFibrantDisplay
      (level hν).toFibrantDisplay where
  pi_square := by
    apply classifiedBy_level hν (isDiscreteSSet_ptp hκ (isDiscreteSSet_const _))
      (isDiscreteSSet_ptp hκ (isDiscreteSSet_const _))
    rw [map_eq]
    exact (KanBelow.pi_map hν _ _ ((level_small hκ).mono l)
      (KanBelow.baseChange (constantMap_cartesian _ _) ((level_small hμ).mono r))).2
  sigma_square := by
    have hP := isDiscreteSSet_ptp hκ (X := (level hμ).model.Ty) (isDiscreteSSet_const _)
    exact classifiedBy_level hν (isDiscreteSSet_ext hμ (isDiscreteSSet_ext hκ hP _) _) hP _
      (KanBelow.comp hν _ _ ((level_small_disp hμ _).mono r)
        ((level_small_disp hκ _).mono l)).2

/-- The level at μ is a successor of the level at κ, for κ < μ: every set coded at κ is coded at μ,
and so is the set of codes at κ, which has cardinality κ. -/
theorem kanSuccessor (lt : κ < μ) :
    KanSuccessor (level hκ).toFibrantDisplay (level hμ).toFibrantDisplay where
  type_square := classifiedBy_level hμ (isDiscreteSSet_const _) (isDiscreteSSet_const _) _
    ((level_small hκ).mono lt.le).2
  code_square := classifiedBy_level hμ (isDiscreteSSet_const _) isDiscreteSSet_terminal _ fun _ _ ↦
    (Cardinal.mk_subtype_le _).trans_lt ((Cardinal.mk_ord_toType κ).trans_lt lt)

end Formers

/-! ## The towers -/

section Tower

variable {n : ℕ} (κ : ℕ → Cardinal.{v}) (hκ : ∀ i, (κ i).IsInaccessible)
  (mono : StrictMonoOn κ (Set.Iic n))

/-- The discrete universes at inaccessible cardinals `κ i`, strictly increasing on `0, …, n`, as
the levels `0, …, n` of a tower. -/
def tower : KanUniverseTower.{v} n where
  level i := level (hκ i)
  formers i j k hk hik hjk := kanFormers (hκ i) (hκ j) (hκ k)
    (mono.monotoneOn (hik.trans (Nat.le_of_lt_succ hk)) (Nat.le_of_lt_succ hk) hik)
    (mono.monotoneOn (hjk.trans (Nat.le_of_lt_succ hk)) (Nat.le_of_lt_succ hk) hjk)
  successor i hi := kanSuccessor (hκ i) (hκ (i + 1))
    (mono (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i))

/-- The discrete universes at a strictly increasing sequence of inaccessible cardinals, as an
infinite tower. -/
def infiniteTower (K : Cutoffs.{v}) : KanUniverseTower.Infinite.{v} where
  level i := level (K.inaccessible i)
  formers i j k hik hjk := kanFormers (K.inaccessible i) (K.inaccessible j) (K.inaccessible k)
    (K.increasing.monotone hik) (K.increasing.monotone hjk)
  successor i := kanSuccessor (K.inaccessible i) (K.inaccessible (i + 1))
    (K.increasing (Nat.lt_succ_self i))

end Tower

/-! ## The failure of the univalence criterion -/

/-- The display of the discrete universe at an inaccessible κ has no witness semantics: the
two-element set has a code, so the projection to the codes is not injective. -/
theorem isEmpty_witnessSemantics (hκ : κ.IsInaccessible) :
    IsEmpty (WitnessSemantics (display κ)) := by
  apply DiscreteUniverse.isEmpty_witnessSemantics_of_not_injective
  obtain ⟨a, ⟨e⟩⟩ := exists_equiv_Iio (κ := κ) (S := ULift.{v} Bool)
    ((Cardinal.lt_aleph0_of_finite _).trans hκ.aleph0_lt)
  intro h
  have := h (a₁ := ⟨a, e ⟨true⟩⟩) (a₂ := ⟨a, e ⟨false⟩⟩) rfl
  simp at this

/-- The discrete universe at an inaccessible κ does not satisfy the univalence criterion, with any
Π- and Σ-squares into itself. -/
theorem isEmpty_bridge_level (hκ : κ.IsInaccessible)
    (F : KanFormers (level hκ).toFibrantDisplay (level hκ).toFibrantDisplay
      (level hκ).toFibrantDisplay) : IsEmpty (Bridge ((level hκ).ops F)) :=
  ⟨fun B ↦ (isEmpty_witnessSemantics hκ).false B.witnesses⟩

section Tower

variable {n : ℕ} (κ : ℕ → Cardinal.{v}) (hκ : ∀ i, (κ i).IsInaccessible)
  (mono : StrictMonoOn κ (Set.Iic n)) (i : Fin (n + 1))

/-- No level of a discrete tower satisfies the univalence criterion. -/
theorem isEmpty_bridge : IsEmpty (Bridge ((tower κ hκ mono).ops i)) :=
  isEmpty_bridge_level (hκ i) _

/-- No level of an infinite discrete tower satisfies the univalence criterion. -/
theorem isEmpty_bridge_infinite (K : Cutoffs.{v}) (i : ℕ) :
    IsEmpty (Bridge ((infiniteTower K).ops i)) :=
  isEmpty_bridge_level (K.inaccessible i) _

/-- At no level of a discrete tower does the comparison defined by identity elimination, from the
paths of codes to the interpreted type of equivalences, have bi-inverse data over the pairs of
codes. So the hypothesis of `Bridge.univalence` cannot be dropped. -/
theorem isEmpty_univalence :
    let M := (tower κ hκ mono).ops i
    IsEmpty (Labelled.BiInverse M.codePaths.p (M.p M.interpretation.equivCode)
      M.comparison.hom) :=
  not_nonempty_iff.mp fun ua ↦
    ((Operations.nonempty_bridge_iff _).mpr ua).elim (isEmpty_bridge κ hκ mono i).false

end Tower

/-! ## A discrete tower without hypotheses -/

/-- The discrete tower at the cutoffs `univCutoff`, of the length that HoTTLean's syntax needs. It
has no hypotheses. -/
def univTower : KanUniverseTower.{4} univMax :=
  tower univCutoff univCutoff_inaccessible univCutoff_strictMonoOn

/-- There is a tower of length `univMax` whose level 0 does not satisfy the univalence criterion.
It has every field of `KanUniverseTower`: the endpoint squares, the Π- and Σ-squares into every
level above both inputs, and the successor squares. So the criterion does not follow from the
interface. -/
theorem exists_isEmpty_bridge : ∃ T : KanUniverseTower.{4} univMax, IsEmpty (Bridge (T.ops 0)) :=
  ⟨univTower, isEmpty_bridge _ _ _ 0⟩

/-- The univalence criterion at level 0 is independent of the interface of towers: at the cutoffs
`univCutoff`, the tower of the direct classifiers satisfies it (`Direct.bridgeAt`) and the discrete
tower does not. -/
theorem bridge_independent :
    (∃ T : KanUniverseTower.{4} univMax, Nonempty (Bridge (T.ops 0))) ∧
      ∃ T : KanUniverseTower.{4} univMax, IsEmpty (Bridge (T.ops 0)) :=
  ⟨⟨.ofClassifiers univCutoff univCutoff_inaccessible univCutoff_strictMonoOn
      fun i ↦ Direct.classifier (univCutoff i) (univCutoff_inaccessible i),
    ⟨Direct.bridgeAt (univCutoff_inaccessible 0)⟩⟩, exists_isEmpty_bridge⟩

/-- HoTTLean's interpretation without constants in the discrete tower `univTower` is sound
(`KanUniverseTower.core_sound`). So a tower that does not satisfy the univalence criterion still
interprets the syntax with its Π-, Σ- and identity types and its universes. -/
theorem univTower_sound (χ : Type*) :
    Sound (Interpretation.empty χ univTower.toUHomSeq) (noAxioms χ) :=
  univTower.core_sound χ

end SimplicialHoTT.DiscreteTower
