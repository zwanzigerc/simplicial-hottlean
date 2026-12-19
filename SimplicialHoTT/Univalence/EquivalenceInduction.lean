/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.EquivContract

/-!
# Equivalence induction from interpreted univalence

For operations `M`, the identity-equivalence map `Operations.identityEquivalence` takes each code
to its identity equivalence, an element of the total space of the interpreted type of
equivalences over pairs of codes. It is split by the source projection
`Operations.equivalenceSource`. Assume univalence in the form of bi-inverse data `ua` over pairs
of codes for the comparison map defined by identity elimination. Univalence makes the
identity-equivalence map a weak equivalence; since it has a retraction, it is also a
monomorphism, hence anodyne, so it admits elimination into every Kan fibration with strict
computation at identities. The same holds with a dependent family of parameters over the
equivalence.

## Main definitions

* `Operations.identityEquivalence`, `Operations.equivalenceSource`: the identity equivalence of
  each code, and the source code of each equivalence.
* `Operations.equivalenceInduction`: given `ua`, a section of a Kan fibration over the
  interpreted equivalences extending a given lift of the identity-equivalence map.
* `Operations.equivalenceInductionWith`: the same for a Kan fibration over a dependent family of
  parameters.

## Main results

* `Operations.identityEquivalence_weak`, `Operations.equivalenceSource_weak`: given `ua`, both
  maps are weak equivalences.
* `Operations.equivalenceSource_fibration`: the source projection is a Kan fibration.
* `Operations.identityEquivalence_anodyne`, `Operations.identityEquivalence_parameters_anodyne`:
  given `ua`, the identity-equivalence map and its pullback along any Kan fibration are anodyne.
* `Operations.equivalenceInduction_id`, `Operations.equivalenceInductionWith_id`: the strict
  computation rules at identity equivalences.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v

private theorem section_anodyne {A B : SSet.{v}} (j : A ⟶ B) (r : B ⟶ A)
    (w : j ≫ r = 𝟙 A) [WeakEquivalence r] : SSet.anodyneExtensions j := by
  rw [← SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff]
  exact ⟨(SSet.modelCategoryQuillen.cofibration_iff _).mpr (mono_of_mono_fac w),
    weakEquivalence_of_postcomp_of_fac w⟩

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- A section of a trivial fibration stays anodyne under base change
along any fibration. Both graphs below split the same trivial fibration.
Lifting along the first graph pushes the second into the pullback. -/
private theorem section_pullback_anodyne {A B E : SSet.{v}} (j : A ⟶ B) (r : B ⟶ A)
    (w : j ≫ r = 𝟙 A) [Fibration r] [WeakEquivalence r] (p : E ⟶ B) [Fibration p] :
    SSet.anodyneExtensions (pullback.snd j p) := by
  let a := pullback.lift (𝟙 E) p (show 𝟙 E ≫ (p ≫ r) = p ≫ r from Category.id_comp _)
  let b := pullback.lift (𝟙 E) (p ≫ r ≫ j)
    (show 𝟙 E ≫ (p ≫ r) = (p ≫ r ≫ j) ≫ r by simp [w])
  let π := pullback.fst (p ≫ r) r
  have ha := section_anodyne a π (pullback.lift_fst _ _ _)
  have : HasLiftingProperty a p := ha p (mem_fibrations _)
  have sq : CommSq (𝟙 E) a p (pullback.snd (p ≫ r) r) :=
    ⟨(Category.id_comp p).trans (pullback.lift_snd _ _ _).symm⟩
  let t := pullback.snd j p
  have e : t ≫ b = t ≫ a := by
    apply pullback.hom_ext
    · simp [a, b]
    · have h : t ≫ p = pullback.fst j p ≫ j := pullback.condition.symm
      dsimp [a, b]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc t p, h, Category.assoc, ← Category.assoc j, w, Category.id_comp]
  let u := pullback.lift (p ≫ r) (b ≫ sq.lift) (show (p ≫ r) ≫ j = (b ≫ sq.lift) ≫ p by
    rw [Category.assoc, Category.assoc, sq.fac_right]
    exact (pullback.lift_snd _ _ _).symm)
  have hu : u ≫ t = b ≫ sq.lift := pullback.lift_snd _ _ _
  have : Mono t := by
    have : Mono j := mono_of_mono_fac w
    exact (IsPullback.of_hasPullback j p).mono_snd_of_mono
  have htu : t ≫ u = 𝟙 _ := by
    apply (cancel_mono t).mp
    rw [Category.assoc, hu, ← Category.assoc, e, Category.assoc, sq.fac_left,
      Category.comp_id, Category.id_comp]
  have ret : RetractArrow t (b ≫ sq.lift) :=
    { i := Arrow.homMk t (𝟙 _) (by
        dsimp
        rw [← Category.assoc, e, Category.assoc, sq.fac_left])
      r := Arrow.homMk u (𝟙 _) (by simp [hu])
      retract := by ext <;> simp [htu] }
  have : WeakEquivalence a := weakEquivalence_of_postcomp_of_fac
    (show a ≫ π = 𝟙 E from pullback.lift_fst _ _ _)
  have : WeakEquivalence b := weakEquivalence_of_postcomp_of_fac
    (show b ≫ π = 𝟙 E from pullback.lift_fst _ _ _)
  have : WeakEquivalence sq.lift := weakEquivalence_of_precomp_of_fac sq.fac_left
  rw [← SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff]
  exact ⟨(SSet.modelCategoryQuillen.cofibration_iff _).mpr (show Mono t from inferInstance),
    (weakEquivalence_iff _).mpr ((weakEquivalences _).of_retract ret (mem_weakEquivalences _))⟩

variable (M : Operations.{v})

/-- The total space of the interpreted dependent sum of equivalences. -/
abbrev equivalences := M.X M.interpretation.equivCode

/-- The equivalence induced by reflexivity via the interpreted comparison. -/
def identityEquivalence : M.D.ambient.Ty ⟶ M.equivalences :=
  M.codePaths.ι ≫ M.comparison.hom

/-- The source code of each equivalence: the display map of the interpreted type of equivalences
to pairs of codes, followed by the first projection. -/
def equivalenceSource : M.equivalences ⟶ M.D.ambient.Ty :=
  M.p M.interpretation.equivCode ≫ prod.fst

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem identityEquivalence_source :
    M.identityEquivalence ≫ M.equivalenceSource = 𝟙 _ := by
  unfold identityEquivalence equivalenceSource
  rw [Category.assoc, ← Category.assoc M.comparison.hom, M.comparison_over]
  simp [PrepathObject.p]

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
theorem identityEquivalence_term :
    M.identityEquivalence ≫ M.x M.interpretation.equivCode =
      (M.identityPair (𝟙 M.U.Ty)).val.hom := by
  unfold identityEquivalence
  rw [Category.assoc]
  have w : M.comparison.hom ≫ M.x M.interpretation.equivCode = M.toEquivTerm.val.hom :=
    congrArg (fun t => t.hom) M.comparison_var
  rw [w]
  exact congrArg (fun t => t.hom) M.toEquivTerm_refl

variable (ua : Labelled.BiInverse M.codePaths.p (M.p M.interpretation.equivCode)
  M.comparison.hom)

include ua in
theorem identityEquivalence_weak : WeakEquivalence M.identityEquivalence := by
  have : Fibration M.codePaths.p := M.codePaths_good.fibration_p
  have : Fibration (M.p M.interpretation.equivCode) :=
    (fibration_iff _).mpr (kan.baseChange (M.square _) ((fibration_iff _).mp M.D.fib))
  unfold identityEquivalence
  exact (weakEquivalence_iff _).mpr ((weakEquivalences _).comp_mem _ _
    ((weakEquivalence_iff _).mp M.codePaths.weakEquivalence_ι)
    ((weakEquivalence_iff _).mp ua.weakEquivalence))

include ua in
theorem equivalenceSource_weak : WeakEquivalence M.equivalenceSource := by
  have := M.identityEquivalence_weak ua
  exact weakEquivalence_of_precomp_of_fac M.identityEquivalence_source

theorem equivalenceSource_fibration : Fibration M.equivalenceSource := by
  have : IsFibrant M.D.ambient.Ty := M.D.closed.types
  have : Fibration (M.p M.interpretation.equivCode) :=
    (fibration_iff _).mpr (kan.baseChange (M.square _) ((fibration_iff _).mp M.D.fib))
  unfold equivalenceSource
  infer_instance

include ua in
theorem identityEquivalence_anodyne :
    SSet.anodyneExtensions (M.codePaths.ι ≫ M.comparison.hom) := by
  have := M.equivalenceSource_weak ua
  exact section_anodyne _ _ M.identityEquivalence_source

include ua in
theorem identityEquivalence_parameters_anodyne {E : SSet.{v}}
    (p : E ⟶ M.equivalences) [Fibration p] :
    SSet.anodyneExtensions (pullback.snd M.identityEquivalence p) := by
  have := M.equivalenceSource_weak ua
  have := M.equivalenceSource_fibration
  exact section_pullback_anodyne _ _ M.identityEquivalence_source p

private theorem extend_section {A B Y : SSet.{v}} {j : A ⟶ B}
    (hj : SSet.anodyneExtensions j) (q : Y ⟶ B) [Fibration q]
    (d : A ⟶ Y) (hd : d ≫ q = j) :
    ∃ t : B ⟶ Y, t ≫ q = 𝟙 B ∧ j ≫ t = d := by
  have : HasLiftingProperty j q := hj q (mem_fibrations _)
  have sq : CommSq d j q (𝟙 B) := ⟨hd.trans (Category.comp_id j).symm⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

section
variable {Y : SSet.{v}} (q : Y ⟶ M.equivalences) [Fibration q]
  (d : M.D.ambient.Ty ⟶ Y) (hd : d ≫ q = M.identityEquivalence)

/-- Equivalence induction for a family over the interpreted equivalences. -/
def equivalenceInduction : M.equivalences ⟶ Y :=
  (extend_section (M.identityEquivalence_anodyne ua) q d hd).choose

@[reassoc] theorem equivalenceInduction_over :
    M.equivalenceInduction ua q d hd ≫ q = 𝟙 _ :=
  (extend_section (M.identityEquivalence_anodyne ua) q d hd).choose_spec.1

/-- Strict computation on the identity equivalence. -/
@[reassoc] theorem equivalenceInduction_id :
    M.identityEquivalence ≫ M.equivalenceInduction ua q d hd = d :=
  (extend_section (M.identityEquivalence_anodyne ua) q d hd).choose_spec.2
end

section
variable {E Y : SSet.{v}} (p : E ⟶ M.equivalences) [Fibration p] (q : Y ⟶ E)
  [Fibration q] (d : pullback M.identityEquivalence p ⟶ Y)
  (hd : d ≫ q = pullback.snd M.identityEquivalence p)

/-- Equivalence induction with a dependent parameter over each equivalence. -/
def equivalenceInductionWith : E ⟶ Y :=
  (extend_section (M.identityEquivalence_parameters_anodyne ua p) q d hd).choose

@[reassoc] theorem equivalenceInductionWith_over :
    M.equivalenceInductionWith ua p q d hd ≫ q = 𝟙 _ :=
  (extend_section (M.identityEquivalence_parameters_anodyne ua p) q d hd).choose_spec.1

/-- Strict computation simultaneously for all parameters over identities. -/
@[reassoc] theorem equivalenceInductionWith_id :
    pullback.snd M.identityEquivalence p ≫ M.equivalenceInductionWith ua p q d hd = d :=
  (extend_section (M.identityEquivalence_parameters_anodyne ua p) q d hd).choose_spec.2
end

end SimplicialHoTT.Operations
