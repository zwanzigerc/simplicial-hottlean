/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.RightExtension

/-!
# Uniform normal lifting for ordinary Kan fibrations

For an ordinary Kan fibration `p : X ⟶ Y`, this module constructs path lifts that satisfy the
lifting conditions of Awodey and Hua's path types: `p` is a Hurewicz fibration (Awodey–Hua,
Definition 2.4) with a normal lifting operation, which sends constant paths to constant paths
(Definition 2.5), and the chosen lifts are stable under reindexing of the context. Use the existing
relative mapping path with terminal base (`problems p`) to represent all lifting problems, and solve
one problem relative to constant paths (`exists_generic`). Every chosen lift `pathLift` restricts
that one generic lift. The interval is on the right, in the convention of Mathlib's SSet.

These lifts give the normal cleavage of `SimplicialHoTT.Simplicial.PathTypes.SimplicialCylinder`,
from which HoTTLean's `PathType.polymorphicIdElim` obtains J's substitution and computation rules
as strict equations.

## Main definitions

* `Labelled.NormalLift.problems`: the object of all path-lifting problems for `p`.
* `Labelled.NormalLift.pathLift`: the chosen lift of a path starting at a given point.

## Main results

* `Labelled.NormalLift.start`, `Labelled.NormalLift.over`: the chosen lift starts at the given
  point and lies over the given path.
* `Labelled.NormalLift.uniform`: chosen lifts are stable under reindexing of the context.
* `Labelled.NormalLift.normal`: the chosen lift of a constant path is constant.

## Implementation notes

"Uniform" means stability under reindexing of the context, the condition of HoTTLean's
`Hurewicz.IsUniform`, which Awodey–Hua describe as stability under substitution: the chosen lifts
against the end inclusions `ι₀ : T ⟶ T ⊗ Δ[1]` commute with reindexing along maps `U ⟶ T`, and
are not required to commute with other maps between lifting problems. This is not a uniform
fibration structure in the sense of Awodey, which gives lifts against the pushout products of
cofibrations with the endpoints of the interval, stable under pullback of the cofibrations; no
such structure is constructed in this package.

## References

* S. Awodey, J. Hua, *Path types in algebraic type theory*, arXiv:2601.06567.
* S. Awodey, *Cartesian cubical model categories*, arXiv:2305.00893.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled.NormalLift
variable {X Y B T U : SSet.{u}}

/-- Generalize the initial endpoint extension in `SimplicialHoTT.Simplicial.Homotopy.RightExtension`
to arbitrary base paths. -/
private theorem fillUnder (i : T ⟶ U) [Mono i] (q : Y ⟶ B) [Fibration q] (a : U ⟶ Y)
    (H : T ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = i ≫ a)
    (b : U ⊗ Δ[1] ⟶ B) (hb : ι₀ ≫ b = a ≫ q) (ho : H ≫ q = i ▷ Δ[1] ≫ b) :
    ∃ K : U ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = a ∧ K ≫ q = b ∧ i ▷ Δ[1] ≫ K = H := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 0].ι
  have hP := anodyneExtensions_pushoutObjObjι P (.horn_ι 0)
  have : HasLiftingProperty P.ι q := hP _ (mem_fibrations q)
  have vertex (W : SSet.{u}) : W ◁ Λ[1, 0].ι = fst _ _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [horn_one_ι_eq_const, comp_const])
  let φ : P.pt ⟶ Y := P.isPushout.desc (fst _ _ ≫ a) H (by
    change i ▷ (Λ[1, 0] : SSet.{u}) ≫ fst _ _ ≫ a = T ◁ Λ[1, 0].ι ≫ H
    rw [vertex, Category.assoc, h₀, whiskerRight_fst_assoc])
  have hl : P.inl ≫ φ = fst _ _ ≫ a := P.isPushout.inl_desc _ _ _
  have hr : P.inr ≫ φ = H := P.isPushout.inr_desc _ _ _
  have sq : CommSq φ P.ι q b := by
    refine ⟨P.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hl, Category.assoc, P.inl_ι_assoc]
      change _ = U ◁ Λ[1, 0].ι ≫ b
      rw [vertex, Category.assoc, hb]
    · rw [← Category.assoc, hr, ho, P.inr_ι_assoc]
      rfl
  refine ⟨sq.lift, ?_, sq.fac_right, ?_⟩
  · have e : U ◁ Λ[1, 0].ι ≫ sq.lift = fst _ _ ≫ a := by
      rw [show U ◁ Λ[1, 0].ι = P.inl ≫ P.ι from P.inl_ι.symm, Category.assoc, sq.fac_left, hl]
    rw [vertex, Category.assoc] at e
    have l := congrArg (lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U ≫ isoHornOneZero.hom) ≫ ·) e
    simpa only [lift_fst_assoc, lift_fst, Category.id_comp] using l
  · rw [show i ▷ Δ[1] = P.inr ≫ P.ι from P.inr_ι.symm, Category.assoc, sq.fac_left, hr]

open RelativePath

variable (p : X ⟶ Y)
/-- The object of all path-lifting problems for `p`: a simplex of `X` with a path in `Y` starting
at its image. It is the relative mapping path object of `p` over the map from `Y` to the terminal
object. -/
abbrev problems := obj (terminal.from Y) p

/-- The classifying map of the lifting problem given by `x : T ⟶ X` and a homotopy
`H : T ⊗ Δ[1] ⟶ Y` that starts at `x ≫ p`. -/
def problem (x : T ⟶ X) (H : T ⊗ Δ[1] ⟶ Y) (h : ι₀ ≫ H = x ≫ p) :
    T ⟶ problems p :=
  RelativePath.mk x H h (terminalIsTerminal.hom_ext _ _)

/-- The constant problems: each point `x` of `X` with the constant path at its image `p x`. -/
def constant : X ⟶ problems p :=
  problem p (𝟙 X) (fst X Δ[1] ≫ p) (by simp)

lemma constant_source : constant p ≫ source (terminal.from Y) p = 𝟙 X := by
  unfold constant problem; rw [mk_source]

lemma constant_trace : constant p ▷ Δ[1] ≫ trace (terminal.from Y) p = fst X Δ[1] ≫ p := by
  unfold constant problem; rw [mk_trace]

/-- One lift over the object of all problems, fixed on the constant ones. -/
theorem exists_generic [Fibration p] :
    ∃ K : problems p ⊗ Δ[1] ⟶ X,
      ι₀ ≫ K = source (terminal.from Y) p ∧ K ≫ p = trace (terminal.from Y) p ∧
        constant p ▷ Δ[1] ≫ K = fst X Δ[1] := by
  have : Mono (constant p) := mono_of_mono_fac (constant_source p)
  exact fillUnder (constant p) p (source (terminal.from Y) p) (fst X Δ[1])
    ((ι₀_fst X).trans (constant_source p).symm) (trace (terminal.from Y) p)
    (trace_zero _ _) (constant_trace p).symm

variable [Fibration p] (x : T ⟶ X) (H : T ⊗ Δ[1] ⟶ Y) (h : ι₀ ≫ H = x ≫ p)

/-- The chosen lift of the homotopy `H`, starting at `x`: the restriction of the generic lift of
`exists_generic` along the classifying map `problem p x H h`. Every lift is obtained by
restricting the same generic one. -/
def pathLift (h : ι₀ ≫ H = x ≫ p) : T ⊗ Δ[1] ⟶ X :=
  problem p x H h ▷ Δ[1] ≫ (exists_generic p).choose

/-- The chosen lift starts at `x`. -/
theorem start : ι₀ ≫ pathLift p x H h = x := by
  rw [pathLift, ι₀_comp_assoc, (exists_generic p).choose_spec.1, problem, mk_source]

/-- The chosen lift lies over `H`. -/
theorem over : pathLift p x H h ≫ p = H := by
  rw [pathLift, Category.assoc, (exists_generic p).choose_spec.2.1, problem, mk_trace]

/-- Uniformity, in the sense of stability under reindexing of the context: the chosen lift of the
problem reindexed along `i : U ⟶ T` is the reindexed chosen lift. This is the condition of
HoTTLean's `Hurewicz.IsUniform`, not a uniform fibration structure in the sense of Awodey (see the
implementation notes of this module). -/
theorem uniform (i : U ⟶ T) :
    pathLift p (i ≫ x) (i ▷ Δ[1] ≫ H) (by rw [ι₀_comp_assoc, h, Category.assoc]) =
      i ▷ Δ[1] ≫ pathLift p x H h := by
  unfold pathLift
  conv_rhs => rw [← Category.assoc, ← comp_whiskerRight]
  congr 2
  apply RelativePath.ext
  · rw [problem, problem, mk_source, Category.assoc, mk_source]
  · rw [problem, problem, mk_trace, comp_whiskerRight, Category.assoc, mk_trace]

/-- Normality: if `H` is constant along the interval, `H = fst ≫ a`, the chosen lift is the
constant homotopy at `x`. -/
theorem normal (a : T ⟶ Y) (ha : H = fst T Δ[1] ≫ a) :
    pathLift p x H h = fst T Δ[1] ≫ x := by
  have e : a = x ≫ p := by rw [← h, ha, ι₀_fst_assoc]
  have d : problem p x H h = x ≫ constant p := by
    apply RelativePath.ext
    · rw [problem, mk_source, Category.assoc, constant_source, Category.comp_id]
    · rw [problem, mk_trace, comp_whiskerRight, Category.assoc, constant_trace,
        whiskerRight_fst_assoc, ha, e]
  rw [pathLift, d, comp_whiskerRight, Category.assoc, (exists_generic p).choose_spec.2.2,
    whiskerRight_fst]

end SimplicialHoTT.Labelled.NormalLift
