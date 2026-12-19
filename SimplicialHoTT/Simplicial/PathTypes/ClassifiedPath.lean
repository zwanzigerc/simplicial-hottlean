/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.PathTypes.SimplicialCylinder
import SimplicialHoTT.Simplicial.PathTypes.VerticalFibration

/-!
# HoTTLean path types from a classified vertical path fibration

A path in a fibre is represented by a map to the object of vertical paths (`Vertical.pack`,
`Vertical.run`). Let `U` be a universe in simplicial sets, with a pullback square exhibiting the
endpoint map of the vertical paths of `U.tp` as a pullback of `U.tp`. The classifying pullback
then identifies paths with terms of the code obtained by applying the classifying map to their
endpoints. This gives HoTTLean path types for the cylinder `X ⊗ Δ[1]` (`classifiedPath`), with all
their equations, including stability under substitution, holding strictly. The square has the form
of the path types of Awodey–Hua (Definition 2.3), with the object of vertical paths as the
relative path object.

These path types, with the cleavages of `SimplicialHoTT.Simplicial.PathTypes.SimplicialCylinder`,
which are stable under reindexing and normal, are what HoTTLean's `PathType.polymorphicIdElim`
turns into J with strict substitution and computation rules.

## Main definitions

* `Vertical.pack`, `Vertical.run`: vertical homotopies as maps to the object of vertical paths,
  and back.
* `classifiedPath`: path types from a classifying square for vertical paths.

## References

* S. Awodey, J. Hua, *Path types in algebraic type theory*, arXiv:2601.06567.
-/

noncomputable section
universe v
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Model Model.UnstructuredUniverse SSet SimplicialHoTT.Labelled.RelativePath
open scoped Simplicial

namespace SimplicialHoTT

namespace Vertical

variable {E B T D : SSet.{v}} (p : E ⟶ B)

/-- Evaluate a family of vertical paths on the simplicial interval. -/
def run (z : T ⟶ paths p) : T ⊗ Δ[1] ⟶ E :=
  z ▷ Δ[1] ≫ trace p (𝟙 E)

lemma run_zero (z : T ⟶ paths p) :
    ι₀ ≫ run p z = z ≫ endpoints p ≫ pullback.fst p p := by
  rw [run, ι₀_comp_assoc, trace_zero, Category.comp_id, endpoints_fst]

lemma run_one (z : T ⟶ paths p) :
    ι₁ ≫ run p z = z ≫ endpoints p ≫ pullback.snd p p := by
  rw [run, ι₁_comp_assoc, endpoints_snd]
  rfl

lemma run_over (z : T ⟶ paths p) :
    run p z ≫ p = fst T Δ[1] ≫ z ≫ endpoints p ≫ pullback.fst p p ≫ p := by
  rw [run, Category.assoc, trace_over, whiskerRight_fst_assoc, Category.id_comp,
    endpoints_fst_assoc]

/-- Represent a vertical homotopy by a map to the relative path object. -/
def pack {A : T ⟶ B} (H : T ⊗ Δ[1] ⟶ E) (h : H ≫ p = fst T Δ[1] ≫ A) :
    T ⟶ paths p :=
  Labelled.RelativePath.mk (q := p) (f := 𝟙 E) (ι₀ ≫ H) H
    (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.assoc, h, ι₀_fst_assoc])

lemma run_pack {A : T ⟶ B} (H : T ⊗ Δ[1] ⟶ E) (h : H ≫ p = fst T Δ[1] ≫ A) :
    run p (pack p H h) = H :=
  mk_trace

lemma pack_run {A : T ⟶ B} (z : T ⟶ paths p) (h : run p z ≫ p = fst T Δ[1] ≫ A) :
    pack p (run p z) h = z := by
  apply Labelled.RelativePath.ext
  · rw [pack, mk_source, run_zero, endpoints_fst]
  · exact run_pack p _ h

lemma pack_comp (σ : D ⟶ T) {A : T ⟶ B} (H : T ⊗ Δ[1] ⟶ E)
    (h : H ≫ p = fst T Δ[1] ≫ A) :
    pack p (A := σ ≫ A) (σ ▷ Δ[1] ≫ H)
      (by rw [Category.assoc, h, whiskerRight_fst_assoc]) = σ ≫ pack p H h := by
  apply Labelled.RelativePath.ext
  · rw [pack, pack, mk_source, Category.assoc, mk_source, ι₀_comp_assoc]
  · rw [pack, pack, mk_trace, comp_whiskerRight_assoc, mk_trace]

lemma pack_endpoints {A : T ⟶ B} (H : T ⊗ Δ[1] ⟶ E) (h : H ≫ p = fst T Δ[1] ≫ A)
    {a b : T ⟶ E} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b) (h₂ : a ≫ p = b ≫ p) :
    pack p H h ≫ endpoints p = pullback.lift a b h₂ := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpoints_fst, pullback.lift_fst, pack, mk_source, h₀]
  · rw [Category.assoc, endpoints_snd, pullback.lift_snd, pack, mk_target, h₁]

end Vertical

open Vertical

/-- A classifying square for vertical paths gives strictly stable path types. The square `sq`
exhibits the endpoint map of the vertical paths of `U.tp` as the pullback of `U.tp` along `χ`. The
path type of `a` and `b` is `χ` applied to the pair of endpoints `(a, b)`; a vertical homotopy is
packed into a vertical path and sent to a term by `t`, and a term of the path type is unpacked
through the pullback square. -/
def classifiedPath (U : UnstructuredUniverse SSet.{v}) (χ : pullback U.tp U.tp ⟶ U.Ty)
    (t : paths U.tp ⟶ U.Tm) (sq : IsPullback t (endpoints U.tp) U.tp χ) :
    PathType cylinder U where
  Path a b ha hb := pullback.lift a b (ha.trans hb.symm) ≫ χ
  Path_comp {Γ Δ} σ {A} a b ha hb := by
    refine Eq.trans ?_ (Category.assoc σ _ χ)
    apply congrArg (· ≫ χ)
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  path H h := pack U.tp H h ≫ t
  path_comp {Γ Δ} σ {A} H h := by
    exact (congrArg (· ≫ t) (pack_comp U.tp σ H h)).trans (Category.assoc σ _ t)
  path_tp a b H h h₀ h₁ := by
    rw [Category.assoc, sq.w, ← Category.assoc]
    exact congrArg (· ≫ χ) (pack_endpoints U.tp H h h₀ h₁ _)
  unpath a b ha hb z hz := run U.tp (sq.lift z (pullback.lift a b (ha.trans hb.symm)) hz)
  unpath_tp a b ha hb z hz := by
    refine (run_over U.tp _).trans ?_
    rw [← Category.assoc (sq.lift ..), sq.lift_snd, pullback.lift_fst_assoc, ha]
    rfl
  δ0_unpath a b ha hb z hz := by
    change ι₀ ≫ run U.tp _ = a
    rw [run_zero, ← Category.assoc, sq.lift_snd, pullback.lift_fst]
  δ1_unpath a b ha hb z hz := by
    change ι₁ ≫ run U.tp _ = b
    rw [run_one, ← Category.assoc, sq.lift_snd, pullback.lift_snd]
  unpath_path a b H h h₀ h₁ := by
    refine Eq.trans ?_ (run_pack U.tp H h)
    apply congrArg (run U.tp)
    apply sq.hom_ext
    · exact sq.lift_fst ..
    · rw [sq.lift_snd]
      exact (pack_endpoints U.tp H h h₀ h₁ _).symm
  path_unpath a b ha hb z hz := by
    erw [pack_run, sq.lift_fst]

end SimplicialHoTT
