/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.SimplicialUnivalence

/-!
# The actual fibre of `W` over a given interpreted function

For a bridge `B` with witness object `W` and a function term `f` from `A` to `C`, terms of the
interpreted `isEquiv₀₀ f` correspond to the maps `Γ ⟶ W` over the pair of types whose decoded map
is the map decoded from `f`: the fibre of `W` over `f`, with every choice of both inverses and
both homotopies. The correspondence agrees with `Interpretation.compare` on pairs.

## Main definitions

* `Bridge.isEquivFibre`: terms of the interpreted `isEquiv₀₀ f` correspond to the maps into `W`
  over `f`.

## Main results

* `Bridge.isEquivFibre_val`: the map into `W` assigned to a term `z` is the comparison of the pair
  `(f, z)`.
-/

noncomputable section
open CategoryTheory Limits SimplicialHoTT.ClanPresentation HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Bridge
universe v

private def fibre {X : Type*} {Y : X → Type*} {Z : Type*} (e : Z ≃ Σ x : X, Y x) (x : X) :
    Y x ≃ {z : Z // (e z).1 = x} where
  toFun y := ⟨e.symm ⟨x, y⟩, by rw [Equiv.apply_symm_apply]⟩
  invFun z := z.property ▸ (e z.val).2
  left_inv y := by
    change Eq.rec (motive := fun a _ => Y a) (e (e.symm ⟨x, y⟩)).2 _ = y
    generalize_proofs h
    revert h
    rw [Equiv.apply_symm_apply]
    exact fun _ => rfl
  right_inv z := by
    apply Subtype.ext
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact (show ∀ (w : Σ t : X, Y t) (h : w.1 = x),
      (⟨x, h ▸ w.2⟩ : Σ t : X, Y t) = w from by
        rintro ⟨a, b⟩ h
        change a = x at h
        subst a
        rfl) (e z.val) z.property

variable {M : Operations.{v}} (B : Bridge M) {Γ : Kan.{v}} (A C : M.Ty Γ)
  (f : M.Tm (M.arr A C))

/-- The fibre over `f` includes every choice of both inverses and both homotopies. -/
def isEquivFibre :
    M.Tm (M.isEquivCode A C f) ≃
    {w : {r : Γ.obj ⟶ B.witnesses.W // r ≫ B.witnesses.pair = prod.lift A.hom C.hom} //
      (B.witnesses.decode (M.square A) (M.square C) w).1 = (M.readMap A C f).val} :=
  (M.readIsEquiv A C f).trans (fibre (B.witnesses.decode (M.square A) (M.square C)) _)

theorem isEquivFibre_val (z : M.Tm (M.isEquivCode A C f)) :
    (B.isEquivFibre A C f z).val =
      M.interpretation.compare B.witnesses A C ((M.split A C).symm ⟨f, z⟩) := by
  change (B.witnesses.decode _ _).symm _ =
    (B.witnesses.decode _ _).symm (M.readEquiv A C _)
  rw [M.readEquiv_pair]

end SimplicialHoTT.Bridge
