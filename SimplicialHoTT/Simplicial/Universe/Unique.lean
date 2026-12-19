/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Universe.Classification

/-!
# Uniqueness of a classifying square with fixed fibre labels

A classifying square for a map `p` is a pullback square from `p` to the projection of the
universal family `El κ L`. It assigns a label to every simplex of the domain of `p`. A map into
the universe is determined by the family it classifies, and two classifying squares for `p` that
assign the same labels are equal: the labels determine the supports of the classified family and,
on them, the action of the simplicial operators, while both actions fix every unused label.

## Main definitions

* `readLabel`: the label carried by a simplex of the total space of `El κ L`.

## Main results

* `decode_injective`: a map into `universeSet κ L` is determined by the family it classifies.
* `unique_with_labels`: two classifying squares for the same map that assign the same labels are
  equal.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

/-- The label carried by a simplex of the universal total space. -/
def readLabel (κ : Cardinal.{u}) {L : Type u} {n : SimplexCategoryᵒᵖ}
    (x : (El κ L).total.obj n) : L := x.val.2

variable {κ : Cardinal.{u}} {L : Type u} {X B : SSet.{u}}
  {p : X ⟶ B} {χ ψ : B ⟶ universeSet κ L} {t : X ⟶ (El κ L).total}

/-- A map into the universe is determined by the family it classifies. Each simplex of a
classifying map can be recovered by restricting the decoded family to the corresponding simplex
of the base. -/
theorem decode_injective :
    Function.Injective (fun f : B ⟶ universeSet κ L => (El κ L).reindex f) := by
  intro χ ψ h
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  change (El κ L).reindex χ = (El κ L).reindex ψ at h
  have e := congrArg (fun F : Family B L =>
    F.reindex ((SSet.yonedaEquiv (X := B) (n := n.unop)).symm b)) h
  rw [Family.reindex_comp, Family.reindex_comp, decode_simplex, decode_simplex,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e
  exact Subtype.ext e

private theorem code_of_square (h : IsPullback t p (El κ L).proj χ)
    {n} (x : X.obj n) :
    (t.app n x).val.1 = χ.app n (p.app n x) :=
  congrArg (fun f : X ⟶ universeSet κ L => f.app n x) h.w

private theorem mem_of_square_iff (h : IsPullback t p (El κ L).proj χ)
    (n) (b : B.obj n) (l : L) :
    l ∈ ((El κ L).reindex χ).supp n b ↔
      ∃ x : X.obj n, p.app n x = b ∧ readLabel κ (t.app n x) = l := by
  constructor
  · intro hl
    obtain ⟨x, ht, hp⟩ := Types.exists_of_isPullback (h.app n) ⟨(χ.app n b, l), hl⟩ b rfl
    exact ⟨x, hp, congrArg (readLabel κ) ht⟩
  · rintro ⟨x, rfl, rfl⟩
    change _ ∈ (El κ L).supp n (χ.app n (p.app n x))
    rw [← code_of_square h x]
    exact (t.app n x).property

private theorem act_of_square (h : IsPullback t p (El κ L).proj χ)
    {n m} (i : n ⟶ m) (x : X.obj n) :
    ((El κ L).reindex χ).act i (p.app n x) (readLabel κ (t.app n x)) =
      readLabel κ (t.app m (X.map i x)) := by
  change (El κ L).act i (χ.app n (p.app n x)) _ = _
  rw [← code_of_square h x, t.naturality_apply]
  rfl

/-- Prescribing the labels of all simplices determines both maps of a
classifying square. On unused labels both actions are the identity. -/
theorem unique_with_labels (κ : Cardinal.{u}) {L : Type u} {X B : SSet.{u}}
    (p : X ⟶ B) {χ ψ : B ⟶ universeSet κ L} {t s : X ⟶ (El κ L).total}
    (h : IsPullback t p (El κ L).proj χ) (g : IsPullback s p (El κ L).proj ψ)
    (hl : ∀ n (x : X.obj n), readLabel κ (t.app n x) = readLabel κ (s.app n x)) :
    χ = ψ ∧ t = s := by
  have hs : ((El κ L).reindex χ).supp = ((El κ L).reindex ψ).supp := by
    funext n b
    apply Set.ext
    intro l
    simp only [mem_of_square_iff h, mem_of_square_iff g, hl]
  have e : χ = ψ := by
    apply decode_injective
    apply Family.ext hs
    funext n m i b l
    by_cases a : l ∈ ((El κ L).reindex χ).supp n b
    · obtain ⟨x, rfl, rfl⟩ := (mem_of_square_iff h n b l).mp a
      rw [act_of_square h, hl, hl, act_of_square g]
    · have a' := a
      rw [hs] at a'
      exact (((El κ L).reindex χ).off i b l a).trans
        (((El κ L).reindex ψ).off i b l a').symm
  refine ⟨e, ?_⟩
  subst ψ
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact (code_of_square h x).trans (code_of_square g x).symm
  · exact hl n x

end SimplicialHoTT.Labelled
