/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Univalence.WitnessExtension
import SimplicialHoTT.Simplicial.Univalence.UniverseKan

/-!
# Univalence for the labelled simplicial universe

Let `κ` be inaccessible and `W` a witness object for the projection of the universal family
`Labelled.universal κ`. Reflexivity, from the universe to `W`, is a weak equivalence. Project a
bi-invertible map to its target code; this projection is a trivial fibration. For a lifting
problem against a monomorphism, extend the equivalence over the given target
(`equivalenceExtension`), realign the new source (`Labelled.realign`), then extend the specified
inverse data (`WitnessObject.extend`). Reflexivity is a section of the resulting trivial
fibration, hence a weak equivalence by two-out-of-three.

This is the analogue of Theorem 3.4.1 of Kapulkin and Lumsdaine, whose proof has the same
structure, with bi-inverse data in place of their object of weak equivalences: they call a
fibration univalent when the diagonal map into that object is a weak equivalence
(Definition 3.2.10).

## Main results

* `WitnessObject.target_trivial`: the projection from `W` to the target code is a trivial
  fibration.
* `WitnessObject.refl_weak`: reflexivity is a weak equivalence.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace WitnessObject
variable {κ : Cardinal.{v}} (W : WitnessObject (Labelled.universal κ).proj)

/-- For inaccessible `κ`, the projection from a witness object for the universal family to the
target code is a trivial fibration. -/
theorem target_trivial (hκ : κ.IsInaccessible) :
    trivialFibrations SSet (W.pair ≫ prod.snd) := by
  rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {e b} sq => ?_⟩
  let F := Labelled.universal κ
  have hf : KanBelow κ F.proj := ⟨kan_projection _ _, small_projection _ _⟩
  let a := e ≫ W.pair ≫ prod.fst
  have he : e ≫ W.pair = prod.lift a (i ≫ b) := by
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
    · rfl
    · exact sq.w
  let Y := F.reindex b
  let T := Y.reindex i
  have hY := F.isPullback b
  have hy := Y.isPullback i
  have hT := hy.paste_horiz hY
  have hS := F.isPullback a
  have hs := KanBelow.baseChange hS hf
  have hq := KanBelow.baseChange hY hf
  have := hs.1
  have := hq.1
  have := (KanBelow.baseChange hy hq).1
  obtain ⟨l, d, hd⟩ : ∃ l d, W.decode hS hT ⟨e, he⟩ = ⟨l, d⟩ := by
    exact ⟨_, _, Sigma.eta _ |>.symm⟩
  have wl := d.weakEquivalence
  obtain ⟨G, x, f, hl, hp, wf⟩ :=
    equivalenceExtension hκ hy hq l wl (by rw [d.over]; exact hs)
  have hx := hl.paste_vert hy
  rw [d.over] at hx
  obtain ⟨c, u, hX, ea, ex⟩ :=
    Labelled.realign (Cardinal.mk_ord_toType κ) hx hp.1 hp.2 hS
  have := hp.1
  have := hx.mono_fst_of_mono
  have := hy.mono_fst_of_mono
  obtain ⟨w, hw, hw'⟩ :=
    W.extend hx hy hX hY hS hT ea rfl ex rfl e he d hd rfl hl
  exact ⟨⟨⟨w, hw, by rw [← Category.assoc, hw', prod.lift_snd]⟩⟩⟩

/-- Univalence of the labelled universe: for inaccessible `κ`, reflexivity from the universe to
any witness object for the universal family is a weak equivalence. It is a section of the
projection to the target code, which is a trivial fibration by `target_trivial`. -/
theorem refl_weak (hκ : κ.IsInaccessible) : WeakEquivalence W.refl := by
  have := ((mem_trivialFibrations_iff _).mp (W.target_trivial hκ)).2
  have s : W.refl ≫ W.pair ≫ prod.snd = 𝟙 _ := by
    rw [← Category.assoc, W.refl_pair, prod.lift_snd]
  exact weakEquivalence_of_postcomp_of_fac s

end WitnessObject

end SimplicialHoTT
