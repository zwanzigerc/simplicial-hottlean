/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Universe.Realignment
import SimplicialHoTT.Simplicial.Univalence.Deformation
import SimplicialHoTT.Simplicial.Univalence.Horn

/-!
# Fibrancy of the labelled universe

For an inaccessible cardinal `κ`, the labelled universe `universeSet κ κ.ord.ToType` is a Kan
complex. A horn in the universe classifies a Kan family over the horn with fibres of cardinality
below `κ`. Extend a small Kan family from the horn up to weak equivalence (`horn_weakExtension`),
then extend that equivalence (`equivalenceExtension`). Realignment (`Labelled.realign`) recovers
the original labels on the horn, so the resulting simplex restricts to the prescribed code.

This is the analogue of Theorem 2.2.1 of Kapulkin and Lumsdaine for the labelled universe. Their
proof uses minimal fibrations and the extension of trivial fibrations along cofibrations
(Lemmas 2.2.2, 2.2.3 and 2.2.5) where this one uses the equivalence extension property.

## Main results

* `Direct.universe_kan`: for inaccessible `κ`, the labelled universe is a Kan complex.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

namespace SimplicialHoTT.Direct
universe v

/-- The universe of small Kan fibrations is itself a Kan complex: for an inaccessible cardinal
`κ`, the universe of labelled Kan fibrations with fibres of cardinality below `κ` and labels
`κ.ord.ToType` is a Kan complex. -/
theorem universe_kan {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    SSet.KanComplex (Labelled.universeSet κ κ.ord.ToType) := by
  refine (isFibrant_iff _).mpr ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a _} _ => ?_⟩
  let F := Labelled.universal κ
  have hF : KanBelow κ F.proj :=
    ⟨Labelled.kan_projection _ _, Labelled.small_projection _ _⟩
  have hq := KanBelow.baseChange (F.isPullback a) hF
  have := hq.1
  obtain ⟨X, T, p, j, r, f, hp, h, wf, w⟩ :=
    horn_weakExtension i (F.reindex a).proj hq.2
  obtain ⟨G, t, g, sq, hg, _⟩ :=
    equivalenceExtension hκ h hp f wf (by rw [w]; exact hq)
  have pb := sq.paste_vert h
  rw [w] at pb
  obtain ⟨χ, _, _, e, _⟩ :=
    Labelled.realign (Cardinal.mk_ord_toType κ) pb hg.1 hg.2 (F.isPullback a)
  exact ⟨⟨{ l := χ, fac_left := e, fac_right := by subsingleton }⟩⟩

end SimplicialHoTT.Direct
