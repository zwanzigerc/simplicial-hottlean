import SimplicialHoTT.Simplicial.Universe.Realignment
import SimplicialHoTT.Simplicial.Univalence.Deformation
import SimplicialHoTT.Simplicial.Univalence.Horn

/-!
# Fibrancy of the labelled universe

Extend a small Kan family from the horn up to weak equivalence, then
extend that equivalence. Realignment recovers the original labels on
the horn, so the resulting simplex restricts to the prescribed code.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

namespace SimplicialHoTT.Direct
universe v

/-- The universe of small Kan fibrations is itself a Kan complex. -/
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

#print axioms universe_kan
end SimplicialHoTT.Direct
