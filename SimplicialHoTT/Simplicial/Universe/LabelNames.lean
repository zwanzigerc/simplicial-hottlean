import SimplicialHoTT.Simplicial.Universe.Unique

/-! # Classification with prescribed labels -/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial

universe u
noncomputable section
namespace SimplicialHoTT.Labelled

variable {X B : SSet.{u}}

private theorem square_with_labels {κ : Cardinal.{u}} {L : Type u}
    (p : X ⟶ B) (χ : B ⟶ universeSet κ L) (F : Family B L)
    (d : (El κ L).reindex χ = F) (e : F.total ≅ X) (he : e.hom ≫ p = F.proj) :
    ∃ t : X ⟶ (El κ L).total, IsPullback t p (El κ L).proj χ ∧
      ∀ n (x : X.obj n), readLabel κ (t.app n x) = (e.inv.app n x).val.2 := by
  subst F
  have a : IsPullback e.inv p ((El κ L).reindex χ).proj (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by rw [← he, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  have b := a.paste_horiz ((El κ L).isPullback χ)
  rw [Category.id_comp] at b
  exact ⟨_, b, fun _ _ => rfl⟩

/-- The label of each simplex of the total space may be specified independently
subject only to injectivity within each fibre. -/
theorem classify_with_labels (κ : Cardinal.{u}) {L : Type u} (p : X ⟶ B)
    (hf : Fibration p) (hs : SmallMap κ p) (l : ∀ n, X.obj n → L)
    (hl : ∀ n (x y : X.obj n), p.app n x = p.app n y → l n x = l n y → x = y) :
    ∃ (χ : B ⟶ universeSet κ L) (t : X ⟶ (El κ L).total), IsPullback t p (El κ L).proj χ ∧
      ∀ n (x : X.obj n), readLabel κ (t.app n x) = l n x := by
  obtain ⟨F, e, he, h, hf', a⟩ := presentation_with_labels p κ hs l hl
  obtain ⟨t, ht, b⟩ := square_with_labels p (classify F h hf') F (decode_classify F h hf') e he
  exact ⟨_, t, ht, fun n x => (b n x).trans (a n x)⟩

end SimplicialHoTT.Labelled
