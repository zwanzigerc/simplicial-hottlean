import SimplicialHoTT.Simplicial.Universe.LabelNames

/-! # Extending prescribed classifying squares along monomorphisms -/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe v
noncomputable section
namespace SimplicialHoTT.Labelled

/-- Replace labels on the subobject. Each fibre is either entirely inside or
entirely outside the pullback, so injectivity is preserved. -/
lemma extend_labels {X Y B C L : Type v} {j : Y ⟶ X} {q : Y ⟶ C} {p : X ⟶ B} {i : C ⟶ B}
    (h : IsPullback j q p i) [Mono i]
    (l : X → L) (m : Y → L) (hl : ∀ x y : X, p x = p y → l x = l y → x = y)
    (hm : ∀ x y : Y, q x = q y → m x = m y → x = y) :
    ∃ r : X → L, (∀ x y, p x = p y → r x = r y → x = y) ∧ ∀ y, r (j y) = m y := by
  classical
  have hi := (mono_iff_injective i).mp inferInstance
  have comm (y : Y) : p (j y) = i (q y) := congrArg (fun f : Y ⟶ B ↦ f y) h.w
  have eq (x y : Y) (he : p (j x) = p (j y)) : q x = q y :=
    hi ((comm x).symm.trans (he.trans (comm y)))
  have hj : Function.Injective j := fun _ _ he ↦
    Types.ext_of_isPullback h he (eq _ _ (congrArg (fun x ↦ p x) he))
  let r (x : X) := if hx : ∃ y, j y = x then m hx.choose else l x
  have rest (y : Y) : r (j y) = m y := by
    have hy : ∃ z, j z = j y := ⟨y, rfl⟩
    exact (dite_eq_left hy).trans (congrArg m (hj hy.choose_spec))
  have inside (x y : X) (e : p x = p y) (hx : ∃ z, j z = x) : ∃ z, j z = y := by
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback h y (q z) (e.symm.trans (comm z))
    exact ⟨w, hw⟩
  refine ⟨r, ?_, rest⟩
  intro x y e hr
  by_cases hx : ∃ z, j z = x
  · obtain ⟨v, rfl⟩ := inside x y e hx
    obtain ⟨u, rfl⟩ := hx
    rw [rest, rest] at hr
    exact congrArg (fun z ↦ j z) (hm _ _ (eq u v e) hr)
  · have hy : ¬ ∃ z, j z = y := fun w ↦ hx (inside y x e.symm w)
    exact hl x y e (by simpa only [r, dite_eq_right hx, dite_eq_right hy] using hr)

variable {X B Y C : SSet.{v}} {L : Type v} {k : Cardinal.{v}}

private lemma fibre_injective (k : Cardinal.{v}) {p : X ⟶ B} {χ : B ⟶ universeSet k L}
    {t : X ⟶ (El k L).total} (h : IsPullback t p (El k L).proj χ)
    (n : SimplexCategoryᵒᵖ) (x y : X.obj n) (he : p.app n x = p.app n y)
    (hl : readLabel k (t.app n x) = readLabel k (t.app n y)) : x = y := by
  have comm (z : X.obj n) : (El k L).proj.app n (t.app n z) = χ.app n (p.app n z) :=
    congrArg (fun f : X ⟶ universeSet k L ↦ f.app n z) h.w
  have e := (comm x).trans ((congrArg (fun z ↦ χ.app n z) he).trans (comm y).symm)
  apply Types.ext_of_isPullback (h.app n) _ he
  apply Subtype.ext
  apply Prod.ext
  · exact e
  · exact hl

/-- Strict realignment. Given a cartesian presentation of the restriction
of a small Kan fibration to an arbitrary subobject, the global classifying
square can be chosen to extend both prescribed maps on the nose. -/
theorem realign (hL : Cardinal.mk L = k) {p : X ⟶ B} {q : Y ⟶ C} {i : C ⟶ B} [Mono i] {j : Y ⟶ X}
    (h : IsPullback j q p i) (hf : Fibration p) (hs : SmallMap k p)
    {a : C ⟶ universeSet k L} {b : Y ⟶ (El k L).total} (g : IsPullback b q ((El k L).proj) a) :
    ∃ (χ : B ⟶ universeSet k L) (t : X ⟶ (El k L).total), IsPullback t p ((El k L).proj) χ ∧
      i ≫ χ = a ∧ j ≫ t = b := by
  obtain ⟨_, t₀, h₀⟩ := (classification_iff p hL).mp ⟨hf, hs⟩
  choose l hl hr using fun n ↦ extend_labels (h.app n)
    (fun x ↦ readLabel k (t₀.app n x)) (fun y ↦ readLabel k (b.app n y))
    (fibre_injective k h₀ n) (fibre_injective k g n)
  obtain ⟨χ, t, ht, e⟩ := classify_with_labels k p hf hs l hl
  exact ⟨χ, t, ht, unique_with_labels k q (h.paste_horiz ht) g
    (fun n y ↦ (e n (j.app n y)).trans (hr n y))⟩

end SimplicialHoTT.Labelled
