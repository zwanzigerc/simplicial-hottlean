import SimplicialHoTT.Simplicial.Homotopy.BiInverse

/-!
# The full section semantics of equivalence witnesses

A representing object for bi-inverses comes with its reflexivity section.
The section correspondence respects arbitrary substitutions on the map,
both choices of inverse, and both homotopies. Reflexivity gives the
specified identity maps and constant homotopies in every presentation.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomotopicalAlgebra
open SimplicialHoTT.Labelled (InverseData BiInverse)
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe u v

/-- A space of equivalences representing the full data in every context. -/
structure WitnessObject {E U : SSet.{u}} (p : E ⟶ U) where
  W : SSet.{u}
  pair : W ⟶ U ⨯ U
  refl : U ⟶ W
  refl_pair : refl ≫ pair = prod.lift (𝟙 U) (𝟙 U)
  decode : ∀ {B X Y : SSet.{u}} {a b : B ⟶ U} {r : X ⟶ B} {q : Y ⟶ B}
    {t : X ⟶ E} {s : Y ⟶ E}, IsPullback t r p a → IsPullback s q p b →
    {e : B ⟶ W // e ≫ pair = prod.lift a b} ≃ Σ f : X ⟶ Y, BiInverse r q f
  decode_refl : ∀ {B X : SSet.{u}} {a : B ⟶ U} {r : X ⟶ B} {t : X ⟶ E}
    (hx : IsPullback t r p a),
    decode hx hx ⟨a ≫ refl, by simp [refl_pair]⟩ = ⟨𝟙 X, identityData r (𝟙 X) rfl⟩
  natural : ∀ {B X Y B' X' Y' : SSet.{u}} {a b : B ⟶ U} {a' b' : B' ⟶ U}
    {r : X ⟶ B} {q : Y ⟶ B} {t : X ⟶ E} {s : Y ⟶ E}
    {r' : X' ⟶ B'} {q' : Y' ⟶ B'} {t' : X' ⟶ E} {s' : Y' ⟶ E}
    (hx : IsPullback t r p a) (hy : IsPullback s q p b)
    (hx' : IsPullback t' r' p a') (hy' : IsPullback s' q' p b')
    (e : {e : B ⟶ W // e ≫ pair = prod.lift a b})
    (e' : {e : B' ⟶ W // e ≫ pair = prod.lift a' b'})
    (σ : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y'),
    i ≫ t' = t → i ≫ r' = r ≫ σ → j ≫ s' = s → j ≫ q' = q ≫ σ → σ ≫ e'.val = e.val →
    let z := decode hx hy e
    let z' := decode hx' hy' e'
    z.1 ≫ j = i ≫ z'.1 ∧
    z.2.leftInv ≫ i = j ≫ z'.2.leftInv ∧
    z.2.rightInv ≫ i = j ≫ z'.2.rightInv ∧
    z.2.left.homotopy.h ≫ i = i ▷ Δ[1] ≫ z'.2.left.homotopy.h ∧
    z.2.right.homotopy.h ≫ j = j ▷ Δ[1] ≫ z'.2.right.homotopy.h

/-- The two geometric properties of the representing object used for univalence. -/
structure WitnessSemantics {E U : SSet.{u}} (p : E ⟶ U) extends WitnessObject p where
  fibration : Fibration pair
  weak : WeakEquivalence refl

end SimplicialHoTT
