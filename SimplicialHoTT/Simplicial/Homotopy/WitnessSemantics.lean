/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.BiInverse

/-!
# The full section semantics of equivalence witnesses

A `WitnessObject` for a display map `p : E ⟶ U` is a representing object for bi-inverses: a
simplicial set `W` of witnesses with a projection `pair` to pairs of codes. Maps from `B` to `W`
over a pair of codes `a b : B ⟶ U` correspond to maps, with bi-inverse data over `B`, between
any pullback presentations of `a` and `b`. A representing object for bi-inverses comes with its
reflexivity section `refl`. The section correspondence respects arbitrary substitutions on the
map, both choices of inverse, and both homotopies. Reflexivity gives the specified identity maps
and constant homotopies (`identityData`) in every presentation.

`WitnessSemantics` adds the two geometric properties used for univalence: `pair` is a Kan
fibration and `refl` is a weak equivalence. `WitnessObject.ofDisplay`, in
`SimplicialHoTT.Simplicial.Univalence.Witnesses`, constructs a witness object for every display
map.

## Main definitions

* `WitnessObject p`: a representing object for maps with bi-inverse data between pullbacks of
  `p`, with its reflexivity section.
* `WitnessSemantics p`: a witness object whose projection to pairs of codes is a Kan fibration
  and whose reflexivity section is a weak equivalence.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomotopicalAlgebra
open SimplicialHoTT.Labelled (InverseData BiInverse)
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe u v

/-- A space of equivalences representing the full data in every context: a simplicial set of
witnesses over pairs of codes, with a reflexivity section, such that maps into it over a pair of
codes correspond, for any pullback presentations of the two codes, to maps between the presented
families with bi-inverse data. The correspondence is natural in the base, and reflexivity goes to
the identity data. -/
structure WitnessObject {E U : SSet.{u}} (p : E ⟶ U) where
  /-- The simplicial set of equivalence witnesses. -/
  W : SSet.{u}
  /-- The pair of codes, source and target, of a witness. -/
  pair : W ⟶ U ⨯ U
  /-- Reflexivity: the identity witness on each code. -/
  refl : U ⟶ W
  /-- The identity witness on a code has that code as source and target. -/
  refl_pair : refl ≫ pair = prod.lift (𝟙 U) (𝟙 U)
  /-- For pullback presentations `r : X ⟶ B` and `q : Y ⟶ B` of two codes `a b : B ⟶ U`, maps
  `B ⟶ W` over `(a, b)` correspond to maps `X ⟶ Y` with bi-inverse data over `B`. -/
  decode : ∀ {B X Y : SSet.{u}} {a b : B ⟶ U} {r : X ⟶ B} {q : Y ⟶ B}
    {t : X ⟶ E} {s : Y ⟶ E}, IsPullback t r p a → IsPullback s q p b →
    {e : B ⟶ W // e ≫ pair = prod.lift a b} ≃ Σ f : X ⟶ Y, BiInverse r q f
  /-- In every presentation, reflexivity decodes to the identity map with identity inverses and
  constant homotopies (`identityData`). -/
  decode_refl : ∀ {B X : SSet.{u}} {a : B ⟶ U} {r : X ⟶ B} {t : X ⟶ E}
    (hx : IsPullback t r p a),
    decode hx hx ⟨a ≫ refl, by simp [refl_pair]⟩ = ⟨𝟙 X, identityData r (𝟙 X) rfl⟩
  /-- Decoding respects substitution: if a map of bases `σ : B ⟶ B'` restricts the witness `e'`
  to `e`, and maps `i` and `j` of the presentations cover `σ`, then the decoded maps, both inverses
  and both homotopies commute with `i` and `j`. -/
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

/-- The two geometric properties of the representing object used for univalence: the projection
to pairs of codes is a Kan fibration, and reflexivity is a weak equivalence. -/
structure WitnessSemantics {E U : SSet.{u}} (p : E ⟶ U) extends WitnessObject p where
  /-- The projection `pair` to pairs of codes is a Kan fibration. -/
  fibration : Fibration pair
  /-- The reflexivity section `refl` is a weak equivalence. -/
  weak : WeakEquivalence refl

end SimplicialHoTT
