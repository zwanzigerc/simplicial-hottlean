/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.Frobenius
import SimplicialHoTT.Simplicial.Univalence.Witnesses
import SimplicialHoTT.Simplicial.Homotopy.Extension

/-!
# The fibration of equivalence witnesses over pairs of codes

For a Kan fibration `p : E ⟶ U`, the witness object `WitnessObject.ofDisplay p` is a Kan
fibration over `U ⨯ U`. Its projection factors through the map object of `p`. The family of all
maps is a dependent product, so its projection to `U ⨯ U` is a Kan fibration. Over that family
the witnesses are the bi-inverse data for the universal map, and the bi-inverse data for any map
between Kan fibrations over a common base form a Kan fibration over that base. For an anodyne
lifting problem over the base, the given bi-inverse shows that the map over the smaller parameter
is weak. Both changes of parameter are anodyne by the Frobenius property, so the map over the
larger parameter is weak by two-out-of-three. The extension theorem `Labelled.InverseData.extend`
then supplies the two inverses and both paths.

These are the analogues of Lemma 3.2.2 and Corollary 3.2.8 of Kapulkin and Lumsdaine, for the
internal hom and, with bi-inverse data in place of weak equivalences, for the object of
equivalences.

## Main results

* `MapObject.pair_fibration`: for a Kan fibration `p`, the object of all maps is a Kan fibration
  over `U ⨯ U`.
* `WitnessObject.forget_fibration`: the bi-inverse data for a map between Kan fibrations over `B`
  form a Kan fibration over `B`.
* `WitnessObject.pair_fibration`: for a Kan fibration `p`, the witness object is a Kan fibration
  over `U ⨯ U`.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet
open SimplicialHoTT.Labelled (InverseData)
open SimplicialHoTT.Labelled.TestFamily
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe u

variable {E U : SSet.{u}}

/-- For a Kan fibration `p`, the projection from all maps to their pair of codes is a Kan
fibration. -/
theorem MapObject.pair_fibration (p : E ⟶ U) [Fibration p] :
    Fibration (MapObject.ofDisplay p).pair := by
  let d := pullback.snd p (prod.fst : U ⨯ U ⟶ U)
  let t := pullback.snd p (d ≫ prod.snd)
  exact ClanPresentation.ssetPi_fibration d (Over.mk t)
    (show Fibration d by unfold d; infer_instance)
    (show Fibration t by unfold t; infer_instance)

namespace WitnessObject

variable {B X Y T S : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y}

private theorem restrict_weak [Fibration p] (a : T ⟶ B) (i : S ⟶ T) (hi : anodyneExtensions i) :
    WeakEquivalence (restrict p a i) := by
  have ha := anodyne_pullback i (proj p a) hi
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    mem_trivialCofibrations_iff] at ha
  have : WeakEquivalence (pullback.snd i (proj p a)) := ha.2
  exact weakEquivalence_of_precomp_of_fac (restrict_square p a i).flip.isoPullback_inv_snd

/-- The witness projection is a fibration for any map between Kan families: for Kan fibrations
`p` and `q` over `B` and a map `f` from `p` to `q` over `B`, the simplicial set of bi-inverse
data for `f` is a Kan fibration over `B`. -/
theorem forget_fibration (w : f ≫ q = p) [Fibration p] [Fibration q] :
    Fibration (InverseData.forget w) := by
  rw [fibration_iff, modelCategoryQuillen.fibrations_eq, ← MorphismProperty.rlp_llp_rlp,
    ← modelCategoryQuillen.fibrations_eq]
  intro S T i hi
  have : Mono i := anodyneExtensions_le_monomorphisms i hi
  refine ⟨fun {g a} sq => ?_⟩
  have hs : WeakEquivalence (Labelled.TestFamily.map w (i ≫ a)) := by
    rw [← sq.w]
    exact (InverseData.decode g).toBiInverse.weakEquivalence
  have : WeakEquivalence (restrict p a i) := restrict_weak a i hi
  have : WeakEquivalence (restrict q a i) := restrict_weak a i hi
  have ht : WeakEquivalence (Labelled.TestFamily.map w a) :=
    weakEquivalence_of_precomp_of_fac (restrict_map_square w a i).w
  obtain ⟨e, he, ed⟩ := InverseData.extend a i (InverseData.decode g) sq.w ht hs
  exact ⟨⟨⟨e.encode, by rw [← InverseData.encode_pull, ed, InverseData.encode_decode],
    by rw [InverseData.encode_forget, he]⟩⟩⟩

/-- For a Kan fibration `p`, the map from full equivalence witnesses to pairs of codes is a Kan
fibration. -/
theorem pair_fibration (p : E ⟶ U) [Fibration p] : Fibration (WitnessObject.ofDisplay p).pair := by
  let M := MapObject.ofDisplay p
  let m := M.decode (IsPullback.of_hasPullback p (M.pair ≫ prod.fst))
    (IsPullback.of_hasPullback p (M.pair ≫ prod.snd)) ⟨𝟙 M.F, by apply prod.hom_ext <;> simp⟩
  have : Fibration M.pair := MapObject.pair_fibration p
  have := forget_fibration m.property
  exact inferInstanceAs (Fibration (InverseData.forget m.property ≫ M.pair))

end WitnessObject
end SimplicialHoTT
