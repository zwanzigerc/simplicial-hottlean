/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SimplicialPi

/-!
# Pullback of anodyne extensions along fibrations

The Frobenius property for the Kan–Quillen model structure, in the sense of van Woerkom–van den
Berg (Definition 3): the pullback of an anodyne extension along a Kan fibration is anodyne
(`anodyne_pullback`). The argument works for any map along which pullback has a right adjoint
that takes fibrations over the domain to fibrations over the base (`anodyne_pullback_of_pi`). A
lifting problem for a pullback reduces to a section problem. Transpose that section along the
dependent product and extend it on the base. The simplicial dependent product
`ClanPresentation.ssetPi` along a Kan fibration is such a right adjoint
(`ClanPresentation.ssetPi_fibration`).

Only the Frobenius property is proved, as a property of the class of anodyne extensions. None of
its structured forms is constructed: no functorial Frobenius structure (Gambino–Larrea,
Definition 3.5), no type-theoretic algebraic weak factorisation system (Gambino–Larrea,
Definition 3.10), no Frobenius structure satisfying the Beck–Chevalley condition (van Woerkom–van
den Berg, Definition 76) and no π-awfs (van Woerkom–van den Berg, Definition 87).

## Main results

* `anodyne_pullback_of_pi`: pullback along `p` preserves anodyne extensions when it has a right
  adjoint that preserves fibrations.
* `anodyne_pullback`: the Frobenius property for anodyne extensions and Kan fibrations.

## References

* N. Gambino, M. F. Larrea, *Models of Martin-Löf type theory from algebraic weak factorisation
  systems*, arXiv:1906.01491.
* W. van Woerkom, B. van den Berg, *The Frobenius equivalence and Beck–Chevalley condition for
  algebraic weak factorisation systems*, arXiv:2404.15443.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

/-- Let `p : E ⟶ B` be a map along which pullback has a right adjoint `P` that takes fibrations
over `E` to fibrations over `B`. Then the pullback of an anodyne extension `j` along `p` is
anodyne. The map `p` itself need not be a fibration. -/
theorem anodyne_pullback_of_pi {A B E : SSet.{v}} (j : A ⟶ B) (p : E ⟶ B)
    (hj : anodyneExtensions j) (P : Over E ⥤ Over B) (adj : Over.pullback p ⊣ P)
    (hp : ∀ U : Over E, Fibration U.hom → Fibration (P.obj U).hom) :
    anodyneExtensions (pullback.snd j p) := by
  intro X Y q hq
  have : Fibration q := (fibration_iff _).mpr hq
  constructor
  intro u v sq
  let U := Over.mk (pullback.fst v q)
  let t : (Over.pullback p).obj (Over.mk j) ⟶ U :=
    Over.homMk (pullback.lift (pullback.snd j p) u sq.w.symm) (pullback.lift_fst _ _ _)
  let m := (adj.homEquiv _ U) t
  have : HasLiftingProperty j (P.obj U).hom :=
    hj _ ((fibration_iff _).mp (hp U (show Fibration (pullback.fst v q) by infer_instance)))
  have sq' : CommSq m.left j (P.obj U).hom (𝟙 B) := ⟨(Over.w m).trans (Category.comp_id j).symm⟩
  let g : Over.mk j ⟶ Over.mk (𝟙 B) := Over.homMk j (Category.comp_id _)
  let l : Over.mk (𝟙 B) ⟶ P.obj U := Over.homMk sq'.lift sq'.fac_right
  have hl : g ≫ l = m := Over.OverMorphism.ext sq'.fac_left
  let k := (adj.homEquiv (Over.mk (𝟙 B)) U).symm l
  have w : (Over.pullback p).map g ≫ k = t := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact hl
  have e : pullback.snd j p ≫ inv (pullback.snd (𝟙 B) p) = ((Over.pullback p).map g).left := by
    rw [← cancel_mono (pullback.snd (𝟙 B) p), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (Over.w ((Over.pullback p).map g)).symm
  have wk : ((Over.pullback p).map g).left ≫ k.left =
      pullback.lift (pullback.snd j p) u sq.w.symm := congrArg (fun z => z.left) w
  have hk : k.left ≫ pullback.fst v q = pullback.snd (𝟙 B) p := Over.w k
  refine ⟨⟨⟨inv (pullback.snd (𝟙 B) p) ≫ k.left ≫ pullback.snd v q, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, e, ← Category.assoc, wk, pullback.lift_snd]
  · rw [Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc k.left, hk, IsIso.inv_hom_id_assoc]

/-- The Frobenius property for ordinary anodyne extensions and Kan fibrations: the pullback of an
anodyne extension along a Kan fibration is anodyne. -/
theorem anodyne_pullback {A B E : SSet.{v}} (j : A ⟶ B) (p : E ⟶ B)
    (hj : anodyneExtensions j) [Fibration p] : anodyneExtensions (pullback.snd j p) :=
  anodyne_pullback_of_pi j p hj (ClanPresentation.ssetPi p) (ClanPresentation.ssetPiAdjunction p)
    (fun U => ClanPresentation.ssetPi_fibration p U inferInstance)

end SimplicialHoTT
