/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.SimplicialPi

/-!
# Maps between two displayed families

For a map `p : E ⟶ U`, a `MapObject p` is a simplicial set `F` over `U ⨯ U` that represents
maps between pullbacks of `p`: if `X` and `Y` are pullbacks of `p` along maps `a` and `b` from
`B` to `U`, then maps `B ⟶ F` over `(a, b)` correspond to maps `X ⟶ Y` over `B`, naturally in
`B`. `MapObject.ofDisplay` constructs one for every `p`. Over a pair of codes the source family
is the pullback along the first projection. Pull the target family back to that source and take
the dependent product along the source projection. The slice adjunction identifies sections with
maps between any two presentations of the families.

The construction is the internal hom from the pullback of `p` along the first projection
`U ⨯ U ⟶ U` to its pullback along the second, as in Definition 3.2.1 of Kapulkin and Lumsdaine.
Here its universal property is stated for arbitrary pullback presentations of the two families.

## Main definitions

* `MapObject`: a simplicial set over `U ⨯ U` that represents maps between pullbacks of `p`.
* `MapObject.ofDisplay`: the dependent product construction, for every map `p`.

## Implementation notes

The proofs of `section_over` and `domain_natural` unify implicit arguments at default
transparency, hence the option `backward.isDefEq.respectTransparency false` on both.

## References

* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. 23 (2021), 2071–2126. Numbering as in arXiv:1211.2851v5.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits SimplicialHoTT.ClanPresentation

namespace SimplicialHoTT
universe u

/-- The object of all maps between fibres of a display: a simplicial set over `U ⨯ U` whose maps
from `B` over `(a, b)` correspond, naturally in `B`, to maps over `B` between pullbacks of `p`
along `a` and `b`. -/
structure MapObject {E U : SSet.{u}} (p : E ⟶ U) where
  /-- The simplicial set of maps between fibres of `p`. -/
  F : SSet.{u}
  /-- The source and target codes of a map. -/
  pair : F ⟶ U ⨯ U
  /-- For pullbacks `X` and `Y` of `p` along `a` and `b`, the bijection between maps `B ⟶ F`
  over `(a, b)` and maps `X ⟶ Y` over `B`. -/
  decode : ∀ {B X Y : SSet.{u}} {a b : B ⟶ U} {r : X ⟶ B} {q : Y ⟶ B}
    {t : X ⟶ E} {s : Y ⟶ E}, IsPullback t r p a → IsPullback s q p b →
    {e : B ⟶ F // e ≫ pair = prod.lift a b} ≃ {f : X ⟶ Y // f ≫ q = r}
  /-- Decoding is natural in the base: if `σ : B ⟶ B'` restricts `e'` to `e` and is covered by
  maps `i` and `j` of the presentations, compatible with their maps to `E` and to the bases, then
  the decoded maps commute with `i` and `j`. -/
  natural : ∀ {B X Y B' X' Y' : SSet.{u}} {a b : B ⟶ U} {a' b' : B' ⟶ U}
    {r : X ⟶ B} {q : Y ⟶ B} {t : X ⟶ E} {s : Y ⟶ E}
    {r' : X' ⟶ B'} {q' : Y' ⟶ B'} {t' : X' ⟶ E} {s' : Y' ⟶ E}
    (hx : IsPullback t r p a) (hy : IsPullback s q p b)
    (hx' : IsPullback t' r' p a') (hy' : IsPullback s' q' p b')
    (e : {e : B ⟶ F // e ≫ pair = prod.lift a b})
    (e' : {e : B' ⟶ F // e ≫ pair = prod.lift a' b'})
    (σ : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y'),
    i ≫ t' = t → i ≫ r' = r ≫ σ → j ≫ s' = s → j ≫ q' = q ≫ σ → σ ≫ e'.val = e.val →
    (decode hx hy e).val ≫ j = i ≫ (decode hx' hy' e').val

namespace MapObject

variable {E U B X Y B' X' Y' : SSet.{u}} {p : E ⟶ U}
  {a b : B ⟶ U} {r : X ⟶ B} {q : Y ⟶ B} {t : X ⟶ E} {s : Y ⟶ E}
  {a' b' : B' ⟶ U} {r' : X' ⟶ B'} {q' : Y' ⟶ B'} {t' : X' ⟶ E} {s' : Y' ⟶ E}

private abbrev domain (p : E ⟶ U) := pullback.snd p (prod.fst : U ⨯ U ⟶ U)
private abbrev target (p : E ⟶ U) : Over (pullback p (prod.fst : U ⨯ U ⟶ U)) :=
  Over.mk (pullback.snd p (domain p ≫ prod.snd))
private abbrev maps (p : E ⟶ U) := (ssetPi (domain p)).obj (target p)

private def intoDomain (hx : IsPullback t r p a) (b : B ⟶ U) :=
  pullback.lift t (r ≫ prod.lift a b) (by rw [hx.w, Category.assoc, prod.lift_fst] :
    t ≫ p = (r ≫ prod.lift a b) ≫ prod.fst)

private theorem domainSquare (hx : IsPullback t r p a) (b : B ⟶ U) :
    IsPullback r (intoDomain hx b) (prod.lift a b) (domain p) := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback _ _)
  rw [intoDomain, pullback.lift_fst, prod.lift_fst]
  exact hx

private def overSections (g : B ⟶ U ⨯ U) :
    {e : B ⟶ (maps p).left // e ≫ (maps p).hom = g} ≃ (Over.mk g ⟶ maps p) where
  toFun e := Over.homMk e.val e.property
  invFun e := ⟨e.left, Over.w e⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev sectionHom (p : E ⟶ U) (g : B ⟶ U ⨯ U) :=
  (Over.pullback (domain p)).obj (Over.mk g) ⟶ target p

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
private lemma section_over (hx : IsPullback t r p a) (k : sectionHom p (prod.lift a b)) :
    ((domainSquare hx b).isoPullback.hom ≫ k.left ≫ pullback.fst _ _) ≫ p = r ≫ b := by
  have h : k.left ≫ pullback.snd _ _ = pullback.snd (prod.lift a b) (domain p) := Over.w k
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc k.left, h,
    ← Category.assoc, IsPullback.isoPullback_hom_snd]
  simp [intoDomain, domain]

private def evaluate (hx : IsPullback t r p a) (hy : IsPullback s q p b) :
    sectionHom p (prod.lift a b) ≃ {f : X ⟶ Y // f ≫ q = r} where
  toFun k := ⟨hy.lift _ r (section_over hx k), hy.lift_snd ..⟩
  invFun f := Over.homMk (pullback.lift ((domainSquare hx b).isoPullback.inv ≫ f.val ≫ s)
    (pullback.snd (prod.lift a b) (domain p)) (by
      rw [Category.assoc, Category.assoc, hy.w, ← Category.assoc f.val, f.property,
        ← Category.assoc, IsPullback.isoPullback_inv_fst, ← Category.assoc (pullback.snd _ _),
        ← pullback.condition, Category.assoc, prod.lift_snd])) (pullback.lift_snd ..)
  left_inv k := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.homMk_left, pullback.lift_fst, IsPullback.lift_fst, Iso.inv_hom_id_assoc]
    · exact (pullback.lift_snd ..).trans (Over.w k).symm
  right_inv f := by
    apply Subtype.ext
    apply hy.hom_ext
    · simp only [IsPullback.lift_fst, Over.homMk_left, pullback.lift_fst, Iso.hom_inv_id_assoc]
    · exact (hy.lift_snd ..).trans f.property.symm

private def sections (hx : IsPullback t r p a) (hy : IsPullback s q p b) :
    {e : B ⟶ (maps p).left // e ≫ (maps p).hom = prod.lift a b} ≃ {f : X ⟶ Y // f ≫ q = r} :=
  (overSections _).trans (((ssetPiAdjunction (domain p)).homEquiv _ _).symm.trans (evaluate hx hy))

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
private theorem domain_natural (hx : IsPullback t r p a) (hx' : IsPullback t' r' p a')
    (σ : B ⟶ B') (i : X ⟶ X') (it : i ≫ t' = t) (ir : i ≫ r' = r ≫ σ)
    (hσ : σ ≫ prod.lift a' b' = prod.lift a b) :
    (domainSquare hx b).isoPullback.hom ≫
      ((Over.pullback (domain p)).map
        (Over.homMk σ hσ : Over.mk (prod.lift a b) ⟶ Over.mk (prod.lift a' b'))).left =
        i ≫ (domainSquare hx' b').isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_fst,
      Over.homMk_left, IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst, ir]
  · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd]
    apply pullback.hom_ext
    · simp [intoDomain, it]
    · rw [intoDomain, intoDomain, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        ← Category.assoc i, ir, Category.assoc, hσ]

private theorem sections_natural (hx : IsPullback t r p a) (hy : IsPullback s q p b)
    (hx' : IsPullback t' r' p a') (hy' : IsPullback s' q' p b')
    (e : {e : B ⟶ (maps p).left // e ≫ (maps p).hom = prod.lift a b})
    (e' : {e : B' ⟶ (maps p).left // e ≫ (maps p).hom = prod.lift a' b'})
    (σ : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y')
    (it : i ≫ t' = t) (ir : i ≫ r' = r ≫ σ) (js : j ≫ s' = s) (jq : j ≫ q' = q ≫ σ)
    (he : σ ≫ e'.val = e.val) :
    (sections hx hy e).val ≫ j = i ≫ (sections hx' hy' e').val := by
  have hσ : σ ≫ prod.lift a' b' = prod.lift a b := by
    rw [← e'.property, ← Category.assoc, he, e.property]
  let m : Over.mk (prod.lift a b) ⟶ Over.mk (prod.lift a' b') := Over.homMk σ hσ
  have hm : overSections _ e = m ≫ overSections _ e' := by
    apply Over.OverMorphism.ext
    exact he.symm
  apply hy'.hom_ext
  · rw [Category.assoc, js, Category.assoc]
    simp only [sections, Equiv.trans_apply, hm, Adjunction.homEquiv_naturality_left_symm,
      evaluate, Equiv.coe_fn_mk, IsPullback.lift_fst, Over.comp_left, Category.assoc]
    rw [← Category.assoc, domain_natural hx hx' σ i it ir hσ, Category.assoc]
  · rw [Category.assoc, jq, ← Category.assoc, (sections hx hy e).property, Category.assoc,
      (sections hx' hy' e').property, ir]

/-- Dependent products represent maps without any fibrancy or size hypotheses. -/
def ofDisplay (p : E ⟶ U) : MapObject p where
  F := (maps p).left
  pair := (maps p).hom
  decode := sections
  natural := sections_natural

end MapObject
end SimplicialHoTT
