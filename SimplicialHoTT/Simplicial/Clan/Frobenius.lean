import SimplicialHoTT.Simplicial.Clan.SimplicialPi

/-!
# Pullback of anodyne extensions along fibrations

A lifting problem for a pullback reduces to a section problem. Transpose
that section along the dependent product and extend it on the base.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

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

/-- The Frobenius property for ordinary anodyne extensions and Kan fibrations. -/
theorem anodyne_pullback {A B E : SSet.{v}} (j : A ⟶ B) (p : E ⟶ B)
    (hj : anodyneExtensions j) [Fibration p] : anodyneExtensions (pullback.snd j p) :=
  anodyne_pullback_of_pi j p hj (ClanPresentation.ssetPi p)
    (ClanPresentation.ssetPiAdjunction p) (fun U => ClanPresentation.ssetPi_fibration p U inferInstance)

end SimplicialHoTT
