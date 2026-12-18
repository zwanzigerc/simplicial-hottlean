import SimplicialHoTT.Simplicial.PathTypes.PathTerms
import SimplicialHoTT.Univalence.CodeRec

/-! # Decoding nondependent function types as maps of context extensions -/
noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

structure Operations where
  D : PathDisplay.{v}
  pi : PolymorphicPi D.closed.restrict D.closed.restrict D.closed.restrict
  sigma : PolymorphicSigma D.closed.restrict D.closed.restrict D.closed.restrict
  recursor : UniverseJ.Recursor D.ambient.Ty D.ambient

namespace Operations
variable (M : Operations.{v}) {Γ Δ : Kan.{v}}
abbrev U := M.D.closed.restrict
abbrev Ty (Γ : Kan.{v}) := Γ ⟶ M.U.Ty
abbrev Tm (A : M.Ty Γ) := {t : Γ ⟶ M.U.Tm // t ≫ M.U.tp = A}

variable (A B : M.Ty Γ)
abbrev X := (M.U.ext A).obj
abbrev p := (M.U.disp A).hom
abbrev x := (M.U.var A).hom
lemma square : IsPullback (M.x A) (M.p A) M.D.ambient.tp A.hom :=
  M.D.ambient.disp_pullback A.hom

abbrev wk (σ : Δ ⟶ Γ) := (M.U.substWk σ A).hom
@[reassoc] theorem wk_x (σ : Δ ⟶ Γ) : M.wk A σ ≫ M.x A = M.x (σ ≫ A) :=
  congrArg (fun f => f.hom) (M.U.substWk_var σ A _ rfl)
@[reassoc] theorem wk_p (σ : Δ ⟶ Γ) : M.wk A σ ≫ M.p A = M.p (σ ≫ A) ≫ σ.hom :=
  congrArg (fun f => f.hom) (M.U.substWk_disp σ A _ rfl)

abbrev Map := {f : M.X A ⟶ M.X B // f ≫ M.p B = M.p A}
def arr : M.Ty Γ := M.pi.Pi (M.U.disp A ≫ B)

lemma arr_subst (σ : Δ ⟶ Γ) : M.arr (σ ≫ A) (σ ≫ B) = σ ≫ M.arr A B := by
  unfold arr
  rw [← M.pi.Pi_comp σ A rfl (M.U.disp A ≫ B), substWk_disp_assoc]

def bodies (T : M.Ty (M.U.ext A)) : M.Tm (M.pi.Pi T) ≃ M.Tm T where
  toFun f := ⟨M.pi.unLam T f.val f.property, M.pi.unLam_tp ..⟩
  invFun b := ⟨M.pi.lam T b.val b.property, M.pi.lam_tp ..⟩
  left_inv _ := Subtype.ext (M.pi.lam_unLam ..)
  right_inv _ := Subtype.ext (M.pi.unLam_lam ..)

lemma bodies_subst (σ : Δ ⟶ Γ) (T : M.Ty (M.U.ext A)) (T' : M.Ty (M.U.ext (σ ≫ A)))
    (hT : T' = M.U.substWk σ A ≫ T) (f : M.Tm (M.pi.Pi T)) (f' : M.Tm (M.pi.Pi T'))
    (hf : f'.val = σ ≫ f.val) :
    (M.bodies (σ ≫ A) T' f').val = M.U.substWk σ A ≫ (M.bodies A T f).val := by
  subst T'
  obtain ⟨f',hf'⟩ := f'
  change f' = σ ≫ f.val at hf
  subst f'
  exact M.pi.unLam_comp σ rfl f.val f.property

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
def maps : M.Tm (M.U.disp A ≫ B) ≃ M.Map A B where
  toFun t :=
    ⟨(M.square B).lift t.val.hom (M.p A) (congrArg (fun f => f.hom) t.property),
      (M.square B).lift_snd ..⟩
  invFun f :=
    ⟨ObjectProperty.homMk (f.val ≫ M.x B), ObjectProperty.hom_ext _ (by
      change (f.val ≫ M.x B) ≫ M.D.ambient.tp = M.p A ≫ B.hom
      rw [Category.assoc, (M.square B).w, ← Category.assoc, f.property])⟩
  left_inv _ := Subtype.ext (ObjectProperty.hom_ext _ ((M.square B).lift_fst ..))
  right_inv f := Subtype.ext ((M.square B).hom_ext
    ((M.square B).lift_fst ..) (((M.square B).lift_snd ..).trans f.property.symm))

def readMap : M.Tm (M.arr A B) ≃ M.Map A B :=
  (M.bodies A (M.U.disp A ≫ B)).trans (M.maps A B)

theorem readMap_x (t : M.Tm (M.arr A B)) :
    (M.readMap A B t).val ≫ M.x B = (M.bodies A (M.U.disp A ≫ B) t).val.hom :=
  (M.square B).lift_fst ..

lemma readMap_subst (σ : Δ ⟶ Γ) (t : M.Tm (M.arr A B))
    (t' : M.Tm (M.arr (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (M.readMap _ _ t').val ≫ M.wk B σ = M.wk A σ ≫ (M.readMap _ _ t).val := by
  apply (M.square B).hom_ext
  · rw [Category.assoc, wk_x, readMap_x, Category.assoc, readMap_x]
    exact congrArg (fun f => f.hom) (M.bodies_subst A σ (M.U.disp A ≫ B)
      (M.U.disp (σ ≫ A) ≫ σ ≫ B) (by rw [substWk_disp_assoc]) t t' ht)
  · rw [Category.assoc, wk_p, ← Category.assoc, (M.readMap _ _ t').property,
      Category.assoc, (M.readMap _ _ t).property, wk_p]

end Operations
end SimplicialHoTT
