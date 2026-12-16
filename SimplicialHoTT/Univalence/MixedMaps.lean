import SimplicialHoTT.Univalence.CardinalFormers

/-!
# Mixed-level functions as maps of extensions

Interpret a nondependent product over a code in D, with codomain in F
and product in G. Only the product uses G. The maps between extensions
live over the original Kan context.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Classifier
universe v

variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
  (P : PolymorphicPi D.model F.model G.model) {Γ Δ : Kan.{v}}

abbrev Ty (Γ : Kan.{v}) := Γ ⟶ D.model.Ty
abbrev Tm (A : D.Ty Γ) := {t : Γ ⟶ D.model.Tm // t ≫ D.model.tp = A}

variable (A : D.Ty Γ) (B : F.Ty Γ)

abbrev X := (D.model.ext A).obj
abbrev pairMap := (D.model.disp A).hom
abbrev x := (D.model.var A).hom

lemma square : IsPullback (D.x A) (D.pairMap A) D.p A.hom :=
  D.ambient.disp_pullback A.hom

abbrev wk (σ : Δ ⟶ Γ) := (D.model.substWk σ A).hom

@[reassoc] theorem wk_x (σ : Δ ⟶ Γ) : D.wk A σ ≫ D.x A = D.x (σ ≫ A) :=
  congrArg (fun f => f.hom) (D.model.substWk_var σ A _ rfl)

@[reassoc] theorem wk_p (σ : Δ ⟶ Γ) :
    D.wk A σ ≫ D.pairMap A = D.pairMap (σ ≫ A) ≫ σ.hom :=
  congrArg (fun f => f.hom) (D.model.substWk_disp σ A _ rfl)

abbrev Map := {f : D.X A ⟶ F.X B // f ≫ F.pairMap B = D.pairMap A}

def arr : G.Ty Γ := P.Pi (D.model.disp A ≫ B)

lemma arr_subst (σ : Δ ⟶ Γ) : D.arr F P (σ ≫ A) (σ ≫ B) = σ ≫ D.arr F P A B := by
  unfold arr
  rw [← P.Pi_comp σ A rfl (D.model.disp A ≫ B), substWk_disp_assoc]

def bodies (T : F.Ty (D.model.ext A)) : G.Tm (P.Pi T) ≃ F.Tm T where
  toFun f := ⟨P.unLam T f.val f.property, P.unLam_tp ..⟩
  invFun b := ⟨P.lam T b.val b.property, P.lam_tp ..⟩
  left_inv _ := Subtype.ext (P.lam_unLam ..)
  right_inv _ := Subtype.ext (P.unLam_lam ..)

lemma bodies_subst (σ : Δ ⟶ Γ) (T : F.Ty (D.model.ext A)) (T' : F.Ty (D.model.ext (σ ≫ A)))
    (hT : T' = D.model.substWk σ A ≫ T) (f : G.Tm (P.Pi T)) (f' : G.Tm (P.Pi T'))
    (hf : f'.val = σ ≫ f.val) :
    (D.bodies F P (σ ≫ A) T' f').val = D.model.substWk σ A ≫ (D.bodies F P A T f).val := by
  subst T'
  obtain ⟨f',hf'⟩ := f'
  change f' = σ ≫ f.val at hf
  subst f'
  exact P.unLam_comp σ rfl f.val f.property

set_option backward.isDefEq.respectTransparency false in
def maps : F.Tm (D.model.disp A ≫ B) ≃ D.Map F A B where
  toFun t :=
    ⟨(F.square B).lift t.val.hom (D.pairMap A) (congrArg (fun f => f.hom) t.property),
      (F.square B).lift_snd ..⟩
  invFun f :=
    ⟨ObjectProperty.homMk (f.val ≫ F.x B), ObjectProperty.hom_ext _ (by
      change (f.val ≫ F.x B) ≫ F.p = D.pairMap A ≫ B.hom
      rw [Category.assoc, (F.square B).w, ← Category.assoc, f.property])⟩
  left_inv _ := Subtype.ext (ObjectProperty.hom_ext _ ((F.square B).lift_fst ..))
  right_inv f := Subtype.ext ((F.square B).hom_ext
    ((F.square B).lift_fst ..) (((F.square B).lift_snd ..).trans f.property.symm))

def readMap : G.Tm (D.arr F P A B) ≃ D.Map F A B :=
  (D.bodies F P A (D.model.disp A ≫ B)).trans (D.maps F A B)

theorem readMap_x (t : G.Tm (D.arr F P A B)) :
    (D.readMap F P A B t).val ≫ F.x B = (D.bodies F P A (D.model.disp A ≫ B) t).val.hom :=
  (F.square B).lift_fst ..

lemma readMap_subst (σ : Δ ⟶ Γ) (t : G.Tm (D.arr F P A B))
    (t' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (ht : t'.val = σ ≫ t.val) :
    (D.readMap F P _ _ t').val ≫ F.wk B σ = D.wk A σ ≫ (D.readMap F P _ _ t).val := by
  apply (F.square B).hom_ext
  · rw [Category.assoc, wk_x, readMap_x, Category.assoc, readMap_x]
    exact congrArg (fun f => f.hom) (D.bodies_subst F P A σ (D.model.disp A ≫ B)
      (D.model.disp (σ ≫ A) ≫ σ ≫ B) (by rw [substWk_disp_assoc]) t t' ht)
  · rw [Category.assoc, wk_p, ← Category.assoc, (D.readMap F P _ _ t').property,
      Category.assoc, (D.readMap F P _ _ t).property, wk_p]

end SimplicialHoTT.Classifier
