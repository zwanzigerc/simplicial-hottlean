import SimplicialHoTT.NaturalModel.PolynomialCore
import SimplicialHoTT.Simplicial.Clan.SmallPi

/-!
# The HoTTLean polynomial on Kan contexts

For a display p : E → U, represent a code A : Γ → U and an arrow
Γ.A → X by the domain of Π_p (X × E → E). We use the actual slice
adjunction on simplicial sets. The comparison with the chosen
context extension is explicit, including naturality in Γ and X.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open Model Model.StructuredUniverse
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.ClanPresentation.KanPolynomial
universe v
variable (M : StructuredUniverse KanDisplay.{v}) {Γ Δ : Kan.{v}}
  {X Y : Kan.{v}}


-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
lemma ambient (A : Γ ⟶ M.Ty) :
    IsPullback (M.var A).hom (M.disp A).hom M.tp.hom A.hom := by
  let U := kan.asUniverse M.tp.hom M.Ty.property M.morphismProperty
  let a : Γ ⟶ U.Ty := A
  have h : IsPullback (M.var A) (M.disp A) U.tp a := M.disp_pullback A
  let e := (U.cartesian a).isoIsPullback _ _ h
  have H : IsPullback (U.var a).hom (U.disp a).hom M.tp.hom A.hom :=
    IsPullback.of_hasPullback _ _
  refine H.of_iso (fibrantContexts.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) ((U.cartesian a).isoIsPullback_hom_fst _ _ h).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) ((U.cartesian a).isoIsPullback_hom_snd _ _ h).symm

abbrev domIso (A : Γ ⟶ M.Ty) := (ambient M A).flip.isoPullback

abbrev constant (X : Kan.{v}) : Over M.Tm.obj :=
  Over.mk (pullback.snd (terminal.from X.obj) (terminal.from M.Tm.obj))

abbrev pr (X : Kan.{v}) : (constant M X).left ⟶ X.obj :=
  pullback.fst _ _

def constantMap (g : X ⟶ Y) : constant M X ⟶ constant M Y :=
  Over.homMk (pullback.lift (pr M X ≫ g.hom) (constant M X).hom
    (terminalIsTerminal.hom_ext _ _)) (pullback.lift_snd ..)

theorem constantMap_cartesian (g : X ⟶ Y) :
    IsPullback (pr M X) (constantMap M g).left g.hom (pr M Y) := by
  refine IsPullback.of_bot (v₂₁ := (constant M Y).hom) (v₂₂ := terminal.from Y.obj)
    ?_ (pullback.lift_fst ..).symm (IsPullback.of_hasPullback _ _)
  rw [Over.w, terminalIsTerminal.hom_ext (g.hom ≫ _) (terminal.from X.obj)]
  exact IsPullback.of_hasPullback _ _

abbrev push (X : Kan.{v}) := (ssetPi M.tp.hom).obj (constant M X)

def context (X : Kan.{v}) : Kan.{v} :=
  ⟨(push M X).left, kan.domain M.Ty.property ((fibration_iff _).mp
    (ssetPi_fibration M.tp.hom (constant M X) ((fibration_iff _).mpr M.morphismProperty)
      ((fibration_iff _).mpr (kan.baseChange (IsPullback.of_hasPullback _ _)
        (kan.toTerminal X.property)))))⟩

def head (X : Kan.{v}) : context M X ⟶ M.Ty := ObjectProperty.homMk (push M X).hom

def intoConstant (A : Γ ⟶ M.Ty) (X : Kan.{v}) :
    (M.ext A ⟶ X) ≃ ((Over.pullback M.tp.hom).obj (Over.mk A.hom) ⟶ constant M X) where
  toFun B := Over.homMk (pullback.lift ((domIso M A).inv ≫ B.hom)
    (pullback.snd A.hom M.tp.hom) (terminalIsTerminal.hom_ext _ _)) (pullback.lift_snd ..)
  invFun f := ObjectProperty.homMk ((domIso M A).hom ≫ f.left ≫ pr M X)
  left_inv B := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, Over.homMk_left, pr, pullback.lift_fst,
      Iso.hom_inv_id_assoc]
  right_inv f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [ObjectProperty.homMk_hom, Over.homMk_left, pullback.lift_fst,
        Iso.inv_hom_id_assoc, pr]
    · exact (pullback.lift_snd ..).trans (Over.w f).symm


def sections (A : Γ ⟶ M.Ty) (X : Kan.{v}) :
    (M.ext A ⟶ X) ≃ (Over.mk A.hom ⟶ push M X) :=
  (intoConstant M A X).trans ((ssetPiAdjunction M.tp.hom).homEquiv _ _)

def overHom {A : Γ ⟶ M.Ty} {A' : Δ ⟶ M.Ty} (σ : Δ ⟶ Γ) (e : σ ≫ A = A') :
    Over.mk A'.hom ⟶ Over.mk A.hom :=
  Over.homMk σ.hom (congrArg (fun f => f.hom) e)

lemma wk_square (A : Γ ⟶ M.Ty) (A' : Δ ⟶ M.Ty) (σ : Δ ⟶ Γ) (e : σ ≫ A = A') :
    (domIso M A').inv ≫ (M.substWk σ A A' e).hom =
      ((Over.pullback M.tp.hom).map (overHom M σ e)).left ≫ (domIso M A).inv := by
  apply (ambient M A).hom_ext
  · have h : (M.substWk σ A A' e).hom ≫ (M.var A).hom = (M.var A').hom :=
      congrArg (fun f => f.hom) (M.substWk_var σ A A' e)
    simp only [Category.assoc, h, domIso, IsPullback.isoPullback_inv_snd,
      Over.pullback_map_left, Over.mk_hom, pullback.lift_snd]
  · have h : (M.substWk σ A A' e).hom ≫ (M.disp A).hom = (M.disp A').hom ≫ σ.hom :=
      congrArg (fun f => f.hom) (M.substWk_disp σ A A' e)
    simp only [Category.assoc, h, domIso, IsPullback.isoPullback_inv_fst_assoc,
      IsPullback.isoPullback_inv_fst, Over.pullback_map_left, Over.mk_hom, pullback.lift_fst,
      overHom, Over.homMk_left]

theorem sections_left (A : Γ ⟶ M.Ty) (A' : Δ ⟶ M.Ty) (σ : Δ ⟶ Γ)
    (e : σ ≫ A = A') (B : M.ext A ⟶ X) :
    sections M A' X (M.substWk σ A A' e ≫ B) =
      overHom M σ e ≫ sections M A X B := by
  unfold sections
  rw [Equiv.trans_apply, Equiv.trans_apply, ← Adjunction.homEquiv_naturality_left]
  apply congrArg
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [intoConstant, Equiv.coe_fn_mk, Over.homMk_left, Over.comp_left, Category.assoc,
      pullback.lift_fst, ObjectProperty.FullSubcategory.comp_hom]
    rw [← Category.assoc, wk_square M A A' σ e, Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm

theorem sections_right (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) (g : X ⟶ Y) :
    sections M A Y (B ≫ g) =
      sections M A X B ≫ (ssetPi M.tp.hom).map (constantMap M g) := by
  unfold sections
  rw [Equiv.trans_apply, Equiv.trans_apply, ← Adjunction.homEquiv_naturality_right]
  apply congrArg
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [intoConstant, constantMap, Equiv.coe_fn_mk, Over.homMk_left, Over.comp_left,
      Category.assoc, pr, pullback.lift_fst, ObjectProperty.FullSubcategory.comp_hom,
      pullback.lift_fst_assoc]
  · exact (Over.w _).trans (Over.w _).symm

def evaluate (X : Kan.{v}) : M.ext (head M X) ⟶ X :=
  (sections M (head M X) X).symm (Over.homMk (𝟙 _) (Category.id_comp _))

lemma evaluate_section (X : Kan.{v}) :
    (sections M (head M X) X (evaluate M X)).left = 𝟙 _ := by
  rw [evaluate, Equiv.apply_symm_apply]
  rfl

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
lemma evaluate_natural (A : Γ ⟶ M.Ty) (f : Γ ⟶ context M X) (e : f ≫ head M X = A) :
    (sections M A X (M.substWk f (head M X) A e ≫ evaluate M X)).left = f.hom := by
  rw [sections_left, Over.comp_left, evaluate_section, Category.comp_id]
  rfl

def pair (X : Kan.{v}) : UniversalPair M X where
  obj := context M X
  a := head M X
  b := evaluate M X
  pack A B := ObjectProperty.homMk (sections M A X B).left
  first A B := ObjectProperty.hom_ext _ (Over.w (sections M A X B))
  second A B := by
    apply (sections M A X).injective
    apply Over.OverMorphism.ext
    exact evaluate_natural M A _ _
  unique A B f e h := by
    apply ObjectProperty.hom_ext
    rw [← h]
    exact (evaluate_natural M A f e).symm

instance polynomials : HasPolynomials KanDisplay.{v} where
  pair := pair

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
theorem map_eq (g : X ⟶ Y) :
    (M.Ptp.map g).hom = ((ssetPi M.tp.hom).map (constantMap M g)).left := by
  change (sections M (head M X) Y (evaluate M X ≫ g)).left = _
  rw [sections_right, Over.comp_left, evaluate_section, Category.id_comp]

end SimplicialHoTT.ClanPresentation.KanPolynomial
