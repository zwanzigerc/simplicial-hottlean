/-
Modified from PaperLib at 6fbdced1 for Lean 4.34.1 and Mathlib d13f23b7: the slice pushforward
and its adjunction, extracted from the Formal Papers Authors'
PaperLib/CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean at
6fbdced1be1cb1154052f19f5ca64052e32dc819 (lines 139–572), with narrower imports, an
`open ConcreteCategory` and the closing `end`s.
Released under the Apache 2.0 license included in LICENSES/PaperLib.txt.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Dependent products in functor categories

For a morphism `f` of type-valued functors, `overPullbackPushforwardAdj f`
exhibits `overPushforward f` as the right adjoint to pullback on slices.
-/

public section

universe w v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

namespace FunctorToTypes

open ConcreteCategory

section SlicePushforward

variable {D : Type u} [Category.{v} D]

/-- Sections of `Y : Over P` over the comma fiber `(d ↓ D) ×_Q P` of a morphism `f : P ⟶ Q` in
`D ⥤ Type (max w v u)`. Each element over `d : D` consists of a base point `base : Q.obj d` and a
natural family of lifts `sec α p hp : Y.left.obj d'` for all morphisms `α : d ⟶ d'` and points
`p : P.obj d'` satisfying `f.app d' p = Q.map α base`. -/
structure OverPushforwardObj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) (d : D) :
    Type (max w v u) where
  /-- Base point in `Q.obj d`. -/
  base : Q.obj d
  /-- Section assigning a point in `Y.left.obj d'` to each `(α : d ⟶ d', p : P.obj d')` in the
  fiber over `Q.map α base`. -/
  sec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d'), f.app d' p = Q.map α base → Y.left.obj d'
  /-- Compatibility with the projection `Y.hom : Y.left ⟶ P`. -/
  hom_sec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d') (hp : f.app d' p = Q.map α base),
    Y.hom.app d' (sec α p hp) = p
  /-- Naturality of the section along morphisms `β : d' ⟶ d''` in `D`. -/
  naturality : ∀ {d' d'' : D} (α : d ⟶ d') (β : d' ⟶ d'') (p : P.obj d')
    (hp : f.app d' p = Q.map α base),
    Y.left.map β (sec α p hp) =
      sec (α ≫ β) (P.map β p)
        (by
          rw [← types_comp_apply (P.map β) (f.app d''), congr_hom (f.naturality β) p,
            types_comp_apply, hp, Q.map_comp, types_comp_apply])

/-- Extensionality for `OverPushforwardObj`: two local sections agree if and only if they have the
same base point and evaluate identically on every `(α : d ⟶ d', p)` over it. -/
@[ext]
lemma OverPushforwardObj.ext {P Q : D ⥤ Type (max w v u)} {f : P ⟶ Q} {Y : Over P} {d : D}
    {s t : OverPushforwardObj f Y d}
    (hbase : s.base = t.base)
    (hsec : ∀ {d' : D} (α : d ⟶ d') (p : P.obj d')
      (hs : f.app d' p = Q.map α s.base) (ht : f.app d' p = Q.map α t.base),
      s.sec α p hs = t.sec α p ht) :
    s = t := by
  cases s with
  | mk bs ss hs ns =>
    cases t with
    | mk bt st ht nt =>
      dsimp at hbase
      subst hbase
      congr
      funext d' α p h
      exact hsec α p h h

private lemma OverPushforwardObj.sec_congr {P Q : D ⥤ Type (max w v u)} {f : P ⟶ Q}
    {Y : Over P} {d : D} {s t : OverPushforwardObj f Y d} (hst : s = t)
    {d' : D} {α α' : d ⟶ d'} (hα : α = α') {p p' : P.obj d'} (hp : p = p')
    (hs : f.app d' p = Q.map α s.base) (ht : f.app d' p' = Q.map α' t.base) :
    s.sec α p hs = t.sec α' p' ht := by
  subst hst; subst hα; subst hp; rfl

/-- Presheaf of local sections `(d ↦ OverPushforwardObj f Y d) : D ⥤ Type (max w v u)`
associated to `f : P ⟶ Q` and `Y : Over P`. -/
@[expose]
def overPushforwardObjFunctor {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) :
    D ⥤ Type (max w v u) where
  obj d := OverPushforwardObj f Y d
  map {d₁ d₂} γ := ↾fun s ↦
    { base := Q.map γ s.base
      sec := fun {d'} α p hp ↦
        s.sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply])
      hom_sec := fun {d'} α p hp ↦
        s.hom_sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply])
      naturality := fun {d' d''} α β p hp ↦ by
        refine (s.naturality (γ ≫ α) β p
          (by rw [hp, Q.map_comp, types_comp_apply])).trans ?_
        have hsec : ∀ (δ : d₁ ⟶ d''), (γ ≫ α) ≫ β = δ →
            ∀ (h' : f.app d'' (P.map β p) = Q.map δ s.base),
            s.sec ((γ ≫ α) ≫ β) (P.map β p)
              (by
                rw [← types_comp_apply (P.map β) (f.app d''),
                  congr_hom (f.naturality β) p, types_comp_apply, hp, Q.map_comp,
                  types_comp_apply, Q.map_comp, types_comp_apply]) =
              s.sec δ (P.map β p) h' := by
          rintro δ rfl _; rfl
        exact hsec (γ ≫ α ≫ β) (Category.assoc γ α β) _ }
  map_id d := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
    apply OverPushforwardObj.ext
    · simp
    · intro d' α p hs ht
      change s.sec (𝟙 d ≫ α) p _ = s.sec α p ht
      have hsec : ∀ (δ : d ⟶ d'), 𝟙 d ≫ α = δ →
          ∀ (h₁ : f.app d' p = Q.map (𝟙 d ≫ α) s.base)
          (h₂ : f.app d' p = Q.map δ s.base),
          s.sec (𝟙 d ≫ α) p h₁ = s.sec δ p h₂ := by
        rintro δ rfl _ _; rfl
      exact hsec α (Category.id_comp α) _ ht
  map_comp {d₁ d₂ d₃} γ₁ γ₂ :=
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · simp
      · intro d' α p hs ht
        change s.sec ((γ₁ ≫ γ₂) ≫ α) p _ = s.sec (γ₁ ≫ γ₂ ≫ α) p _
        have hsec : ∀ (δ : d₁ ⟶ d'), (γ₁ ≫ γ₂) ≫ α = δ →
            ∀ (h₁ : f.app d' p = Q.map ((γ₁ ≫ γ₂) ≫ α) s.base)
            (h₂ : f.app d' p = Q.map δ s.base),
            s.sec ((γ₁ ≫ γ₂) ≫ α) p h₁ = s.sec δ p h₂ := by
          rintro δ rfl _ _; rfl
        exact hsec (γ₁ ≫ γ₂ ≫ α) (Category.assoc γ₁ γ₂ α) _ _

/-- Dependent product (pushforward) functor `Over P ⥤ Over Q` along `f : P ⟶ Q` in the functor
category `D ⥤ Type (max w v u)`. -/
@[expose]
def overPushforward {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) : Over P ⥤ Over Q where
  obj Y := Over.mk
    ({ app := fun _ ↦ ↾fun s ↦ s.base
       naturality := fun _ _ _ ↦ rfl } : overPushforwardObjFunctor f Y ⟶ Q)
  map {Y Y'} g := Over.homMk
    ({ app := fun d ↦ ↾fun s ↦
        { base := s.base
          sec := fun {d'} α p hp ↦ g.left.app d' (s.sec α p hp)
          hom_sec := fun {d'} α p hp ↦ by
            have hw : (g.left ≫ Y'.hom).app d' (s.sec α p hp) =
                Y.hom.app d' (s.sec α p hp) := congr_hom (congr_app (Over.w g) d') _
            exact hw.trans (s.hom_sec α p hp)
          naturality := fun {d' d''} α β p hp ↦ by
            have hnat : Y'.left.map β (g.left.app d' (s.sec α p hp)) =
                g.left.app d'' (Y.left.map β (s.sec α p hp)) :=
              (congr_hom (g.left.naturality β) (s.sec α p hp)).symm
            rw [hnat, s.naturality α β p hp] }
       naturality := fun {d₁ d₂} γ ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
          apply OverPushforwardObj.ext
          · rfl
          · intro d' α p _ _
            rfl } : overPushforwardObjFunctor f Y ⟶ overPushforwardObjFunctor f Y')
    rfl
  map_id Y := Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · rfl
      · intro d' α p _ _
        rfl
  map_comp g h := Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
      apply OverPushforwardObj.ext
      · rfl
      · intro d' α p _ _
        rfl

/-- Definitional description of `(overPushforward f).obj Y`. -/
theorem overPushforward_obj_def {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) :
    (overPushforward f).obj Y =
      Over.mk
        ({ app := fun _ ↦ ↾fun s ↦ s.base
           naturality := fun _ _ _ ↦ rfl } : overPushforwardObjFunctor f Y ⟶ Q) :=
  rfl

/-- Underlying presheaf of `(overPushforward f).obj Y` evaluates at `d : D` to
`OverPushforwardObj f Y d`. -/
lemma overPushforward_obj_left_obj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    (d : D) : ((overPushforward f).obj Y).left.obj d = OverPushforwardObj f Y d := rfl

/-- Base coordinate of the functorial action of `(overPushforward f).obj Y` along
`γ : d₁ ⟶ d₂`. -/
@[simp, grind =]
lemma overPushforward_obj_left_map_base {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    {d₁ d₂ : D} (γ : d₁ ⟶ d₂) (s : OverPushforwardObj f Y d₁) :
    (((overPushforward f).obj Y).left.map γ s).base = Q.map γ s.base := rfl

/-- Section coordinate of the functorial action of `(overPushforward f).obj Y` along
`γ : d₁ ⟶ d₂`. -/
@[simp, grind =]
lemma overPushforward_obj_left_map_sec {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P)
    {d₁ d₂ d' : D} (γ : d₁ ⟶ d₂) (s : OverPushforwardObj f Y d₁) (α : d₂ ⟶ d') (p : P.obj d')
    (hp : f.app d' p = Q.map α (Q.map γ s.base)) :
    (((overPushforward f).obj Y).left.map γ s).sec α p hp =
      s.sec (γ ≫ α) p (by rw [hp, Q.map_comp, types_comp_apply]) := rfl

/-- Structure map of `(overPushforward f).obj Y` at `d : D` projects to `.base`. -/
@[simp, grind =]
lemma overPushforward_obj_hom_app {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) (Y : Over P) (d : D)
    (s : OverPushforwardObj f Y d) :
    ((overPushforward f).obj Y).hom.app d s = s.base := rfl

/-- Base coordinate of `(overPushforward f).map g` at `d : D`. -/
@[simp, grind =]
lemma overPushforward_map_left_app_base {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {Y Y' : Over P} (g : Y ⟶ Y') (d : D) (s : OverPushforwardObj f Y d) :
    (((overPushforward f).map g).left.app d s).base = s.base := rfl

/-- Section coordinate of `(overPushforward f).map g` at `d : D`. -/
@[simp, grind =]
lemma overPushforward_map_left_app_sec {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {Y Y' : Over P} (g : Y ⟶ Y') {d d' : D} (s : OverPushforwardObj f Y d)
    (α : d ⟶ d') (p : P.obj d') (hp : f.app d' p = Q.map α s.base) :
    (((overPushforward f).map g).left.app d s).sec α p hp =
      g.left.app d' (s.sec α p hp) := rfl

private noncomputable def evalPullbackIsLimit {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) :
    IsLimit (PullbackCone.mk
      ((pullback.fst X.hom f).app d)
      ((pullback.snd X.hom f).app d)
      (by
        change ((evaluation D (Type (max w v u))).obj d).map (pullback.fst X.hom f) ≫
            ((evaluation D (Type (max w v u))).obj d).map X.hom =
          ((evaluation D (Type (max w v u))).obj d).map (pullback.snd X.hom f) ≫
            ((evaluation D (Type (max w v u))).obj d).map f
        rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])) :=
  isLimitPullbackConeMapOfIsLimit ((evaluation D (Type (max w v u))).obj d)
    pullback.condition (pullbackIsPullback X.hom f)

private noncomputable def evalPullbackPt {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback X.hom f).obj d :=
  (PullbackCone.IsLimit.equivPullbackObj (evalPullbackIsLimit f X d)).symm ⟨(x, p), h⟩

private lemma evalPullbackPt_fst {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback.fst X.hom f).app d (evalPullbackPt f X d x p h) = x :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst (evalPullbackIsLimit f X d) ⟨(x, p), h⟩

private lemma evalPullbackPt_snd {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) (x : X.left.obj d) (p : P.obj d)
    (h : X.hom.app d x = f.app d p) :
    (pullback.snd X.hom f).app d (evalPullbackPt f X d x p h) = p :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd (evalPullbackIsLimit f X d) ⟨(x, p), h⟩

private lemma evalPullback_ext {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) (d : D) {z₁ z₂ : (pullback X.hom f).obj d}
    (hfst : (pullback.fst X.hom f).app d z₁ = (pullback.fst X.hom f).app d z₂)
    (hsnd : (pullback.snd X.hom f).app d z₁ = (pullback.snd X.hom f).app d z₂) :
    z₁ = z₂ :=
  PullbackCone.IsLimit.type_ext (evalPullbackIsLimit f X d) hfst hsnd

private lemma map_evalPullbackPt {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) {d' d'' : D} (β : d' ⟶ d'') (x : X.left.obj d') (p : P.obj d')
    (h : X.hom.app d' x = f.app d' p)
    (h' : X.hom.app d'' (X.left.map β x) = f.app d'' (P.map β p)) :
    (pullback X.hom f).map β (evalPullbackPt f X d' x p h) =
      evalPullbackPt f X d'' (X.left.map β x) (P.map β p) h' := by
  apply evalPullback_ext f X d''
  · have hnat : (pullback.fst X.hom f).app d''
        ((pullback X.hom f).map β (evalPullbackPt f X d' x p h)) =
        X.left.map β ((pullback.fst X.hom f).app d' (evalPullbackPt f X d' x p h)) :=
      congr_hom ((pullback.fst X.hom f).naturality β) (evalPullbackPt f X d' x p h)
    rw [hnat, evalPullbackPt_fst, evalPullbackPt_fst]
  · have hnat : (pullback.snd X.hom f).app d''
        ((pullback X.hom f).map β (evalPullbackPt f X d' x p h)) =
        P.map β ((pullback.snd X.hom f).app d' (evalPullbackPt f X d' x p h)) :=
      congr_hom ((pullback.snd X.hom f).naturality β) (evalPullbackPt f X d' x p h)
    rw [hnat, evalPullbackPt_snd, evalPullbackPt_snd]

private lemma toFun_fiber_eq {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    (X : Over Q) {d d' : D} (α : d ⟶ d') (x : X.left.obj d) (p : P.obj d')
    (hp : f.app d' p = Q.map α (X.hom.app d x)) :
    X.hom.app d' (X.left.map α x) = f.app d' p := by
  have hnat : X.hom.app d' (X.left.map α x) = Q.map α (X.hom.app d x) :=
    congr_hom (X.hom.naturality α) x
  exact hnat.trans hp.symm

private lemma invFun_fiber_eq {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (v : X ⟶ (overPushforward f).obj Y)
    (d : D) (z : (pullback X.hom f).obj d) :
    f.app d ((pullback.snd X.hom f).app d z) =
      Q.map (𝟙 d) (v.left.app d ((pullback.fst X.hom f).app d z)).base := by
  have hcond : (pullback.fst X.hom f ≫ X.hom).app d z =
      (pullback.snd X.hom f ≫ f).app d z :=
    congr_hom (congr_app (pullback.condition (f := X.hom) (g := f)) d) z
  have hv : (v.left.app d ((pullback.fst X.hom f).app d z)).base =
      X.hom.app d ((pullback.fst X.hom f).app d z) :=
    congr_hom (congr_app (Over.w v) d) _
  rw [hv, Q.map_id, types_id_apply]
  exact hcond.symm

private noncomputable def homEquivToFun {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (u : (Over.pullback f).obj X ⟶ Y) :
    X ⟶ (overPushforward f).obj Y :=
  Over.homMk
    { app := fun d ↦ ↾fun x ↦
        { base := X.hom.app d x
          sec := fun {d'} α p hp ↦
            u.left.app d' (evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp))
          hom_sec := fun {d'} α p hp ↦ by
            let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp)
            have hw : (u.left ≫ Y.hom).app d' z = ((Over.pullback f).obj X).hom.app d' z :=
              congr_hom (congr_app (Over.w u) d') z
            exact hw.trans (evalPullbackPt_snd f X d' (X.left.map α x) p
              (toFun_fiber_eq f X α x p hp))
          naturality := fun {d' d''} α β p hp ↦ by
            let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hp)
            have hnat : Y.left.map β (u.left.app d' z) =
                u.left.app d'' ((pullback X.hom f).map β z) :=
              (congr_hom (u.left.naturality β) z).symm
            rw [hnat, map_evalPullbackPt f X β (X.left.map α x) p
                (toFun_fiber_eq f X α x p hp) (by
              rw [← types_comp_apply (X.left.map α) (X.left.map β), ← X.left.map_comp]
              exact toFun_fiber_eq f X (α ≫ β) x (P.map β p)
                (by
                  rw [← types_comp_apply (P.map β) (f.app d''),
                    congr_hom (f.naturality β) p, types_comp_apply, hp, Q.map_comp,
                    types_comp_apply]))]
            congr 1
            apply evalPullback_ext f X d''
            · simp only [evalPullbackPt_fst, X.left.map_comp, types_comp_apply]
            · simp only [evalPullbackPt_snd] }
      naturality := fun {d₁ d₂} γ ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
          apply OverPushforwardObj.ext
          · exact congr_hom (X.hom.naturality γ) x
          · intro d' α p hs ht
            change u.left.app d'
                (evalPullbackPt f X d' (X.left.map α (X.left.map γ x)) p _) =
              u.left.app d' (evalPullbackPt f X d' (X.left.map (γ ≫ α) x) p _)
            congr 1
            apply evalPullback_ext f X d'
            · simp only [evalPullbackPt_fst, X.left.map_comp, types_comp_apply]
            · simp only [evalPullbackPt_snd] }
    rfl

private noncomputable def homEquivInvFun {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q)
    {X : Over Q} {Y : Over P} (v : X ⟶ (overPushforward f).obj Y) :
    (Over.pullback f).obj X ⟶ Y :=
  Over.homMk
    { app := fun d ↦ ↾fun z ↦
        (v.left.app d ((pullback.fst X.hom f).app d z)).sec (𝟙 d)
          ((pullback.snd X.hom f).app d z) (invFun_fiber_eq f v d z)
      naturality := fun {d d'} β ↦
        ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z ↦ by
          let x : X.left.obj d := (pullback.fst X.hom f).app d z
          let p : P.obj d := (pullback.snd X.hom f).app d z
          let z' : (pullback X.hom f).obj d' := (pullback X.hom f).map β z
          have hfst : (pullback.fst X.hom f).app d' z' = X.left.map β x :=
            congr_hom ((pullback.fst X.hom f).naturality β) z
          have hsnd : (pullback.snd X.hom f).app d' z' = P.map β p :=
            congr_hom ((pullback.snd X.hom f).naturality β) z
          have hvnat : v.left.app d' (X.left.map β x) =
              ((overPushforward f).obj Y).left.map β (v.left.app d x) :=
            congr_hom (v.left.naturality β) x
          change (v.left.app d' ((pullback.fst X.hom f).app d' z')).sec (𝟙 d')
              ((pullback.snd X.hom f).app d' z') (invFun_fiber_eq f v d' z') =
            Y.left.map β ((v.left.app d x).sec (𝟙 d) p (invFun_fiber_eq f v d z))
          rw [(v.left.app d x).naturality (𝟙 d) β p (invFun_fiber_eq f v d z)]
          have hr : (v.left.app d' ((pullback.fst X.hom f).app d' z')).sec (𝟙 d')
              ((pullback.snd X.hom f).app d' z') (invFun_fiber_eq f v d' z') =
              (((overPushforward f).obj Y).left.map β (v.left.app d x)).sec (𝟙 d')
                (P.map β p)
                (by
                  have hv' : (v.left ≫ ((overPushforward f).obj Y).hom).app d x =
                      X.hom.app d x :=
                    congr_hom (congr_app (Over.w v) d) x
                  have hv : (v.left.app d x).base = X.hom.app d x := hv'
                  have hcond : X.hom.app d x = f.app d p :=
                    congr_hom (congr_app (pullback.condition (f := X.hom) (g := f)) d) z
                  erw [overPushforward_obj_left_map_base]
                  rw [hv, hcond, Q.map_id, types_id_apply,
                    ← types_comp_apply (P.map β) (f.app d'), congr_hom (f.naturality β) p,
                    types_comp_apply]) :=
            OverPushforwardObj.sec_congr (by rw [hfst, hvnat]) rfl hsnd _ _
          rw [hr]
          erw [overPushforward_obj_left_map_sec]
          exact OverPushforwardObj.sec_congr rfl
            ((Category.comp_id β).trans (Category.id_comp β).symm) rfl _ _ }
    (by
      ext d z
      exact (v.left.app d ((pullback.fst X.hom f).app d z)).hom_sec (𝟙 d)
        ((pullback.snd X.hom f).app d z) (invFun_fiber_eq f v d z))

/-- Canonical adjunction `Over.pullback f ⊣ overPushforward f` for any morphism `f : P ⟶ Q` in the
functor category `D ⥤ Type (max w v u)`. -/
noncomputable def overPullbackPushforwardAdj {P Q : D ⥤ Type (max w v u)} (f : P ⟶ Q) :
    Over.pullback f ⊣ overPushforward f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := homEquivToFun f
          invFun := homEquivInvFun f
          left_inv := fun u ↦ by
            refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
              ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z ↦ ?_
            change u.left.app d _ = u.left.app d z
            congr 1
            apply evalPullback_ext f X d
            · rw [evalPullbackPt_fst, X.left.map_id, types_id_apply]
            · rw [evalPullbackPt_snd]
          right_inv := fun v ↦ by
            refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
              ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
            apply OverPushforwardObj.ext
            · exact (congr_hom (congr_app (Over.w v) d) x).symm
            · intro d' α p hs ht
              dsimp [homEquivToFun, homEquivInvFun]
              let z := evalPullbackPt f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hvnat : v.left.app d' (X.left.map α x) =
                  ((overPushforward f).obj Y).left.map α (v.left.app d x) :=
                congr_hom (v.left.naturality α) x
              have hfst : (pullback.fst X.hom f).app d' z = X.left.map α x :=
                evalPullbackPt_fst f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hsnd : (pullback.snd X.hom f).app d' z = p :=
                evalPullbackPt_snd f X d' (X.left.map α x) p (toFun_fiber_eq f X α x p hs)
              have hproof : f.app d' p =
                  Q.map (𝟙 d')
                    (((overPushforward f).obj Y).left.map α (v.left.app d x)).base := by
                erw [overPushforward_obj_left_map_base]
                rw [Q.map_id, types_id_apply]
                exact ht
              have heq : (v.left.app d' ((pullback.fst X.hom f).app d' z)).sec (𝟙 d')
                  ((pullback.snd X.hom f).app d' z) (invFun_fiber_eq f v d' z) =
                  (((overPushforward f).obj Y).left.map α (v.left.app d x)).sec
                    (𝟙 d') p hproof :=
                OverPushforwardObj.sec_congr (by rw [hfst, hvnat]) rfl hsnd _ _
              refine heq.trans ?_
              erw [overPushforward_obj_left_map_sec]
              exact OverPushforwardObj.sec_congr rfl (Category.comp_id α) rfl _ ht }
      homEquiv_naturality_left_symm := fun {X' X Y} h v ↦ by
        refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
          ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z' ↦ ?_
        dsimp [homEquivInvFun]
        have hfst : (pullback.fst X.hom f).app d (((Over.pullback f).map h).left.app d z') =
            h.left.app d ((pullback.fst X'.hom f).app d z') := by
          exact congr_hom (congr_app (pullback.lift_fst (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left) (pullback.snd X'.hom f) _) d) z'
        have hsnd : (pullback.snd X.hom f).app d (((Over.pullback f).map h).left.app d z') =
            (pullback.snd X'.hom f).app d z' := by
          exact congr_hom (congr_app (pullback.lift_snd (f := X.hom) (g := f)
            (pullback.fst X'.hom f ≫ h.left) (pullback.snd X'.hom f) _) d) z'
        change (v.left.app d (h.left.app d ((pullback.fst X'.hom f).app d z'))).sec (𝟙 d)
            ((pullback.snd X'.hom f).app d z') _ =
          (v.left.app d ((pullback.fst X.hom f).app d
            (((Over.pullback f).map h).left.app d z'))).sec (𝟙 d)
            ((pullback.snd X.hom f).app d (((Over.pullback f).map h).left.app d z')) _
        exact OverPushforwardObj.sec_congr (congrArg (v.left.app d) hfst.symm) rfl hsnd.symm _ _
      homEquiv_naturality_right := fun {X Y Y'} u g ↦ by
        refine Over.OverMorphism.ext <| NatTrans.ext <| funext fun d ↦
          ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
        apply OverPushforwardObj.ext
        · rfl
        · intro d' α p _ _
          rfl }

end SlicePushforward

end FunctorToTypes

end PaperLib.CategoryTheory
