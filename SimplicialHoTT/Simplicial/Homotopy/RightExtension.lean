/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
module

public import SimplicialHoTT.Simplicial.Homotopy.Whitehead

/-!
# Extending a right inverse and its specified homotopy

Let `f : X ⟶ Y` be a weak equivalence over `B` between Kan fibrations `p` and `q`, and let
`y : Y' ⟶ Y` be a monomorphism. `extend_right` shows that a map `g : Y' ⟶ X` over `B`, given
with a homotopy over `B` from `g ≫ f` to `y`, extends to a map `G : Y ⟶ X` over `B` with a
homotopy over `B` from `G ≫ f` to the identity of `Y`. The extension restricts to `g` and to the
given homotopy as equalities of maps.

The relative mapping path object `RelativePath.obj q f` consists of an element of `X` and a path
in `Y` starting at its image, constant over the base. When `q` is a Kan fibration, its
projection `source` to `X` lifts against monomorphisms. When `q` and `f ≫ q` are Kan
fibrations, its endpoint `target` in `Y` is a fibration, and a weak equivalence whenever the
original map is one. The given data then form a lifting problem against `y`, and the lift is a
section of `target` that gives the extension. When `f` is an identity, the same object is the
object of vertical paths of `q` (`Vertical.paths`, in
`SimplicialHoTT.Simplicial.PathTypes.VerticalFibration`).

## Main definitions

* `RelativePath.obj q f`: the relative mapping path object of `f` over `q`.
* `RelativePath.source`, `RelativePath.trace`, `RelativePath.target`: its starting point in `X`,
  its path and the endpoint of the path in `Y`.
* `RelativePath.mk`: the map into it given by a starting point and a path.

## Main results

* `RelativePath.source_rlp`: when `q` is a Kan fibration, the starting projection is a trivial
  fibration.
* `RelativePath.target_fibration`: when `q` and `f ≫ q` are Kan fibrations, so is the endpoint
  projection.
* `RelativePath.target_rlp`: if moreover `f` is a weak equivalence, the endpoint projection is a
  trivial fibration.
* `extend_right`: a partial right inverse and its homotopy extend simultaneously, as described
  above.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Labelled
namespace RelativePath
noncomputable section

variable {X Y Z B T U : SSet.{u}}

section Cylinders

private abbrev vertexFace (e : Fin 2) : (Δ[1] : SSet.{u}).Subcomplex :=
  stdSimplex.face {e}

private abbrev ends : (Δ[1] : SSet.{u}).Subcomplex := vertexFace 0 ⊔ vertexFace 1
private abbrev start : (vertexFace 0 : SSet.{u}) ⟶ ends := Subcomplex.homOfLE le_sup_left
private abbrev finish : (vertexFace 1 : SSet.{u}) ⟶ ends := Subcomplex.homOfLE le_sup_right

private lemma endsPushout (K : SSet.{u}) :
    IsPushout (K ◁ Subcomplex.homOfLE (bot_le : ⊥ ≤ vertexFace 0))
      (K ◁ Subcomplex.homOfLE (bot_le : ⊥ ≤ vertexFace 1))
      (K ◁ start) (K ◁ finish) := by
  have h : Subcomplex.BicartSq.{u} ⊥ (vertexFace 0) (vertexFace 1) ends :=
    ⟨rfl, by simp [vertexFace, stdSimplex.face_inter_face]⟩
  exact h.isPushout.map (tensorLeft K)

private lemma ends_ext {a b : Z ⊗ ends ⟶ Y} (h : Z ◁ start ≫ a = Z ◁ start ≫ b)
    (k : Z ◁ finish ≫ a = Z ◁ finish ≫ b) : a = b :=
  (endsPushout Z).hom_ext h k

private lemma whisker_start (V : SSet.{u}) :
    V ◁ start ≫ V ◁ ends.ι = fst _ _ ≫ ι₀ := by
  rw [← whiskerLeft_comp, show start ≫ ends.ι = (vertexFace 0).ι from rfl,
    ι₀_eq_isoProdDeltaZero_inv_δ₁, ← stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ]
  rw [← cancel_epi (V ◁ (stdSimplex.faceSingletonIso (0 : Fin 2)).hom),
    ← whiskerLeft_comp, whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom,
    Iso.hom_inv_id_assoc]

private lemma whisker_finish (V : SSet.{u}) :
    V ◁ finish ≫ V ◁ ends.ι = fst _ _ ≫ ι₁ := by
  rw [← whiskerLeft_comp, show finish ≫ ends.ι = (vertexFace 1).ι from rfl,
    ι₁_eq_isoProdDeltaZero_inv_δ₀, ← stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ]
  rw [← cancel_epi (V ◁ (stdSimplex.faceSingletonIso (1 : Fin 2)).hom),
    ← whiskerLeft_comp, whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom,
    Iso.hom_inv_id_assoc]

private theorem fillCylinder {i : T ⟶ U} (hi : anodyneExtensions i)
    (q : Y ⟶ B) [Fibration q] (a b : U ⟶ Y) (h : a ≫ q = b ≫ q)
    (H : T ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = i ≫ a) (h₁ : ι₁ ≫ H = i ≫ b)
    (ho : H ≫ q = fst _ _ ≫ i ≫ b ≫ q) :
    ∃ K : U ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧
      K ≫ q = fst _ _ ≫ b ≫ q ∧ i ▷ Δ[1] ≫ K = H := by
  let ψ := (endsPushout U).desc (fst _ _ ≫ a) (fst _ _ ≫ b)
    (by ext _ ⟨_, x⟩; exact False.elim x.property)
  have ψ₀ : U ◁ start ≫ ψ = fst _ _ ≫ a := (endsPushout U).inl_desc _ _ _
  have ψ₁ : U ◁ finish ≫ ψ = fst _ _ ≫ b := (endsPushout U).inr_desc _ _ _
  have ψq : ψ ≫ q = fst U ends ≫ b ≫ q := by
    apply ends_ext
    · rw [← Category.assoc, ψ₀, Category.assoc, h, whiskerLeft_fst_assoc]
    · rw [← Category.assoc, ψ₁, Category.assoc, whiskerLeft_fst_assoc]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ends.ι
  have hP := anodyneExtensions_pushoutObjObjι' P hi
  have : HasLiftingProperty P.ι q := hP _ (mem_fibrations q)
  let φ : P.pt ⟶ Y := P.isPushout.desc ψ H (by
    change i ▷ (ends : SSet.{u}) ≫ ψ = T ◁ ends.ι ≫ H
    apply ends_ext
    · rw [whisker_exchange_assoc, ψ₀, whiskerRight_fst_assoc,
        ← Category.assoc (T ◁ start), whisker_start, Category.assoc, h₀]
    · rw [whisker_exchange_assoc, ψ₁, whiskerRight_fst_assoc,
        ← Category.assoc (T ◁ finish), whisker_finish, Category.assoc, h₁])
  have hl : P.inl ≫ φ = ψ := P.isPushout.inl_desc _ _ _
  have hr : P.inr ≫ φ = H := P.isPushout.inr_desc _ _ _
  have sq : CommSq φ P.ι q (fst U Δ[1] ≫ b ≫ q) := by
    refine ⟨P.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hl, ψq, P.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [← Category.assoc, hr, ho, P.inr_ι_assoc]
      exact (whiskerRight_fst_assoc _ _ _).symm
  have ends_lift : U ◁ ends.ι ≫ sq.lift = ψ := by
    rw [show U ◁ ends.ι = P.inl ≫ P.ι from P.inl_ι.symm, Category.assoc, sq.fac_left, hl]
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · rw [ι₀_eq_isoProdDeltaZero_inv_δ₁, ← stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ,
      show (vertexFace 0).ι = start ≫ ends.ι from rfl,
      Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ends_lift, ψ₀,
      whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom, Iso.inv_hom_id_assoc]
  · rw [ι₁_eq_isoProdDeltaZero_inv_δ₀, ← stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ,
      show (vertexFace 1).ι = finish ≫ ends.ι from rfl,
      Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ends_lift, ψ₁,
      whiskerLeft_fst_assoc, ← isoProdDeltaZero_hom, Iso.inv_hom_id_assoc]
  · rw [show i ▷ Δ[1] = P.inr ≫ P.ι from P.inr_ι.symm, Category.assoc, sq.fac_left, hr]

private theorem fillStart (i : T ⟶ U) [Mono i] (q : Y ⟶ B) [Fibration q] (a : U ⟶ Y)
    (H : T ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = i ≫ a)
    (ho : H ≫ q = fst _ _ ≫ i ≫ a ≫ q) :
    ∃ K : U ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = a ∧ K ≫ q = fst _ _ ≫ a ≫ q ∧ i ▷ Δ[1] ≫ K = H := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 0].ι
  have hP := anodyneExtensions_pushoutObjObjι P (.horn_ι 0)
  have : HasLiftingProperty P.ι q := hP _ (mem_fibrations q)
  have vertex (W : SSet.{u}) : W ◁ Λ[1, 0].ι = fst _ _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [horn_one_ι_eq_const, comp_const])
  let φ : P.pt ⟶ Y := P.isPushout.desc (fst _ _ ≫ a) H (by
    change i ▷ (Λ[1, 0] : SSet.{u}) ≫ fst _ _ ≫ a = T ◁ Λ[1, 0].ι ≫ H
    rw [vertex, Category.assoc, h₀, whiskerRight_fst_assoc])
  have hl : P.inl ≫ φ = fst _ _ ≫ a := P.isPushout.inl_desc _ _ _
  have hr : P.inr ≫ φ = H := P.isPushout.inr_desc _ _ _
  have sq : CommSq φ P.ι q (fst U Δ[1] ≫ a ≫ q) := by
    refine ⟨P.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hl, Category.assoc, P.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [← Category.assoc, hr, ho, P.inr_ι_assoc]
      exact (whiskerRight_fst_assoc _ _ _).symm
  refine ⟨sq.lift, ?_, sq.fac_right, ?_⟩
  · have e : U ◁ Λ[1, 0].ι ≫ sq.lift = fst _ _ ≫ a := by
      rw [show U ◁ Λ[1, 0].ι = P.inl ≫ P.ι from P.inl_ι.symm, Category.assoc, sq.fac_left, hl]
    rw [vertex, Category.assoc] at e
    have l := congrArg (lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U ≫ isoHornOneZero.hom) ≫ ·) e
    simpa only [lift_fst_assoc, lift_fst, Category.id_comp] using l
  · rw [show i ▷ Δ[1] = P.inr ≫ P.ι from P.inr_ι.symm, Category.assoc, sq.fac_left, hr]

end Cylinders

section Paths
open MonoidalClosed

private abbrev paths (Y : SSet.{u}) := (ihom Δ[1]).obj Y
private def run (a : T ⟶ paths Y) : T ⊗ Δ[1] ⟶ Y :=
  (β_ T Δ[1]).hom ≫ uncurry a
private def pack (H : T ⊗ Δ[1] ⟶ Y) : T ⟶ paths Y :=
  curry ((β_ T Δ[1]).inv ≫ H)

private lemma run_pack (H : T ⊗ Δ[1] ⟶ Y) : run (pack H) = H := by simp [run, pack]
private lemma pack_run (a : T ⟶ paths Y) : pack (run a) = a := by simp [pack, run]
private lemma run_inj : Function.Injective (run (T := T) (Y := Y)) :=
  fun a b h ↦ by rw [← pack_run a, ← pack_run b, h]

private lemma run_pre (i : T ⟶ U) (a : U ⟶ paths Y) :
    run (i ≫ a) = i ▷ Δ[1] ≫ run a := by
  rw [run, run, uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    BraidedCategory.braiding_naturality_left]

private lemma run_post (a : T ⟶ paths Y) (q : Y ⟶ B) :
    run (a ≫ (ihom Δ[1]).map q) = run a ≫ q := by
  rw [run, run, uncurry_natural_right, Category.assoc]

variable (q : Y ⟶ B) (f : X ⟶ Y)

private def fromPoint : X ⟶ Y ⊗ paths B :=
  lift f (pack (fst X Δ[1] ≫ f ≫ q))

private def fromPath : paths Y ⟶ Y ⊗ paths B :=
  lift (ι₀ ≫ run (𝟙 (paths Y))) ((ihom Δ[1]).map q)

/-- The relative mapping path object of `f` over `q`: a simplex `x` of `X` together with a path in
`Y` that starts at `f x` and projects to a constant path in `B`. The pullback imposes both the
start value and the condition that the path projects to the constant path in `B`. -/
def obj := pullback (fromPoint q f) (fromPath q)

/-- The starting point in `X`: the simplex whose image under `f` is the start of the path. -/
def source : obj q f ⟶ X := pullback.fst _ _
private def path : obj q f ⟶ paths Y := pullback.snd _ _
/-- The path, as a map from the cylinder on `obj q f` to `Y`. It starts at the image under `f` of
the starting point (`trace_zero`) and is constant over `B` (`trace_over`). -/
def trace : obj q f ⊗ Δ[1] ⟶ Y := run (path q f)
/-- The endpoint of the path, in `Y`. -/
def target : obj q f ⟶ Y := ι₁ ≫ trace q f

private lemma condition :
    source q f ≫ fromPoint q f = path q f ≫ fromPath q := pullback.condition

/-- The path starts at the image of the starting point under `f`. -/
lemma trace_zero : ι₀ ≫ trace q f = source q f ≫ f := by
  have e := congrArg (· ≫ fst Y (paths B)) (condition q f)
  rw [Category.assoc, Category.assoc, fromPoint, fromPath, lift_fst, lift_fst] at e
  rw [e, ← ι₀_comp_assoc, ← run_pre, Category.comp_id]
  rfl

/-- The path is constant over `B`, at the image of the starting point. -/
lemma trace_over : trace q f ≫ q = fst _ _ ≫ source q f ≫ f ≫ q := by
  have e := congrArg (· ≫ snd Y (paths B)) (condition q f)
  rw [Category.assoc, Category.assoc, fromPoint, fromPath, lift_snd, lift_snd] at e
  rw [trace, ← run_post, ← e, run_pre, run_pack, whiskerRight_fst_assoc]

/-- The endpoint lies over the same simplex of `B` as the image of the starting point. -/
lemma target_over : target q f ≫ q = source q f ≫ f ≫ q := by
  rw [target, Category.assoc, trace_over, ι₁_fst_assoc]

variable {q f}

private lemma compatible (x : T ⟶ X) (H : T ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = x ≫ f) (ho : H ≫ q = fst _ _ ≫ x ≫ f ≫ q) :
    x ≫ fromPoint q f = pack H ≫ fromPath q := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, fromPoint, fromPath, lift_fst, lift_fst,
      ← ι₀_comp_assoc, ← run_pre, Category.comp_id, run_pack, h₀]
  · rw [Category.assoc, Category.assoc, fromPoint, fromPath, lift_snd, lift_snd]
    apply run_inj
    rw [run_pre, run_pack, run_post, run_pack, ho, whiskerRight_fst_assoc]

/-- The map into the relative mapping path object given by a starting point `x : T ⟶ X` and a
homotopy `H` that starts at `x ≫ f` and is constant over `B`. -/
def mk (x : T ⟶ X) (H : T ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = x ≫ f) (ho : H ≫ q = fst _ _ ≫ x ≫ f ≫ q) : T ⟶ obj q f :=
  pullback.lift x (pack H) (compatible x H h₀ ho)

variable {x : T ⟶ X} {H : T ⊗ Δ[1] ⟶ Y}
    {h₀ : ι₀ ≫ H = x ≫ f} {ho : H ≫ q = fst _ _ ≫ x ≫ f ≫ q}

/-- The starting point of `mk x H h₀ ho` is `x`. -/
lemma mk_source : mk x H h₀ ho ≫ source q f = x := pullback.lift_fst _ _ _

/-- The path of `mk x H h₀ ho` is `H`. -/
lemma mk_trace : mk x H h₀ ho ▷ Δ[1] ≫ trace q f = H := by
  rw [trace, ← run_pre, show mk x H h₀ ho ≫ path q f = pack H from pullback.lift_snd _ _ _,
    run_pack]

/-- The endpoint of `mk x H h₀ ho` is the end of `H`. -/
lemma mk_target : mk x H h₀ ho ≫ target q f = ι₁ ≫ H := by
  rw [target, ← ι₁_comp_assoc, mk_trace]

/-- A map into the relative mapping path object is determined by its starting point and its
path. -/
lemma ext {a b : T ⟶ obj q f} (hx : a ≫ source q f = b ≫ source q f)
    (hh : a ▷ Δ[1] ≫ trace q f = b ▷ Δ[1] ≫ trace q f) : a = b := by
  rw [trace, ← run_pre, ← run_pre] at hh
  exact pullback.hom_ext hx (run_inj hh)

end Paths

section Lifting

variable (q : Y ⟶ B) (f : X ⟶ Y)

/-- The starting projection is a trivial fibration, even for arbitrary `f`: if `q` is a Kan
fibration, it has the right lifting property against all monomorphisms. -/
theorem source_rlp [Fibration q] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (source q f) := by
  intro T U i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let H := a ▷ Δ[1] ≫ trace q f
  have h₀ : ι₀ ≫ H = i ≫ b ≫ f := by
    rw [show H = _ from rfl, ι₀_comp_assoc, trace_zero, ← Category.assoc, sq.w, Category.assoc]
  have ho : H ≫ q = fst _ _ ≫ i ≫ (b ≫ f) ≫ q := by
    dsimp [H]
    rw [Category.assoc, trace_over, whiskerRight_fst_assoc, ← Category.assoc a,
      sq.w, Category.assoc, Category.assoc b]
  obtain ⟨K, k₀, ko, kh⟩ := fillStart i q (b ≫ f) H h₀ ho
  rw [Category.assoc b] at ko
  refine ⟨⟨⟨mk b K k₀ ko, ?_, mk_source⟩⟩⟩
  apply RelativePath.ext
  · rw [Category.assoc, mk_source, sq.w]
  · rw [comp_whiskerRight_assoc, mk_trace, kh]

/-- If `q` and `f ≫ q` are Kan fibrations, the ending projection has the right lifting property
against every anodyne extension, so it is a Kan fibration (`target_fibration`). -/
theorem target_lifts [Fibration q] [Fibration (f ≫ q)] {i : T ⟶ U}
    (hi : anodyneExtensions i) : HasLiftingProperty i (target q f) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have : HasLiftingProperty i (f ≫ q) := hi _ (mem_fibrations _)
  have sqX : CommSq (a ≫ source q f) i (f ≫ q) (b ≫ q) :=
    ⟨by rw [Category.assoc, ← target_over, ← Category.assoc, sq.w, Category.assoc]⟩
  let H := a ▷ Δ[1] ≫ trace q f
  have h₀ : ι₀ ≫ H = i ≫ sqX.lift ≫ f := by
    dsimp [H]
    rw [ι₀_comp_assoc, trace_zero, ← Category.assoc i, sqX.fac_left, Category.assoc]
  have h₁ : ι₁ ≫ H = i ≫ b := by
    dsimp [H]
    rw [ι₁_comp_assoc]
    exact sq.w
  have ho : H ≫ q = fst _ _ ≫ i ≫ b ≫ q := by
    dsimp [H]
    rw [Category.assoc, trace_over, whiskerRight_fst_assoc, ← target_over,
      ← Category.assoc a, sq.w, Category.assoc i]
  obtain ⟨K, k₀, k₁, ko, kh⟩ := fillCylinder hi q (sqX.lift ≫ f) b
    (by rw [Category.assoc, sqX.fac_right]) H h₀ h₁ ho
  rw [← sqX.fac_right] at ko
  refine ⟨⟨⟨mk sqX.lift K k₀ ko, ?_, mk_target.trans k₁⟩⟩⟩
  apply RelativePath.ext
  · rw [Category.assoc, mk_source, sqX.fac_left]
  · rw [comp_whiskerRight_assoc, mk_trace, kh]

/-- If `q` and `f ≫ q` are Kan fibrations, the ending projection is a Kan fibration. -/
theorem target_fibration [Fibration q] [Fibration (f ≫ q)] : Fibration (target q f) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  exact target_lifts q f (fun _ _ p hp ↦ (modelCategoryQuillen.fibration_iff p).mp
    ((HomotopicalAlgebra.fibration_iff p).mpr hp) _ hi)

/-- If `q` and `f ≫ q` are Kan fibrations and `f` is a weak equivalence, the ending projection has
the right lifting property against all monomorphisms, so it is a trivial fibration. The
constant-path section exhibits `f` as the composite of a weak equivalence with the ending
projection. -/
theorem target_rlp [Fibration q] [Fibration (f ≫ q)] [WeakEquivalence f] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (target q f) := by
  let c := mk (𝟙 X) (fst X Δ[1] ≫ f) (by rw [ι₀_fst_assoc, Category.id_comp])
    (show (fst X Δ[1] ≫ f) ≫ q = fst _ _ ≫ 𝟙 X ≫ f ≫ q by
      rw [Category.assoc, Category.id_comp])
  have cs : c ≫ source q f = 𝟙 X := mk_source
  have ct : c ≫ target q f = f := mk_target.trans (ι₁_fst_assoc _ _)
  have hs := source_rlp q f
  rw [← modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms,
    mem_trivialFibrations_iff] at hs ⊢
  have : WeakEquivalence (source q f) := hs.2
  have : WeakEquivalence c := weakEquivalence_of_postcomp_of_fac cs
  exact ⟨target_fibration q f, weakEquivalence_of_precomp_of_fac ct⟩

end Lifting

end
end RelativePath

open RelativePath in
/-- Extend the right inverse and the specific homotopy prescribed on a subobject, with both
restrictions holding as equalities of maps. Let `f` be a weak equivalence over the base between
Kan fibrations and `y : Y' ⟶ Y` a monomorphism. A map `g : Y' ⟶ X` over the base with a homotopy
over the base from `g ≫ f` to `y` extends to a map `G : Y ⟶ X` over the base with a homotopy over
the base from `G ≫ f` to the identity: `y ≫ G = g`, and the homotopy restricts to the given
one. -/
theorem extend_right {B X Y Y' : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) (f : X ⟶ Y)
    (over : f ≫ q = p) [Fibration p] [Fibration q] [WeakEquivalence f]
    (y : Y' ⟶ Y) [Mono y] (g : Y' ⟶ X) (hg : g ≫ p = y ≫ q)
    (H : SliceHomotopy (y ≫ q) q (g ≫ f) y) :
    ∃ (G : Y ⟶ X) (_ : G ≫ p = q) (K : SliceHomotopy q q (G ≫ f) (𝟙 Y)),
      y ≫ G = g ∧ (y ▷ Δ[1]) ≫ K.homotopy.h = H.homotopy.h := by
  have : Fibration (f ≫ q) := by rw [over]; infer_instance
  have : HasLiftingProperty y (target q f) := target_rlp q f y
      (MorphismProperty.monomorphisms.infer_property _)
  let a := mk g H.homotopy.h H.homotopy.h₀
    (show H.homotopy.h ≫ q = fst _ _ ≫ g ≫ f ≫ q by rw [over, hg, H.over])
  have sq : CommSq a y (target q f) (𝟙 Y) :=
    ⟨by rw [Category.comp_id]; exact mk_target.trans H.homotopy.h₁⟩
  have hG : (sq.lift ≫ source q f) ≫ p = q := by
    rw [← over, Category.assoc, ← target_over, ← Category.assoc, sq.fac_right, Category.id_comp]
  let L := sq.lift ▷ Δ[1] ≫ RelativePath.trace q f
  have h₀ : ι₀ ≫ L = (sq.lift ≫ source q f) ≫ f := by
    dsimp [L]
    rw [ι₀_comp_assoc, trace_zero, Category.assoc]
  have h₁ : ι₁ ≫ L = 𝟙 Y := by
    dsimp [L]
    rw [ι₁_comp_assoc]
    exact sq.fac_right
  have ho : L ≫ q = fst _ _ ≫ q := by
    dsimp [L]
    rw [Category.assoc, trace_over, whiskerRight_fst_assoc, over, ← Category.assoc sq.lift, hG]
  refine ⟨_, hG, ⟨.mk' L h₀ h₁, ho⟩, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left]
    exact mk_source
  · change y ▷ Δ[1] ≫ sq.lift ▷ Δ[1] ≫ RelativePath.trace q f = H.homotopy.h
    rw [← comp_whiskerRight_assoc, sq.fac_left]
    exact mk_trace

end SimplicialHoTT.Labelled
