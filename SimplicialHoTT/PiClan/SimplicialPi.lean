import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Dependent products of simplicial sets

Construct the slice adjunction by taking compatible sections over simplices.
Pullback along a Kan fibration takes a horn to an anodyne extension, hence
the right adjoint preserves fibrations of objects and maps in the slice.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen Simplicial
namespace ClanPresentation
universe v
variable {X Y : SSet.{v}} (p : X ⟶ Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SimplicialPi
variable (A : Over Y) (U : Over X) {n m k : SimplexCategoryᵒᵖ}

/-- A simplex of the dependent product is a section over the pullback of a
simplex of the base. Writing out a section keeps it in the ambient universe. -/
structure Section (n : SimplexCategoryᵒᵖ) where
  base : Y.obj n
  val : ∀ {m} (i : n ⟶ m) (x : X.obj m), Y.map i base = p.app m x → U.left.obj m
  over : ∀ {m} (i : n ⟶ m) (x : X.obj m) h, U.hom.app m (val i x h) = x
  naturality : ∀ {m k} (i : n ⟶ m) (j : m ⟶ k) (x : X.obj m) h h',
    U.left.map j (val i x h) = val (i ≫ j) (X.map j x) h'

variable {p U A}

theorem Section.ext {s t : Section p U n} (e : s.base = t.base)
    (w : ∀ {m} (i : n ⟶ m) (x : X.obj m) h h', s.val i x h = t.val i x h') : s = t := by
  cases s
  cases t
  cases e
  congr 1
  funext m i x h
  exact w i x h h

def Section.restrict (s : Section p U n) (i : n ⟶ m) : Section p U m where
  base := Y.map i s.base
  val j x h := s.val (i ≫ j) x (by rw [Functor.map_comp_apply]; exact h)
  over j x h := s.over _ _ _
  naturality j l x h h' := by
    dsimp
    apply s.naturality (i ≫ j) l x _ (by rw [Category.assoc, Functor.map_comp_apply]; exact h')

variable (p U A)

def total : SSet.{v} where
  obj n := Section p U n
  map i := ↾fun s => s.restrict i
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Section.ext (by change Y.map (𝟙 n) _ = _; simp)
    intro m i x h h'
    dsimp [Section.restrict]
    congr 1
    exact Category.id_comp _
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Section.ext (Y.map_comp_apply i j _)
    intro m l x h h'
    dsimp [Section.restrict]
    congr 1

def obj : Over Y := Over.mk (Y := total p U) (X := Y)
  { app := fun _ => ↾fun s => s.base
    naturality := fun _ _ _ => rfl }

def pair {n : SimplexCategoryᵒᵖ} (a : A.left.obj n) (x : X.obj n)
    (h : A.hom.app n a = p.app n x) : (pullback A.hom p).obj n :=
  (Types.exists_of_isPullback ((IsPullback.of_hasPullback A.hom p).app n) a x h).choose

@[simp] theorem pair_fst {n : SimplexCategoryᵒᵖ} (a : A.left.obj n) (x : X.obj n)
    (h : A.hom.app n a = p.app n x) : (pullback.fst A.hom p).app n (pair p A a x h) = a :=
  (Types.exists_of_isPullback ((IsPullback.of_hasPullback A.hom p).app n) a x h).choose_spec.1

@[simp] theorem pair_snd {n : SimplexCategoryᵒᵖ} (a : A.left.obj n) (x : X.obj n)
    (h : A.hom.app n a = p.app n x) : (pullback.snd A.hom p).app n (pair p A a x h) = x :=
  (Types.exists_of_isPullback ((IsPullback.of_hasPullback A.hom p).app n) a x h).choose_spec.2

variable {p U A}

def transpose (g : (Over.pullback p).obj A ⟶ U) : A ⟶ obj p U :=
  Over.homMk (show A.left ⟶ total p U from
    { app := fun n => ↾fun a =>
        { base := A.hom.app n a
          val := fun i x h => g.left.app _ (pair p A (A.left.map i a) x
            (by rw [NatTrans.naturality_apply]; exact h))
          over := fun i x h => by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Over.w]
            exact pair_snd _ _ _ _ _
          naturality := fun {m k} i j x h h' => by
            rw [← NatTrans.naturality_apply]
            congr 1
            dsimp only [Over.pullback_obj_left]
            apply Types.ext_of_isPullback ((IsPullback.of_hasPullback A.hom p).app k)
            · rw [(pullback.fst A.hom p).naturality_apply j, pair_fst, pair_fst, Functor.map_comp_apply]
            · rw [(pullback.snd A.hom p).naturality_apply j, pair_snd, pair_snd] }
      naturality := by
        intro n m i
        apply ConcreteCategory.hom_ext
        intro a
        apply Section.ext (A.hom.naturality_apply i a)
        intro k j x h h'
        dsimp [Section.restrict]
        congr 1
        apply Types.ext_of_isPullback ((IsPullback.of_hasPullback A.hom p).app k)
        · rw [pair_fst, pair_fst, Functor.map_comp_apply]
        · rw [pair_snd, pair_snd] }) rfl

theorem val_eq {s t : Section p U n} {i j : n ⟶ m} {x y : X.obj m}
    {h h'} (e : s = t) (f : i = j) (g : x = y) : s.val i x h = t.val j y h' := by
  subst s i x
  rfl

theorem val_of_restrict {s : Section p U n} {t : Section p U m} {i j : n ⟶ m}
    {x y : X.obj m} {h h'} (e : t = s.restrict i) (f : i = j) (g : x = y) :
    t.val (𝟙 m) x h = s.val j y h' := by
  subst t
  exact val_eq (s := s) rfl ((Category.comp_id i).trans f) g

theorem pair_condition (p : X ⟶ Y) (A : Over Y) (z : (pullback A.hom p).obj n) :
    A.hom.app n ((pullback.fst A.hom p).app n z) =
      p.app n ((pullback.snd A.hom p).app n z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsPullback.of_hasPullback A.hom p).w n) z

def untranspose (g : A ⟶ obj p U) : (Over.pullback p).obj A ⟶ U :=
  Over.homMk (show pullback A.hom p ⟶ U.left from
    { app := fun n => ↾fun z => Section.val
        (g.left.app n ((pullback.fst A.hom p).app n z)) (𝟙 n)
        ((pullback.snd A.hom p).app n z) (by
          rw [Y.map_id]
          change (obj p U).hom.app n (g.left.app n _) = _
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Over.w]
          exact pair_condition p A z)
      naturality := by
        intro n m i
        apply ConcreteCategory.hom_ext
        intro z
        dsimp
        symm
        let s : Section p U n := g.left.app n ((pullback.fst A.hom p).app n z)
        refine (s.naturality (𝟙 n) i _ _ (by
          rw [Category.id_comp]
          change Y.map i ((obj p U).hom.app n (g.left.app n _)) = _
          rw [← ConcreteCategory.comp_apply (g.left.app n), ← NatTrans.comp_app, Over.w,
            p.naturality_apply, pair_condition p A])).trans ?_
        suffices e : (g.left.app m ((pullback.fst A.hom p).app m
            ((pullback A.hom p).map i z)) : Section p U m) = s.restrict i by
          symm
          exact val_of_restrict e (Category.id_comp i).symm ((pullback.snd A.hom p).naturality_apply i z)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        rfl }) (by
          apply SSet.hom_ext
          intro n
          apply ConcreteCategory.hom_ext
          intro z
          exact Section.over _ _ _ _)

variable (p A U)

def equiv : ((Over.pullback p).obj A ⟶ U) ≃ (A ⟶ obj p U) where
  toFun := transpose
  invFun := untranspose
  left_inv g := by
    apply Over.OverMorphism.ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    dsimp [transpose, untranspose, Over.homMk_left]
    apply congrArg (g.left.app n)
    apply Types.ext_of_isPullback ((IsPullback.of_hasPullback A.hom p).app n)
    · rw [pair_fst]; simp
    · rw [pair_snd]
  right_inv g := by
    apply Over.OverMorphism.ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    apply Section.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g).symm n) a)
    intro m i x h h'
    dsimp [transpose, untranspose, Over.homMk_left]
    apply val_of_restrict (i := i) _ rfl (pair_snd _ _ _ _ _)
    rw [pair_fst, g.left.naturality_apply]
    rfl

theorem equiv_naturality (A' A : Over Y) (U : Over X) (f : A' ⟶ A)
    (g : (Over.pullback p).obj A ⟶ U) :
    equiv p A' U ((Over.pullback p).map f ≫ g) = f ≫ equiv p A U g := by
  apply Over.OverMorphism.ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply Section.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f).symm n) a)
  intro m i x h h'
  dsimp [equiv, transpose, Over.homMk_left, Over.pullback_map_left]
  apply congrArg (g.left.app m)
  have hf : ((Over.pullback p).map f).left ≫ pullback.fst A.hom p = pullback.fst A'.hom p ≫ f.left :=
    pullback.lift_fst _ _ _
  have hs : ((Over.pullback p).map f).left ≫ pullback.snd A.hom p = pullback.snd A'.hom p :=
    pullback.lift_snd _ _ _
  apply Types.ext_of_isPullback ((IsPullback.of_hasPullback A.hom p).app m)
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf,
      NatTrans.comp_app, ConcreteCategory.comp_apply, pair_fst, pair_fst,
      NatTrans.naturality_apply]
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hs,
      pair_snd, pair_snd]
end SimplicialPi

/-- Dependent product of simplicial sets, computed using compatible sections. -/
def ssetPi : Over X ⥤ Over Y :=
  Adjunction.rightAdjointOfEquiv (SimplicialPi.equiv p) (SimplicialPi.equiv_naturality p)

/-- The dependent product is right adjoint to ordinary pullback. -/
def ssetPiAdjunction : Over.pullback p ⊣ ssetPi p :=
  Adjunction.adjunctionOfEquivRight (SimplicialPi.equiv p) (SimplicialPi.equiv_naturality p)

/-! ## Pulling back horns along Kan fibrations

A minimal fibration over a simplex is a product. For a general fibration,
use the fibrewise deformation retract onto a minimal subfibration before
and after restriction to the horn.
-/

open MonoidalCategory CartesianMonoidalCategory SSet

private theorem weakEquivalence_of_deformation {M E : SSet.{v}} (j : M ⟶ E)
    (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E) (hjr : j ≫ r = 𝟙 M)
    (h₀ : ι₀ ≫ H = 𝟙 E) (h₁ : ι₁ ≫ H = r ≫ j) :
    weakEquivalences SSet.{v} j := by
  have hw : weakEquivalences SSet.{v} H :=
    (weakEquivalences _).of_precomp ι₀ H
      (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₀ E))
      (by rw [h₀]; exact (weakEquivalences _).id_mem _)
  have he : weakEquivalences SSet.{v} (r ≫ j) := by
    rw [← h₁]
    exact (weakEquivalences _).comp_mem _ _
      (weakEquivalence_of_anodyneExtensions _ (anodyneExtensions_ι₁ E)) hw
  have hr : RetractArrow j (r ≫ j) :=
    { i := Arrow.homMk j (𝟙 E) (by simp [← Category.assoc, hjr])
      r := Arrow.homMk r (𝟙 E) (by simp)
      retract := by ext <;> simp [hjr] }
  exact (weakEquivalences _).of_retract hr he

/-- A fibrewise deformation retraction restricts along every base map. -/
private theorem weakEquivalence_pullback_deformation {A B M E : SSet.{v}}
    (a : A ⟶ B) (p : E ⟶ B) (j : M ⟶ E) (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E)
    (hjr : j ≫ r = 𝟙 M) (hrp : r ≫ j ≫ p = p)
    (h₀ : ι₀ ≫ H = 𝟙 E) (h₁ : ι₁ ≫ H = r ≫ j) (hHp : H ≫ p = fst _ _ ≫ p) :
    ∃ k : pullback a (j ≫ p) ⟶ pullback a p, weakEquivalences SSet.{v} k ∧
      k ≫ pullback.snd a p = pullback.snd a (j ≫ p) ≫ j := by
  let k := pullback.lift (pullback.fst a (j ≫ p)) (pullback.snd a (j ≫ p) ≫ j)
    (by rw [Category.assoc, pullback.condition])
  let s := pullback.lift (pullback.fst a p) (pullback.snd a p ≫ r)
    (by rw [Category.assoc, hrp, pullback.condition])
  let K := pullback.lift (fst _ Δ[1] ≫ pullback.fst a p) (pullback.snd a p ▷ Δ[1] ≫ H)
    (by rw [Category.assoc, Category.assoc, hHp, whiskerRight_fst_assoc, pullback.condition])
  refine ⟨k, weakEquivalence_of_deformation k s K ?_ ?_ ?_, pullback.lift_snd _ _ _⟩
  · apply pullback.hom_ext <;>
      simp [k, s, hjr]
  · apply pullback.hom_ext <;>
      simp [K, ι₀_comp_assoc, h₀]
  · apply pullback.hom_ext <;>
      simp [K, s, k,
        ι₁_comp_assoc, h₁]

private theorem anodyne_pullback_minimal {n : ℕ} {M A : SSet.{v}}
    (a : A ⟶ Δ[n]) (ha : anodyneExtensions a) (q : M ⟶ Δ[n]) (hq : IsMinimalFibration q) :
    anodyneExtensions (pullback.snd a q) := by
  obtain ⟨e, he⟩ := trivial_minimal_fibration_over_stdSimplex q hq
  let F : SSet.{v} := fiber q (stdSimplexVertexZero n)
  have sq : IsPullback (snd F A) (F ◁ a) a (snd F Δ[n]) := by
    refine IsPullback.mk' (by simp) ?_ ?_
    · intro T g g' h₁ h₂
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₁
      simpa using congrArg (fun f => f ≫ fst F Δ[n]) h₂
    · intro T g h w
      refine ⟨CartesianMonoidalCategory.lift (h ≫ fst _ _) g, by simp, ?_⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [w]
  have sq' : IsPullback (snd F A) (F ◁ a ≫ e.hom) a q :=
    sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp [he, F])
  have ei : Arrow.mk (F ◁ a) ≅ Arrow.mk (pullback.snd a q) :=
    Arrow.isoMk sq'.isoPullback e sq'.isoPullback_hom_snd
  exact (anodyneExtensions.arrow_mk_iso_iff ei).mp (ha.whiskerLeft F)

/-- Pulling a horn back along a Kan fibration gives an anodyne extension. -/
theorem ssetPi_horn_pullback {n : ℕ} (i : Fin (n + 2)) {E : SSet.{v}} (p : E ⟶ Δ[n + 1])
    [Fibration p] : SSet.anodyneExtensions (pullback.snd Λ[n + 1, i].ι p) := by
  obtain ⟨M, r, H, hm, hjr, hrp, h₀, h₁, _, hHp⟩ := exists_minimal_subcomplex_sdr p
  have hj := weakEquivalence_of_deformation M.ι r H hjr h₀ h₁
  obtain ⟨k, hk, w⟩ :=
    weakEquivalence_pullback_deformation Λ[n + 1, i].ι p M.ι r H hjr hrp h₀ h₁ hHp
  have hmin := anodyne_pullback_minimal Λ[n + 1, i].ι (.horn_ι i) (M.ι ≫ p) hm
  rw [← modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions, mem_trivialCofibrations_iff]
  refine ⟨modelCategoryQuillen.cofibration_of_mono _,
    (HomotopicalAlgebra.weakEquivalence_iff _).mpr ?_⟩
  apply (weakEquivalences _).of_precomp k _ hk
  rw [w]
  exact (weakEquivalences _).comp_mem _ _ (weakEquivalence_of_anodyneExtensions _ hmin) hj



/-- Reindexing a horn in the slice is pullback of that horn along the
projection from the corresponding simplex of the total space. -/
private theorem ssetPi_slice_horn (hp : Fibration p) {n : ℕ} (i : Fin (n + 2))
    (b : (Δ[n + 1] : SSet.{v}) ⟶ Y) :
    let j : Over.mk (Λ[n + 1, i].ι ≫ b) ⟶ Over.mk b := Over.homMk Λ[n + 1, i].ι rfl
    SSet.anodyneExtensions ((Over.pullback p).map j).left := by
  intro j
  let a := Λ[n + 1, i].ι ≫ b
  let f := ((Over.pullback p).map j).left
  have sq : IsPullback (pullback.fst a p) f Λ[n + 1, i].ι (pullback.fst b p) := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback b p).flip
    · have h : f ≫ pullback.snd b p = pullback.snd a p := pullback.lift_snd _ _ _
      rw [h]
      exact (IsPullback.of_hasPullback a p).flip
    · exact pullback.lift_fst _ _ _
  have : Fibration (pullback.fst b p) :=
    (fibration_iff _).mpr ((fibrations SSet).of_isPullback
      (IsPullback.of_hasPullback b p).flip (mem_fibrations p))
  have e : Arrow.mk f ≅ Arrow.mk (pullback.snd Λ[n + 1, i].ι (pullback.fst b p)) :=
    Arrow.isoMk sq.isoPullback (Iso.refl _) (by
      exact sq.isoPullback_hom_snd.trans (Category.comp_id f).symm)
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).mpr (ssetPi_horn_pullback i _)

/-- The dependent product along a Kan fibration preserves fibrations
between arbitrary objects of the slice. -/
theorem ssetPi_map_fibration {U V : Over X} (g : U ⟶ V)
    (hp : Fibration p) (hg : Fibration g.left) : Fibration ((ssetPi p).map g).left := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, k, hk⟩ := hi
  let l : Fin (n + 2) := ⟨k, hk⟩
  refine ⟨fun {a b} sq => ?_⟩
  let y := b ≫ ((ssetPi p).obj V).hom
  let j : Over.mk (Λ[n + 1, l].ι ≫ y) ⟶ Over.mk y := Over.homMk Λ[n + 1, l].ι rfl
  let t : Over.mk (Λ[n + 1, l].ι ≫ y) ⟶ (ssetPi p).obj U := Over.homMk a (by
    rw [← Over.w ((ssetPi p).map g)]
    exact sq.w_assoc _)
  let d : Over.mk y ⟶ (ssetPi p).obj V := Over.homMk b rfl
  have sq' : CommSq t j ((ssetPi p).map g) d :=
    ⟨Over.OverMorphism.ext sq.w⟩
  have : HasLiftingProperty ((Over.pullback p).map j).left g.left :=
    ssetPi_slice_horn p hp l y g.left (mem_fibrations g.left)
  have : HasLiftingProperty j ((ssetPi p).map g) :=
    ((ssetPiAdjunction p).hasLiftingProperty_iff j g).mp (HasLiftingProperty.over _ _)
  exact ⟨⟨{
    l := sq'.lift.left
    fac_left := congrArg (fun r => r.left) sq'.fac_left
    fac_right := congrArg (fun r => r.left) sq'.fac_right
  }⟩⟩

/-- In particular dependent products of Kan fibrations are Kan fibrations. -/
theorem ssetPi_fibration (T : Over X) (hp : Fibration p) (hT : Fibration T.hom) :
    Fibration ((ssetPi p).obj T).hom := by
  let g : T ⟶ Over.mk (𝟙 X) := Over.homMk T.hom (Category.comp_id _)
  have : (ssetPi p).IsRightAdjoint := ⟨_, ⟨ssetPiAdjunction p⟩⟩
  let h := IsTerminal.isTerminalObj (ssetPi p) _ (Over.mkIdTerminal (X := X))
  let e := h.uniqueUpToIso Over.mkIdTerminal
  have w : e.hom.left = ((ssetPi p).obj (Over.mk (𝟙 X))).hom := by
    exact (Category.comp_id e.hom.left).symm.trans (Over.w e.hom)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Fibration ((ssetPi p).map g).left := ssetPi_map_fibration p g hp hT
  rw [← Over.w ((ssetPi p).map g), ← w]
  infer_instance

#print axioms ssetPi_horn_pullback
#print axioms ssetPi
#print axioms ssetPiAdjunction
#print axioms ssetPi_map_fibration
#print axioms ssetPi_fibration
end ClanPresentation
