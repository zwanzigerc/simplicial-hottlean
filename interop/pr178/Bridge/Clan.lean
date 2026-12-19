/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Clan.Kan
import HoTTLean.ForMathlib.CategoryTheory.Clan

/-!
# The native HoTTLean Π-clan of Kan complexes

From a Π-clan presented in an ambient category with pullbacks (`ClanPresentation.PiClan R O`),
this module builds the pull request's `CategoryTheory.Clan` and `CategoryTheory.PiClan` on the
full subcategory of contexts, with the displays as fibrations. Transport the ambient presentation
to the ordinary slices of the full subcategory of contexts: for displays `p : X ⟶ Y` and `Q` over
`X`, `nativeHomEquiv` gives `(T ⟶ Πₚ Q) ≃ (p* T ⟶ Q)`, naturally in `T` and `Q`. The test arrow
`T` in the representing property is arbitrary. Only the input family and the map along which we
take the dependent product have to be displays. The instance `kanPiClan` is the case of Kan
complexes with all Kan fibrations between them as displays.

## Main definitions

* `PR178.sliceEquivalence`: the slice of contexts over `Y` is equivalent to its ambient
  presentation.
* `PR178.nativeProduct`, `PR178.nativeHomEquiv`, `PR178.nativeIsPushforward`: the dependent
  product along a display, as a pushforward in the sense of the pull request.
* `PR178.kanPiClan`: the `CategoryTheory.PiClan` instance on Kan complexes.
* `PR178.kanBeckChevalley`: the pull request's Beck–Chevalley isomorphism for Kan displays.

## Main results

* `PR178.nativeHomEquiv_comp`, `PR178.nativeHomEquiv_right`: naturality of `nativeHomEquiv` in
  the test object and in the family.
* `PR178.nativeClan`, `PR178.nativePiClan`: a Π-clan presentation induces the pull request's clan
  and Π-clan on its contexts.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178
open ClanPresentation (displays Kan KanDisplay kan)
open ClanPresentation.PiClan (arrows contextsOver)

universe u v
variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasTerminal C]
  {R : MorphismProperty C} {O : ObjectProperty C}
  (M : ClanPresentation.PiClan R O) {X Y : O.FullSubcategory}
  (p : X ⟶ Y) (hp : arrows R O p)

-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary slice of contexts is equivalent to its ambient presentation.
The forward functor simply forgets the context restriction on arrows. -/
def sliceEquivalence (Y : O.FullSubcategory) :
    Over Y ≌ (contextsOver O Y.obj).FullSubcategory := by
  let F := (contextsOver O (O.ι.obj Y)).lift (Over.post (X := Y) O.ι) (fun T => T.left.property)
  have : F.EssSurj := by
    constructor
    intro T
    let p : (⟨T.obj.left, T.property⟩ : O.FullSubcategory) ⟶ Y :=
      ObjectProperty.homMk T.obj.hom
    exact ⟨Over.mk p, ⟨ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (Category.id_comp _))⟩⟩
  have : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

/-- The ambient pullback has a context as domain and is a pullback in contexts. -/
private def testContext (T : Over Y) : O.FullSubcategory :=
  ⟨pullback T.hom.hom p.hom,
    M.domain T.left.property (M.baseChange (IsPullback.of_hasPullback _ _).flip hp)⟩

private theorem testSquare (T : Over Y) :
    IsPullback (ObjectProperty.homMk (X := testContext M p hp T)
        (pullback.fst T.hom.hom p.hom) : testContext M p hp T ⟶ T.left)
      (ObjectProperty.homMk (pullback.snd T.hom.hom p.hom)) T.hom p :=
  IsPullback.of_map_of_faithful O.ι (IsPullback.of_hasPullback _ _)

section
variable [HasPullbacksAlong p]

/-- Forgetting the context condition commutes with pullback along a display. -/
def comparePullback (T : Over Y) :
    (Over.post O.ι).obj ((Over.pullback p).obj T) ≅
      (Over.pullback p.hom).obj ((Over.post O.ι).obj T) :=
  Over.isoMk (O.ι.mapIso (testSquare M p hp T).isoPullback.symm)
    (congrArg (fun a => a.hom) (testSquare M p hp T).isoPullback_inv_snd)

private theorem comparePullback_fst (T : Over Y) :
    (comparePullback M p hp T).hom.left ≫ pullback.fst T.hom.hom p.hom =
      (pullback.fst T.hom p).hom :=
  congrArg (fun a => a.hom) (testSquare M p hp T).isoPullback_inv_fst

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `comparePullback` is natural in the test object. -/
theorem comparePullback_natural {T T' : Over Y} (f : T ⟶ T') :
    (Over.post O.ι).map ((Over.pullback p).map f) ≫ (comparePullback M p hp T').hom =
      (comparePullback M p hp T).hom ≫ (Over.pullback p.hom).map ((Over.post O.ι).map f) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (((Over.pullback p).map f).left.hom ≫
        (comparePullback M p hp T').hom.left) ≫ pullback.fst T'.hom.hom p.hom =
      ((comparePullback M p hp T).hom.left ≫
        ((Over.pullback p.hom).map ((Over.post O.ι).map f)).left) ≫
          pullback.fst T'.hom.hom p.hom
    have h : ((Over.pullback p.hom).map ((Over.post O.ι).map f)).left ≫
        pullback.fst T'.hom.hom p.hom = pullback.fst T.hom.hom p.hom ≫ f.left.hom :=
      pullback.lift_fst _ _ _
    have h' : ((Over.pullback p).map f).left ≫ pullback.fst T'.hom p =
        pullback.fst T.hom p ≫ f.left := pullback.lift_fst _ _ _
    rw [Category.assoc, comparePullback_fst, Category.assoc, h, ← Category.assoc,
      comparePullback_fst]
    exact congrArg (fun a => a.hom) h'
  · exact (Over.w _).trans (Over.w _).symm

/-- The product in the presented clan, viewed over its base in the native slice. -/
def nativeProduct (Q : Over X) (hQ : arrows R O Q.hom) : Over Y :=
  let A : (displays R X.obj).FullSubcategory := ⟨(Over.post O.ι).obj Q, hQ⟩
  let S := (M.products p.hom hp).push.obj A
  Over.mk (ObjectProperty.homMk S.obj.hom :
    (⟨S.obj.left, M.context_product Y.property p.hom hp A⟩ : O.FullSubcategory) ⟶ Y)

omit [HasPullbacksAlong p] in
/-- The product of a display family along a display is a display. -/
theorem nativeProduct_mem (Q : Over X) (hQ : arrows R O Q.hom) :
    arrows R O (nativeProduct M p hp Q hQ).hom :=
  ((M.products p.hom hp).push.obj ⟨(Over.post O.ι).obj Q, hQ⟩).property

/-- The adjunction bijection `(T ⟶ Πₚ Q) ≃ (p* T ⟶ Q)` for the product `nativeProduct` of a
display family `Q` along a display `p`. The test object `T` is any object of the slice of
contexts over `Y`. -/
def nativeHomEquiv (Q : Over X) (hQ : arrows R O Q.hom) (T : Over Y) :
    (T ⟶ nativeProduct M p hp Q hQ) ≃ ((Over.pullback p).obj T ⟶ Q) :=
  let A : (displays R X.obj).FullSubcategory := ⟨(Over.post O.ι).obj Q, hQ⟩
  let trans := (M.products p.hom hp).transpose ((Over.post O.ι).obj T) A
  (Functor.FullyFaithful.ofFullyFaithful (Over.post O.ι)).homEquiv.trans <|
    trans.symm.trans <|
      (comparePullback M p hp T).homFromEquiv.symm.trans <|
        (Functor.FullyFaithful.ofFullyFaithful (Over.post O.ι)).homEquiv.symm

private theorem nativeHomEquiv_map (Q : Over X) (hQ : arrows R O Q.hom) (T : Over Y)
    (g : T ⟶ nativeProduct M p hp Q hQ) :
    (Over.post O.ι).map (nativeHomEquiv M p hp Q hQ T g) =
      (comparePullback M p hp T).hom ≫
        ((M.products p.hom hp).transpose ((Over.post O.ι).obj T)
          ⟨(Over.post O.ι).obj Q, hQ⟩).symm ((Over.post O.ι).map g) := by
  exact (Functor.FullyFaithful.ofFullyFaithful (Over.post O.ι)).homEquiv.apply_symm_apply _

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `nativeHomEquiv` in the test object. -/
theorem nativeHomEquiv_comp (Q : Over X) (hQ : arrows R O Q.hom) {T T' : Over Y}
    (f : T ⟶ T') (g : T' ⟶ nativeProduct M p hp Q hQ) :
    nativeHomEquiv M p hp Q hQ T (f ≫ g) =
      (Over.pullback p).map f ≫ nativeHomEquiv M p hp Q hQ T' g := by
  apply (Over.post O.ι).map_injective
  rw [nativeHomEquiv_map, Functor.map_comp, Functor.map_comp, nativeHomEquiv_map,
    ← Category.assoc, comparePullback_natural, Category.assoc]
  congr 1
  apply ((M.products p.hom hp).transpose ((Over.post O.ι).obj T)
    ⟨(Over.post O.ι).obj Q, hQ⟩).injective
  rw [Equiv.apply_symm_apply, ClanPresentation.Products.left, Equiv.apply_symm_apply]

/-- The map of products induced by a map of display families, using the
action on arrows of the given ambient product functor. -/
def nativeProductMap {Q Q' : Over X} (hQ : arrows R O Q.hom) (hQ' : arrows R O Q'.hom)
    (g : Q ⟶ Q') : nativeProduct M p hp Q hQ ⟶ nativeProduct M p hp Q' hQ' :=
  let f : (⟨(Over.post O.ι).obj Q, hQ⟩ : (displays R X.obj).FullSubcategory) ⟶
      ⟨(Over.post O.ι).obj Q', hQ'⟩ := ObjectProperty.homMk ((Over.post O.ι).map g)
  (Functor.FullyFaithful.ofFullyFaithful (Over.post O.ι)).preimage
    ((M.products p.hom hp).push.map f).hom

/-- Naturality in the display family. Maps of families need not be displays. -/
theorem nativeHomEquiv_right {Q Q' : Over X} (hQ : arrows R O Q.hom)
    (hQ' : arrows R O Q'.hom) (T : Over Y)
    (f : T ⟶ nativeProduct M p hp Q hQ) (g : Q ⟶ Q') :
    nativeHomEquiv M p hp Q' hQ' T (f ≫ nativeProductMap M p hp hQ hQ' g) =
      nativeHomEquiv M p hp Q hQ T f ≫ g := by
  apply (Over.post O.ι).map_injective
  rw [nativeHomEquiv_map, Functor.map_comp, Functor.map_comp, nativeHomEquiv_map,
    Category.assoc]
  congr 1
  let h : (⟨(Over.post O.ι).obj Q, hQ⟩ : (displays R X.obj).FullSubcategory) ⟶
      ⟨(Over.post O.ι).obj Q', hQ'⟩ := ObjectProperty.homMk ((Over.post O.ι).map g)
  apply ((M.products p.hom hp).transpose ((Over.post O.ι).obj T)
    ⟨(Over.post O.ι).obj Q', hQ'⟩).injective
  erw [Equiv.apply_symm_apply, (M.products p.hom hp).right _ _ h, Equiv.apply_symm_apply]
  exact congrArg ((Over.post O.ι).map f ≫ ·)
    ((Functor.FullyFaithful.ofFullyFaithful (Over.post O.ι)).map_preimage _)

/-- The partial right adjoint in the exact form used by HoTTLean. -/
def nativeIsPushforward (Q : Over X) (hQ : arrows R O Q.hom) :
    IsPushforward p Q (nativeProduct M p hp Q hQ) where
  homEquiv := nativeHomEquiv M p hp Q hQ _
  homEquiv_comp := nativeHomEquiv_comp M p hp Q hQ

end

include M in
/-- An ambient Π-clan presentation induces the intrinsic clan on contexts. -/
theorem nativeClan : Clan (arrows R O) := by
  have mult : (arrows R O).IsMultiplicative :=
    { id_mem := fun X => M.iso_mem (𝟙 X)
      comp_mem := fun f g => M.comp_mem f g }
  exact {
    toIsMultiplicative := mult
    toIsStableUnderBaseChange := M.stable
    toRespects := MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ f hf => by have : IsIso f := hf; exact M.iso_mem f)
    obj_mem := fun {A B} f hB => by
      let e := M.isTerminal.uniqueUpToIso hB
      rw [hB.hom_ext f (M.isTerminal.from A ≫ e.hom)]
      exact M.comp_mem _ _ (M.from_terminal A) (M.iso_mem e.hom)
    hasPullback := fun {A B S f} g hf => by
      obtain ⟨_, _, _, h, _⟩ := M.exists_pullback f g hf
      exact h.hasPullback }

include M in
/-- Representability gives existence, and uniqueness up to isomorphism
transports the display condition to every representative. -/
theorem nativePiClan : CategoryTheory.PiClan (arrows R O) := by
  have c := nativeClan M
  exact {
    toClan := c
    hasPushforwardsAlong := fun p hp =>
      have : HasPullbacksAlong p := MorphismProperty.hasPullbacksAlong_of_hasPullbacks
        (Q := arrows R O) (q := p) hp
      {
        hasPushforward := fun q hq =>
          (nativeIsPushforward M p hp (Over.mk q) hq).isRepresentable }
    of_isPushforward := fun p hp =>
      have : HasPullbacksAlong p := MorphismProperty.hasPullbacksAlong_of_hasPullbacks
        (Q := arrows R O) (q := p) hp
      MorphismProperty.IsStableUnderPushforwardsAlong.of_respectsIso (arrows R O) p
        (fun q hq => nativeProduct M p hp (Over.mk q) hq)
        (fun q hq => nativeProduct_mem M p hp (Over.mk q) hq)
        (fun q hq => nativeIsPushforward M p hp (Over.mk q) hq) }

/-- The ordinary category of Kan complexes, with all Kan fibrations as displays. -/
instance kanPiClan : CategoryTheory.PiClan KanDisplay.{v} := nativePiClan kan

/-- Specialize HoTTLean's Beck–Chevalley isomorphism to Kan displays.
No fibration hypothesis is imposed on the substitution k. -/
def kanBeckChevalley {X' Y' X Y : Kan.{v}} {h : X' ⟶ X} {k : Y' ⟶ Y}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} (hp : KanDisplay p) (sq : IsPullback h p' p k) :=
  let hp' : KanDisplay p' := KanDisplay.of_isPullback sq hp
  letI : HasPullbacksAlong p := MorphismProperty.hasPullbacksAlong_of_hasPullbacks hp
  letI : HasPullbacksAlong p' := MorphismProperty.hasPullbacksAlong_of_hasPullbacks hp'
  letI : KanDisplay.HasPushforwardsAlong p :=
    MorphismProperty.HasPushforwards.hasPushforwardsAlong p hp
  letI : KanDisplay.HasPushforwardsAlong p' :=
    MorphismProperty.HasPushforwards.hasPushforwardsAlong p' hp'
  letI : KanDisplay.IsStableUnderPushforwardsAlong p :=
    MorphismProperty.IsStableUnderPushforwards.of_isPushforward p hp
  letI : KanDisplay.IsStableUnderPushforwardsAlong p' :=
    MorphismProperty.IsStableUnderPushforwards.of_isPushforward p' hp'
  MorphismProperty.pushforwardPullbackIso (R := KanDisplay) h p' p k sq

end SimplicialHoTT.PR178
