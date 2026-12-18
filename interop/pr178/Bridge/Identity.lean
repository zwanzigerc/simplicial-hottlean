import HoTTLean.Model.Structured.Interpretation

/-!
# Forgetting a structured identity operation

The pull request formulates identity elimination in the Garner–Awodey form, as a weak pullback of
a naturality square of polynomial functors; a structured universe sequence requires its chosen
lifts to commute with precomposition (`Id.IsCoherent`). The structured construction turns J into
a choice of coherent lifts for a weak pullback. We show that the original eliminator is
recovered, including its choice of fillers: the round trip from HoTTLean's unstructured identity
types (`PolymorphicIdIntro`, `PolymorphicIdElim`) through the structured ones gives back the
original introduction and elimination operations, for every pair of levels of a universe
sequence. This is needed to keep existing interpretations unchanged when passing through the
structured interpreter.

## Main results

* `PR178.idIntro_roundtrip`: the identity types and reflexivity are recovered.
* `PR178.idElim_roundtrip`: the eliminator J is recovered, as a heterogeneous equality over the
  equality of introduction records of `idIntro_roundtrip`.
* `PR178.idSeq_roundtrip`: the identity operations of a universe sequence are recovered.

## Implementation notes

The file sets `backward.isDefEq.respectTransparency` and
`backward.isDefEq.respectTransparency.types` to `false`: implicit arguments are unified, and the
types of assigned metavariables checked, at default transparency, as Lean did before these
options.
-/

noncomputable section

open CategoryTheory Limits Model Model.StructuredUniverse
open Model.UnstructuredUniverse (PolymorphicIdIntro PolymorphicIdElim)
namespace SimplicialHoTT.PR178

universe u v
variable {C : Type u} [Category.{v} C] {R : MorphismProperty C} [ChosenTerminal C]
  [PiClan R] {U V W : StructuredUniverse R}
-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false
-- Checks the types of assigned metavariables at default transparency, as Lean did before this
-- option.
set_option backward.isDefEq.respectTransparency.types false

section
variable (i : PolymorphicIdIntro U.toUnstructuredUniverse V.toUnstructuredUniverse)

omit [ChosenTerminal C] [PiClan R] in
private lemma id_congr {Γ : C} {a b a' b' : Γ ⟶ U.Tm} {A A' : Γ ⟶ U.Ty}
    (ha : a = a') (hb : b = b') (he : A = A')
    (qa : a ≫ U.tp = A) (qb : b ≫ U.tp = A)
    (qa' : a' ≫ U.tp = A') (qb' : b' ≫ U.tp = A') :
    i.Id a b qa qb = i.Id a' b' qa' qb' := by subst a' b' A'; rfl

omit [ChosenTerminal C] [PiClan R] in
/-- Recover the original family and reflexivity by Yoneda evaluation. -/
theorem idIntro_roundtrip :
    (IdIntro.ofUnstructured i).toUnstructured = i := by
  have ext (j k : PolymorphicIdIntro U.toUnstructuredUniverse V.toUnstructuredUniverse)
      (h : @j.Id = @k.Id) (e : @j.refl = @k.refl) : j = k := by
    cases j; cases k; exact PolymorphicIdIntro.mk.injEq .. |>.mpr ⟨h,e⟩
  apply ext
  · funext Γ A a b ha hb
    dsimp only [IdIntro.toUnstructured, IdIntro.ofUnstructured]
    rw [ofYoneda_comp_left]
    dsimp only [IdIntro.ofUnstructured.IdApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact id_congr i (by simp) (by simp) (by simp [ha]) _ _ _ _
  · funext Γ A a ha
    subst A
    dsimp only [IdIntro.toUnstructured, IdIntro.ofUnstructured]
    rw [ofYoneda_comp_left]
    rfl

end

section
variable {i : PolymorphicIdIntro U.toUnstructuredUniverse V.toUnstructuredUniverse}
  {d : IdIntro U V} (e : PolymorphicIdElim i W.toUnstructuredUniverse)
  {Γ : C} (a : Γ ⟶ U.Tm)
  {f : i.motiveCtx a rfl ⟶ V.ext d.Id}
  (s : IsPullback (V.disp (i.weakenId a rfl) ≫ U.disp _) f a d.iUvPoly.p)
  (B : i.motiveCtx a rfl ⟶ W.Ty) (c : Γ ⟶ W.Tm)
  (hc : c ≫ W.tp = i.reflInst a rfl ≫ B)

/-- The map out of a motive context is characterized by its three coordinates. -/
private def coordinates (i : PolymorphicIdIntro U.toUnstructuredUniverse V.toUnstructuredUniverse)
    (d : IdIntro U V) (a : Γ ⟶ U.Tm) (f : i.motiveCtx a rfl ⟶ V.ext d.Id) : Prop :=
  f ≫ V.var d.Id = V.var (i.weakenId a rfl) ∧
  f ≫ V.disp d.Id ≫ U.var U.tp = V.disp (i.weakenId a rfl) ≫ U.var _ ∧
  f ≫ V.disp d.Id ≫ U.disp U.tp = V.disp (i.weakenId a rfl) ≫ U.disp _ ≫ a

omit [ChosenTerminal C] [PiClan R] in
private lemma coords_unique {f' : i.motiveCtx a rfl ⟶ V.ext d.Id}
    (hf : coordinates i d a f) (hf' : coordinates i d a f') : f' = f := by
  apply (V.disp_pullback d.Id).hom_ext
  · exact hf'.1.trans hf.1.symm
  · apply (U.disp_pullback U.tp).hom_ext
    · simpa only [Category.assoc] using hf'.2.1.trans hf.2.1.symm
    · simpa only [Category.assoc] using hf'.2.2.trans hf.2.2.symm

include hc in
/-- Reading back an encoded motive and reflexivity case leaves the encoding
of the resulting eliminator unchanged. -/
private lemma encode_j_congr (hf : coordinates i d a f)
    (w : Γ ⟶ d.iUvPoly.functor.obj W.Ty)
    (hw : w = UvPoly.Equiv.mk' a s B)
    {a' : Γ ⟶ U.Tm} (ha : a' = a)
    {f' : i.motiveCtx a' rfl ⟶ V.ext d.Id}
    (hf' : coordinates i d a' f')
    (s' : IsPullback (V.disp (i.weakenId a' rfl) ≫ U.disp _) f' a' d.iUvPoly.p)
    (s'' : IsPullback (V.disp (i.weakenId a' rfl) ≫ U.disp _) f'
      (UvPoly.Equiv.fst w) d.iUvPoly.p)
    {c' : Γ ⟶ W.Tm} (hcc : c' = c)
    (hc' : c' ≫ W.tp = i.reflInst a' rfl ≫ UvPoly.Equiv.snd' w s'') :
    UvPoly.Equiv.mk' a' s' (e.jElim a' rfl (UvPoly.Equiv.snd' w s'') c' hc') =
      UvPoly.Equiv.mk' a s (e.jElim a rfl B c hc) := by
  subst a' c'
  have h := coords_unique a hf hf'
  subst f' w
  rw! [UvPoly.Equiv.snd'_mk']
  rfl

end

section
variable {i : PolymorphicIdIntro U.toUnstructuredUniverse V.toUnstructuredUniverse}
  (e : PolymorphicIdElim i W.toUnstructuredUniverse)

/-- A weak pullback encodes J if its chosen lift on each encoded motive
and reflexivity case is the encoding of the result of J. -/
private def encodes {d : IdIntro U V} (D : StructuredUniverse.Id d W) : Prop :=
  ∀ {Γ : C} (a : Γ ⟶ U.Tm) {f : i.motiveCtx a rfl ⟶ V.ext d.Id},
    coordinates i d a f →
    ∀ (s : IsPullback (V.disp (i.weakenId a rfl) ≫ U.disp _) f a d.iUvPoly.p)
      (B : i.motiveCtx a rfl ⟶ W.Ty) (c : Γ ⟶ W.Tm)
      (hc : c ≫ W.tp = i.reflInst a rfl ≫ B)
      (p : Id.toUnstructured.toUvPolyIdTm a c ≫ (UvPoly.id R U.Tm).functor.map W.tp =
        UvPoly.Equiv.mk' a s B ≫ d.verticalNatTrans.app W.Ty),
      D.weakPullback.lift (Id.toUnstructured.toUvPolyIdTm a c) (UvPoly.Equiv.mk' a s B) p =
        UvPoly.Equiv.mk' a s (e.jElim a rfl B c hc)

private lemma encodes_mk : encodes e (Id.ofUnstructured e) := by
  intro Γ a f hf s B c hc p
  let w := UvPoly.Equiv.mk' a s B
  let t := Id.toUnstructured.toUvPolyIdTm a c
  have ha : Id.ofUnstructured.endpoint w = a := UvPoly.Equiv.fst_mk' a s B
  have hcc : Id.ofUnstructured.reflCase t = c := by
    dsimp only [Id.ofUnstructured.reflCase, t, Id.toUnstructured.toUvPolyIdTm]
    rw! [UvPoly.Equiv.fst_mk']
    exact UvPoly.Equiv.snd'_mk' a (Id.toUnstructured.idPb U a) c
  have hf' : coordinates i (IdIntro.ofUnstructured i) (Id.ofUnstructured.endpoint w)
      (Id.ofUnstructured.toExtId w) := by
    simp [coordinates, Id.ofUnstructured.toExtId]
  exact encode_j_congr e a s B c hc hf w rfl ha hf'
    (Id.ofUnstructured.toExtIdPb'_flip w) (Id.ofUnstructured.toExtIdPb'_flip w)
    hcc (Id.ofUnstructured.reflCase_tp p)

private lemma forget_encoded {d : IdIntro U V} (D : StructuredUniverse.Id d W)
    [D.IsCoherent] (h : encodes e D) (hi : d.toUnstructured = i) :
    HEq (Id.toUnstructured d D) e := by
  subst i
  apply heq_of_eq
  have ext (j k : PolymorphicIdElim d.toUnstructured W.toUnstructuredUniverse)
      (he : @j.jElim = @k.jElim) : j = k := by
    cases j; cases k; exact PolymorphicIdElim.mk.injEq .. |>.mpr he
  apply ext
  funext Γ A a ha B c hc
  subst A
  have hf : coordinates d.toUnstructured d a (Id.toUnstructured.toExtId d rfl) := by
    simp [coordinates, Id.toUnstructured.toExtId]
  have he := h a hf (Id.toUnstructured.toExtIdPb'_flip d rfl) B c hc
    (Id.toUnstructured.toIUvPolyTm_aux d rfl B hc)
  dsimp only [Id.toUnstructured, Id.toUnstructured.j, Id.toUnstructured.toIUvPolyTm,
    Id.toUnstructured.toIUvPolyTy]
  rw! (castMode := .all) [he]
  exact UvPoly.Equiv.snd'_mk' a (Id.toUnstructured.toExtIdPb'_flip d rfl)
    (e.jElim a rfl B c hc)

/-- Forgetting the coherent weak pullback recovers J. The two eliminators
are indexed by the propositionally equal introduction records above. -/
theorem idElim_roundtrip :
    HEq (Id.toUnstructured (IdIntro.ofUnstructured i) (Id.ofUnstructured e)) e :=
  forget_encoded e _ (encodes_mk e) (idIntro_roundtrip i)

end

private lemma idSeq_ext {s : UnstructuredUniverse.UHomSeq C}
    (I J : s.IdSeq)
    (h : ∀ i hi, @UnstructuredUniverse.UHomSeq.IdSeq.idIntro _ _ _ s I i hi =
      @UnstructuredUniverse.UHomSeq.IdSeq.idIntro _ _ _ s J i hi)
    (k : ∀ i j hi hj, HEq (@UnstructuredUniverse.UHomSeq.IdSeq.idElim _ _ _ s I i j hi hj)
      (@UnstructuredUniverse.UHomSeq.IdSeq.idElim _ _ _ s J i j hi hj)) :
    I = J := by
  rcases I with ⟨introI, elimI⟩
  rcases J with ⟨introJ, elimJ⟩
  have hi : @introI = @introJ := by funext i n; exact h i n
  subst introJ
  have he : @elimI = @elimJ := by funext i j n m; exact eq_of_heq (k i j n m)
  subst elimJ
  rfl

/-- The structured identity sequence has exactly the original introduction
and elimination operations after forgetting, for every pair of levels. -/
theorem idSeq_roundtrip (s : UHomSeq R) (I : s.toUnstructured.IdSeq) :
    UHomSeq.IdSeq.toUnstructured s (I := UHomSeq.IdSeq.ofUnstructured s I) = I := by
  apply idSeq_ext
  · intro i hi
    exact idIntro_roundtrip (U := s[i]) (V := s[i])
      (@UnstructuredUniverse.UHomSeq.IdSeq.idIntro _ _ _ _ I i hi)
  · intro i j hi hj
    exact idElim_roundtrip (U := s[i]) (V := s[i]) (W := s[j])
      (@UnstructuredUniverse.UHomSeq.IdSeq.idElim _ _ _ _ I i j hi hj)

end SimplicialHoTT.PR178
