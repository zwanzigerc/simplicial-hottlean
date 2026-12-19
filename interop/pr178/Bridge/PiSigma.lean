/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Model.Structured.Interpretation

/-!
# Agreement of the polynomial and elementary operations

The pull request presents Π and Σ structures by pullback squares of polynomial functors. Starting
from HoTTLean's elementary operations (`UnstructuredUniverse.PolymorphicPi` and
`UnstructuredUniverse.PolymorphicSigma`), representing them by the two generic pullback squares
and then evaluating those squares recovers the given operations. The β and η laws determine the
elimination maps once the introduction maps agree.

## Main results

* `PR178.pi_roundtrip`, `PR178.sig_roundtrip`: the round trip returns the original Π and Σ.
* `PR178.piSeq_roundtrip`, `PR178.sigSeq_roundtrip`: the same for the Π and Σ operations of a
  structured universe sequence, for every pair of levels.
-/

open CategoryTheory Model Model.StructuredUniverse

namespace SimplicialHoTT.PR178

universe u v
variable {C : Type u} [Category.{v} C]

section
variable {M N O : UnstructuredUniverse C}

private theorem pi_ext (P Q : UnstructuredUniverse.PolymorphicPi M N O)
    (hp : @P.Pi = @Q.Pi) (hl : @P.lam = @Q.lam) : P = Q := by
  rcases P with ⟨Pi, _, lam, _, _, unLam, _, beta, _⟩
  rcases Q with ⟨Pi', _, lam', _, _, unLam', ht', _, eta'⟩
  dsimp only at hp hl
  subst Pi' lam'
  rw [UnstructuredUniverse.PolymorphicPi.mk.injEq]
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  funext Γ A B f hf
  have h := beta B (unLam' B f hf) (ht' ..)
  rw! [eta'] at h
  exact h

private theorem sig_ext (P Q : UnstructuredUniverse.PolymorphicSigma M N O)
    (hs : @P.Sig = @Q.Sig) (hp : @P.pair = @Q.pair) : P = Q := by
  rcases P with ⟨Sig, _, pair, _, _, fst, _, snd, _, beta1, beta2, _⟩
  rcases Q with ⟨Sig', _, pair', _, _, fst', hfst', snd', hsnd', _, _, eta'⟩
  dsimp only at hs hp
  subst Sig' pair'
  rw [UnstructuredUniverse.PolymorphicSigma.mk.injEq]
  refine ⟨rfl, rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · funext Γ A B s hs
    have h := beta1 B (fst' B s hs) (hfst' ..) (snd' B s hs) (hsnd' ..)
    rw! [eta'] at h
    exact h
  · funext Γ A B s hs
    have h := beta2 B (fst' B s hs) (hfst' ..) (snd' B s hs) (hsnd' ..)
    rw! [eta'] at h
    exact h
end

variable {R : MorphismProperty C} [ChosenTerminal C] [PiClan R]
  {U V W : StructuredUniverse R}

/-- Forgetting the structured Π built from an unstructured Π returns the original operations. -/
theorem pi_roundtrip (P : UnstructuredUniverse.PolymorphicPi U.toUnstructuredUniverse
    V.toUnstructuredUniverse W.toUnstructuredUniverse) :
    (PolymorphicPi.ofUnstructured P).toUnstructured = P := by
  apply pi_ext
  · funext Γ A B
    change PtpEquiv.mk U A B ≫ PolymorphicPi.ofUnstructured.Pi P = _
    rw [PolymorphicPi.ofUnstructured.Pi, ofYoneda_comp_left]
    dsimp only [PolymorphicPi.ofUnstructured.PiApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw! [PtpEquiv.fst_mk, PtpEquiv.snd_mk]
    rfl
  · funext Γ A B b hb
    subst B
    change PtpEquiv.mk U A b ≫ PolymorphicPi.ofUnstructured.lam P = _
    rw [PolymorphicPi.ofUnstructured.lam, ofYoneda_comp_left]
    dsimp only [PolymorphicPi.ofUnstructured.lamApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw! [PtpEquiv.fst_mk, PtpEquiv.snd_mk]
    rfl

/-- Forgetting the structured Σ built from an unstructured Σ returns the original operations. -/
theorem sig_roundtrip (S : UnstructuredUniverse.PolymorphicSigma U.toUnstructuredUniverse
    V.toUnstructuredUniverse W.toUnstructuredUniverse) :
    (PolymorphicSigma.ofUnstructured S).toUnstructured = S := by
  apply sig_ext
  · funext Γ A B
    change PtpEquiv.mk U A B ≫ PolymorphicSigma.ofUnstructured.Sig S = _
    rw [PolymorphicSigma.ofUnstructured.Sig, ofYoneda_comp_left]
    dsimp only [PolymorphicSigma.ofUnstructured.SigApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw! [PtpEquiv.fst_mk, PtpEquiv.snd_mk]
    rfl
  · funext Γ A B a ha b hb
    subst A
    change compDomEquiv.mk a rfl B b hb ≫ PolymorphicSigma.ofUnstructured.pair S = _
    rw [PolymorphicSigma.ofUnstructured.pair, ofYoneda_comp_left]
    dsimp only [PolymorphicSigma.ofUnstructured.pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw! [compDomEquiv.fst_mk a rfl, compDomEquiv.snd_mk, compDomEquiv.dependent_mk a rfl rfl]
    simp

variable (s : UHomSeq R)

/-- The structured Π operations of a universe sequence built from unstructured ones give these
back when forgotten, for every pair of levels. -/
theorem piSeq_roundtrip (P : UnstructuredUniverse.UHomSeq.PiSeq s.toUnstructured) :
    UHomSeq.PiSeq.toUnstructured s (P := UHomSeq.PiSeq.ofUnstructured s P) = P := by
  rcases P with ⟨p⟩
  refine congrArg UnstructuredUniverse.UHomSeq.PiSeq.mk ?_
  funext i j hi hj
  exact pi_roundtrip (U := s[i]) (V := s[j]) (W := s[max i j]'(max_lt hi hj)) (p i j hi hj)

/-- The structured Σ operations of a universe sequence built from unstructured ones give these
back when forgotten, for every pair of levels. -/
theorem sigSeq_roundtrip (S : UnstructuredUniverse.UHomSeq.SigSeq s.toUnstructured) :
    UHomSeq.SigSeq.toUnstructured s (S := UHomSeq.SigSeq.ofUnstructured s S) = S := by
  rcases S with ⟨p⟩
  refine congrArg UnstructuredUniverse.UHomSeq.SigSeq.mk ?_
  funext i j hi hj
  exact sig_roundtrip (U := s[i]) (V := s[j]) (W := s[max i j]'(max_lt hi hj)) (p i j hi hj)

end SimplicialHoTT.PR178
