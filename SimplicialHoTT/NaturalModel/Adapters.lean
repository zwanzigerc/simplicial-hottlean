/-
Copyright (c) 2025 Joseph Hua, Wojciech Nawrocki, Mario Carneiro,
  Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Hua, Wojciech Nawrocki, Mario Carneiro, Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.Composition

/-!
# Π- and Σ-types from polynomial pullback squares

For structured universes `U0`, `U1` and `U2` with polynomial functors, a `PolymorphicPi U0 U1 U2`
is a pullback square with vertical sides `U0.Ptp.map U1.tp` and `U2.tp`. Its bottom map `Pi`
sends a type `A` of `U0` with a family `B` of `U1`-types over `A` to the `U2`-type `Π_A B`, and
its top map `lam` sends a family of terms to its λ-abstraction. A `PolymorphicSigma U0 U1 U2` is
a pullback square with vertical sides the composite projection `U0.compP U1` of `Composition` and
`U2.tp`, with horizontal maps `pair` and `Sig`. From these squares the module derives the
elementary rules: formation, abstraction and application, pairing and the two projections, their
β- and η-laws, and their stability under substitution. `toUnstructured` packages them as the
unstructured Π- and Σ-structures that HoTTLean's interpreter uses.

## Main definitions

* `PolymorphicPi`, `StructuredUniverse.Pi`: Π-types, given by a pullback square from
  `U0.Ptp.map U1.tp` to `U2.tp`.
* `PolymorphicPi.mkPi`, `PolymorphicPi.mkLam`, `PolymorphicPi.unLam`, `PolymorphicPi.mkApp`:
  formation, abstraction, its inverse, and application.
* `PolymorphicPi.toUnstructured`: the corresponding unstructured Π-structure.
* `PolymorphicSigma`, `StructuredUniverse.Sigma`: Σ-types, given by a pullback square from
  `U0.compP U1` to `U2.tp`.
* `PolymorphicSigma.mkSig`, `PolymorphicSigma.mkPair`, `PolymorphicSigma.mkFst`,
  `PolymorphicSigma.mkSnd`: formation, pairing and the two projections.
* `PolymorphicSigma.toUnstructured`: the corresponding unstructured Σ-structure.

## Main results

* `PolymorphicPi.mkApp_mkLam`, `PolymorphicPi.etaExpand_eq`: the β- and η-laws of Π.
* `PolymorphicPi.unLam_mkLam`, `PolymorphicPi.mkLam_unLam`: abstraction and `unLam` are inverse.
* `PolymorphicSigma.mkFst_mkPair`, `PolymorphicSigma.mkSnd_mkPair`,
  `PolymorphicSigma.mkPair_mkFst_mkSnd`: the β- and η-laws of Σ.
* The lemmas named `comp_*`: stability of the operations under substitution.

## References

* Awodey, *Natural models of homotopy type theory*, arXiv:1406.3219: Π- and Σ-types in a
  natural model given by pullback squares built from its polynomial functor.
* Ported from sinhp/HoTTLean, branch TYPES2026, commit a9344e9fde264bcf375a0c5ea0f0d370080f9db7,
  Apache License 2.0: `HoTTLean/Model/Structured/StructuredUniverse.lean`, lines 354–569 and
  649–818. The proofs use the universal properties of the polynomial and its composition. The Π
  and Σ operations there descend from the universe-sequence API of
  `HoTTLean/Model/Natural/UHom.lean`.
-/

universe v u

noncomputable section

open CategoryTheory Limits Opposite

namespace Model.StructuredUniverse

open Model.UnstructuredUniverse

variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx}
  [HasPolynomials R] (M : StructuredUniverse R)

/-! ## Pi types -/

/-- The structure on three universes that for
`A : Γ ⟶ U0.Ty` and `B : Γ.A ⟶ U1.Ty` constructs a Π-type `Π_A B : Γ ⟶ U2.Ty`.
-/
structure PolymorphicPi (U0 U1 U2 : StructuredUniverse R) where
  /-- Formation: composed with the map classifying a type `A` of `U0` and a family `B` of
  `U1`-types over `A`, it gives the `U2`-type `Π_A B` (`mkPi`). -/
  Pi : U0.Ptp.obj U1.Ty ⟶ U2.Ty
  /-- Abstraction: composed with the map classifying a type `A` of `U0` and a family `t` of
  `U1`-terms over `A`, it gives the `U2`-term `λ_A t` (`mkLam`). -/
  lam : U0.Ptp.obj U1.Tm ⟶ U2.Tm
  /-- The square is a pullback: every term of `Π_A B` is `λ_A t` for exactly one family `t` of
  terms of `B`. -/
  Pi_pullback : IsPullback lam (U0.Ptp.map U1.tp) U2.tp Pi

/-- A universe `M` has Π-type structure. This is the data of a pullback square
```
       lam
Ptp Tm ------> Tm
  |             |
Ptp tp          |tp
  |             |
  V             V
Ptp Ty ------> Ty
        Pi
```
-/
protected abbrev Pi := PolymorphicPi M M M

namespace PolymorphicPi

variable {U0 U1 U2 : StructuredUniverse R} {Γ : Ctx}

private lemma snd_congr {X : Ctx} {A : Γ ⟶ M.Ty} {u v : Γ ⟶ M.Ptp.obj X}
    (e : u = v) {h : PtpEquiv.fst M u = A} {k : PtpEquiv.fst M v = A} :
    PtpEquiv.snd M u A h = PtpEquiv.snd M v A k := by
  subst v
  rfl

section
variable (P : PolymorphicPi U0 U1 U2)

/-- Π-formation: the `U2`-type `Π_A B` of a `U0`-type `A` and a family `B` of `U1`-types over `A`.
```
Γ ⊢₀ A  Γ.A ⊢₁ B
-----------------
Γ ⊢₂ ΠA. B
``` -/
def mkPi {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty) : Γ ⟶ U2.Ty :=
  PtpEquiv.mk U0 A B ≫ P.Pi

theorem comp_mkPi {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : (Γ) ⟶ U0.Ty) (σA) (eq : (σ) ≫ A = σA)
    (B : (U0.ext A) ⟶ U1.Ty) :
    (σ) ≫ P.mkPi A B = P.mkPi σA ((U0.substWk σ A _ eq) ≫ B) := by
  simp [mkPi, ← Category.assoc, PtpEquiv.mk_comp_left (eq := eq)]

/-- Abstraction: the `U2`-term `λ_A t` of a family `t` of `U1`-terms over a `U0`-type `A`.
```
Γ ⊢₀ A  Γ.A ⊢₁ t : B
-------------------------
Γ ⊢₂ λA. t : ΠA. B
``` -/
def mkLam {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (t : (U0.ext A) ⟶ U1.Tm) : (Γ) ⟶ U2.Tm :=
  PtpEquiv.mk U0 A t ≫ P.lam

@[simp]
theorem mkLam_tp {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (t : (U0.ext A) ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B) :
    P.mkLam A t ≫ U2.tp = P.mkPi A B := by
  simp [mkLam, mkPi, P.Pi_pullback.w, PtpEquiv.mk_map_assoc, t_tp]

theorem comp_mkLam {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : (Γ) ⟶ U0.Ty) (σA) (eq : (σ) ≫ A = σA) (t : (U0.ext A) ⟶ U1.Tm) :
    (σ) ≫ P.mkLam A t = P.mkLam σA ((U0.substWk σ A _ eq) ≫ t) := by
  simp [mkLam, ← Category.assoc, PtpEquiv.mk_comp_left (eq := eq)]

/-- The inverse of λ-abstraction: the family of `U1`-terms over `A` whose abstraction is a term
`f` of `Π_A B`.
```
Γ ⊢₀ A  Γ ⊢₂ f : ΠA. B
-----------------------------
Γ.A ⊢₁ unlam f : B
``` -/
def unLam {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : (Γ) ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    (U0.ext A) ⟶ U1.Tm := by
  let total : (Γ) ⟶ U0.Ptp.obj U1.Tm :=
    P.Pi_pullback.lift f (PtpEquiv.mk U0 A B) f_tp
  refine PtpEquiv.snd U0 total _ ?_
  have eq : total ≫ U0.Ptp.map U1.tp = PtpEquiv.mk U0 A B :=
    (P.Pi_pullback).lift_snd ..
  rw [← PtpEquiv.fst_comp_right U0 (AB := total) U1.tp, eq, PtpEquiv.fst_mk]

@[simp]
theorem unLam_tp {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : (Γ) ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.unLam A B f f_tp ≫ U1.tp = B := by
  rw [unLam, ← PtpEquiv.snd_comp_right]
  exact (snd_congr U0 (P.Pi_pullback.lift_snd ..)).trans (PtpEquiv.snd_mk U0 A B)

theorem comp_unLam {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : (Γ) ⟶ U0.Ty) (σA) (eq : (σ) ≫ A = σA) (B : (U0.ext A) ⟶ U1.Ty)
    (f : (Γ) ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    (U0.substWk σ A _ eq) ≫ P.unLam A B f f_tp =
      P.unLam σA ((U0.substWk σ A _ eq) ≫ B)
        ((σ) ≫ f) (by simp [eq, f_tp, comp_mkPi]) := by
  simp only [unLam]
  rw [← PtpEquiv.snd_comp_left]
  apply snd_congr
  apply P.Pi_pullback.hom_ext
  · erw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
  · erw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd,
      PtpEquiv.mk_comp_left (eq := eq)]

/-- Application of a term `f` of `Π_A B` to a term `a` of `A`: a term of `B[a]`.
```
Γ ⊢₂ f : ΠA. B  Γ ⊢₀ a : A
---------------------------------
Γ ⊢₁ f a : B[id.a]
``` -/
def mkApp {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : (Γ) ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : (Γ) ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) : (Γ) ⟶ U1.Tm :=
  (U0.sec A a a_tp) ≫ P.unLam A B f f_tp

@[simp]
theorem mkApp_tp {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : (Γ) ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : (Γ) ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    P.mkApp A B f f_tp a a_tp ≫ U1.tp = (U0.sec A a a_tp) ≫ B := by
  simp [mkApp]

theorem comp_mkApp {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (σA) (eq : σ ≫ A = σA) (B : (U0.ext A) ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    σ ≫ P.mkApp A B f f_tp a a_tp =
      P.mkApp σA (U0.substWk σ A _ eq ≫ B)
        (σ ≫ f) (by simp [f_tp, comp_mkPi (eq := eq)])
        (σ ≫ a) (by simp [a_tp, eq]) := by
  unfold mkApp; rw [← Category.assoc,
    comp_sec (eq := eq), Category.assoc, comp_unLam (eq := eq)]

@[simp]
theorem mkLam_unLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.mkLam A (P.unLam A B f f_tp) = f := by
  let total : Γ ⟶ U0.Ptp.obj U1.Tm :=
    (P.Pi_pullback).lift f (PtpEquiv.mk U0 A B) f_tp
  have h : total ≫ U0.Ptp.map U1.tp = PtpEquiv.mk U0 A B :=
    (P.Pi_pullback).lift_snd ..
  have e : PtpEquiv.fst U0 total = A := by
    rw [← PtpEquiv.fst_comp_right U0 (AB := total) U1.tp, h, PtpEquiv.fst_mk]
  have k : PtpEquiv.mk U0 A (PtpEquiv.snd U0 total A e) = total := by
    apply PtpEquiv.ext _ (A := A) (by simp) (by simp [e]) (by simp)
  change PtpEquiv.mk U0 A (PtpEquiv.snd U0 total A e) ≫ P.lam = f
  rw [k]
  exact (P.Pi_pullback).lift_fst ..

@[simp]
theorem unLam_mkLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : U0.ext A ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B)
    (lam_tp : P.mkLam A t ≫ U2.tp = P.mkPi A B) :
    P.unLam A B (P.mkLam A t) lam_tp = t := by
  unfold unLam
  refine (snd_congr U0 ?_).trans (PtpEquiv.snd_mk U0 A t)
  apply P.Pi_pullback.hom_ext
  · exact P.Pi_pullback.lift_fst ..
  · erw [IsPullback.lift_snd, PtpEquiv.mk_comp_right, t_tp]

/-- The η-expansion `λ_A (f[↑] v₀)` of a term `f` of `Π_A B`; it is `f` again (`etaExpand_eq`).
```
Γ ⊢₂ f : ΠA. B
--------------------------------------
Γ ⊢₂ λA. f[↑] v₀ : ΠA. B
```
-/
def etaExpand {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    (Γ) ⟶ U2.Tm :=
  P.mkLam A <|
    P.mkApp
      (U0.disp A ≫ A) (U0.substWk .. ≫ B) (U0.disp A ≫ f)
        (by simp [f_tp, comp_mkPi])
      (U0.var A) (U0.var_tp A)

theorem etaExpand_eq {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.etaExpand A B f f_tp = f := by
  simp only [etaExpand]
  convert P.mkLam_unLam A B f f_tp using 2
  simp only [mkApp]; rw [← comp_unLam (f_tp := f_tp), ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (P.unLam ..)]
  congr 2
  apply (U0.disp_pullback A).hom_ext <;> simp

/-- The β-law of Π-types.
```
Γ ⊢₀ A  Γ.A ⊢₁ t : B  Γ ⊢₀ a : A
--------------------------------
Γ ⊢₁ (λA. t) a ≡ t[a] : B[a]
``` -/
@[simp]
theorem mkApp_mkLam {Γ : Ctx} (A : (Γ) ⟶ U0.Ty) (B : (U0.ext A) ⟶ U1.Ty)
    (t : (U0.ext A) ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B)
    (lam_tp : P.mkLam A t ≫ U2.tp = P.mkPi A B)
    (a : (Γ) ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    P.mkApp A B (P.mkLam A t) lam_tp a a_tp = (U0.sec A a a_tp) ≫ t := by
  rwa [mkApp, unLam_mkLam]

/-- The unstructured Π-structure on the underlying universes: formation `mkPi`, abstraction
`mkLam` and its inverse `unLam`, with their typing laws, the stability of formation and
abstraction under substitution, and the two inverse laws. -/
def toUnstructured :
    UnstructuredUniverse.PolymorphicPi U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse where
  Pi := P.mkPi _
  Pi_comp _ _ _ _ _ := (P.comp_mkPi ..).symm
  lam _ b _ := P.mkLam _ b
  lam_comp σ A σA eq _ b _ := (P.comp_mkLam σ A σA eq b).symm
  lam_tp B b b_tp := P.mkLam_tp _ B b b_tp
  unLam := P.unLam _
  unLam_tp B f f_tp := P.unLam_tp _ B f f_tp
  unLam_lam B b b_tp := P.unLam_mkLam _ B b b_tp _
  lam_unLam B := P.mkLam_unLam _ B

end

end PolymorphicPi

/-! ## Sigma types -/

/-- The structure on three universes that for
`A : Γ ⟶ U0.Ty` and `B : Γ.A ⟶ U1.Ty` constructs a Σ-type `Σ_A B : Γ ⟶ U2.Ty`. -/
structure PolymorphicSigma (U0 U1 U2 : StructuredUniverse R) where
  /-- Formation: composed with the map classifying a type `A` of `U0` and a family `B` of
  `U1`-types over `A`, it gives the `U2`-type `Σ_A B` (`mkSig`). -/
  Sig : U0.Ptp.obj U1.Ty ⟶ U2.Ty
  /-- Pairing: a map into `U0.compDom U1` amounts to a term `a` of a type `A` of `U0`, a family
  `B` of `U1`-types over `A` and a term `b` of type `B[a]`; `pair` sends it to the `U2`-term
  `⟨a, b⟩` (`mkPair`). -/
  pair : U0.compDom U1 ⟶ U2.Tm
  /-- The square is a pullback: every term of `Σ_A B` is `⟨a, b⟩` for exactly one pair of terms
  `a` and `b`. -/
  Sig_pullback : IsPullback pair (U0.compP U1) U2.tp Sig

/-- A universe `M` has Σ-type structure. This is the data of a pullback square
```
        pair
compDom ------> Tm
  |             |
 compP          |tp
  |             |
  V             V
Ptp Ty ------> Ty
        Sig
```
-/
protected abbrev Sigma := PolymorphicSigma M M M

namespace PolymorphicSigma

variable {U0 U1 U2 : StructuredUniverse R} {Γ : Ctx}

section
variable (S : PolymorphicSigma U0 U1 U2)

/-- Σ-formation: the `U2`-type `Σ_A B` of a `U0`-type `A` and a family `B` of `U1`-types over `A`.
```
Γ ⊢₀ A  Γ.A ⊢₁ B
-----------------
Γ ⊢₂ ΣA. B
``` -/
def mkSig {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty) :
    Γ ⟶ U2.Ty :=
  PtpEquiv.mk U0 A B ≫ S.Sig

theorem comp_mkSig {Δ Γ : Ctx} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty) :
    σ ≫ S.mkSig A B = S.mkSig (σ ≫ A) ((U0.substWk σ A) ≫ B) := by
  simp [mkSig, ← Category.assoc, PtpEquiv.mk_comp_left]

/-- Pairing: the `U2`-term `⟨t, u⟩` of `Σ_A B` given by a term `t` of `A` and a term `u` of
`B[t]`.
```
Γ ⊢₀ t : A  Γ ⊢₁ u : B[t]
--------------------------
Γ ⊢₂ ⟨t, u⟩ : ΣA. B
``` -/
def mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    (Γ) ⟶ U2.Tm :=
  compDomEquiv.mk t t_tp B u u_tp ≫ S.pair

theorem comp_mkPair {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    σ ≫ S.mkPair A B t t_tp u u_tp =
      S.mkPair (σ ≫ A) ((U0.substWk σ A) ≫ B)
        (σ ≫ t) (by simp [t_tp])
        (σ ≫ u) (by simp [u_tp, comp_sec_assoc]) := by
  simp only [← Category.assoc, mkPair]; rw [compDomEquiv.comp_mk]

@[simp]
theorem mkPair_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkPair A B t t_tp u u_tp ≫ U2.tp = S.mkSig A B := by
  simp [mkPair, Category.assoc, S.Sig_pullback.w, mkSig, compDomEquiv.mk_comp_assoc]

/-- The first projection of a term `p` of `Σ_A B`: a term of `A` (`mkFst_tp`). -/
def mkFst {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    Γ ⟶ U0.Tm :=
  compDomEquiv.fst (S.Sig_pullback.lift p (PtpEquiv.mk _ A B) p_tp)

@[simp]
theorem mkFst_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkFst A B p p_tp ≫ U0.tp = A := by
  erw [mkFst, compDomEquiv.fst_tp, IsPullback.lift_snd, PtpEquiv.fst_mk]

@[simp]
theorem mkFst_mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkFst A B (S.mkPair A B t t_tp u u_tp) (by simp) = t := by
  simp only [mkFst, mkPair]
  convert compDomEquiv.fst_mk t t_tp B u u_tp using 2
  apply (S.Sig_pullback).hom_ext <;> simp [compDomEquiv.mk_comp]

theorem comp_mkFst {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    (σ) ≫ S.mkFst A B p p_tp =
      S.mkFst (σ ≫ A) (U0.substWk σ A ≫ B) (σ ≫ p)
        (by simp [p_tp, comp_mkSig]) := by
  simp only [mkFst]
  rw [← compDomEquiv.fst_comp]; congr 1
  apply S.Sig_pullback.hom_ext
  · erw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
  · erw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd,
      PtpEquiv.mk_comp_left (eq := rfl)]

/-- The second projection of a term `p` of `Σ_A B`: a term of `B` at the first projection of `p`
(`mkSnd_tp`). -/
def mkSnd {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    Γ ⟶ U1.Tm :=
  compDomEquiv.snd (S.Sig_pullback.lift p (PtpEquiv.mk _ A B) p_tp)

@[simp]
theorem mkSnd_mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkSnd A B (S.mkPair A B t t_tp u u_tp) (by simp) = u := by
  simp only [mkSnd, mkPair]
  convert compDomEquiv.snd_mk t t_tp B u u_tp using 2
  apply (S.Sig_pullback).hom_ext <;> simp [compDomEquiv.mk_comp]

protected theorem dependent_eq {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    compDomEquiv.dependent ((S.Sig_pullback).lift p (PtpEquiv.mk U0 A B) p_tp) A
      (S.mkFst_tp A B p p_tp) = B := by
  refine (compDomEquiv.dependent_eq _ A (S.mkFst_tp A B p p_tp)).trans ?_
  exact (PolymorphicPi.snd_congr U0 (S.Sig_pullback.lift_snd ..)).trans
    (PtpEquiv.snd_mk U0 A B)

@[simp]
theorem mkSnd_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkSnd A B p p_tp ≫ U1.tp =
      (U0.sec A (S.mkFst A B p p_tp) (by simp)) ≫ B := by
  generalize_proofs h
  simp [mkSnd, compDomEquiv.snd_tp (eq := h), S.dependent_eq]; rfl

theorem comp_mkSnd {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    σ ≫ S.mkSnd A B p p_tp =
      S.mkSnd (σ ≫ A) (U0.substWk σ A ≫ B) (σ ≫ p)
        (by simp [p_tp, comp_mkSig]) := by
  unfold mkSnd
  rw [← compDomEquiv.snd_comp]
  congr 1
  apply S.Sig_pullback.hom_ext
  · erw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
  · erw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd,
      PtpEquiv.mk_comp_left (eq := rfl)]

@[simp]
theorem mkPair_mkFst_mkSnd {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkPair A B
      (S.mkFst A B p p_tp) (by simp)
      (S.mkSnd A B p p_tp) (by simp) = p := by
  simp only [mkPair, mkFst, mkSnd]
  have := compDomEquiv.eta ((S.Sig_pullback).lift p (PtpEquiv.mk _ A B) p_tp)
    (eq := by rw [← mkFst.eq_def, mkFst_tp])
  conv at this => enter [1, 3]; apply S.dependent_eq
  rw [this]
  exact S.Sig_pullback.lift_fst ..

/-- The unstructured Σ-structure on the underlying universes: formation `mkSig`, pairing `mkPair`
and the projections `mkFst` and `mkSnd`, with their typing laws, the stability of formation and
pairing under substitution, and the β- and η-laws. -/
def toUnstructured :
    UnstructuredUniverse.PolymorphicSigma U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse where
  Sig := S.mkSig _
  Sig_comp _ _ _ eq _ := eq ▸ (S.comp_mkSig ..).symm
  pair := S.mkPair _
  pair_comp _ _ _ eq _ _ _ _ _ := eq ▸ (S.comp_mkPair ..).symm
  pair_tp := S.mkPair_tp _
  fst := S.mkFst _
  fst_tp := S.mkFst_tp _
  snd := S.mkSnd _
  snd_tp := S.mkSnd_tp _
  fst_pair := S.mkFst_mkPair _
  snd_pair := S.mkSnd_mkPair _
  pair_fst_snd := S.mkPair_mkFst_mkSnd _

end

end PolymorphicSigma

end Model.StructuredUniverse
