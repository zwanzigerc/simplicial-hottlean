/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import Bridge.Tower

/-!
# The two representations of the universe polynomial

Compare the simplicial object of pairs with HoTTLean's intrinsic polynomial. For a fibrant display
`L`, the model's polynomial functor of its universe `L.universeOf`, given by the chosen universal
pairs of codes and families (the simplicial dependent product of constant families), is naturally
isomorphic to the pull request's polynomial functor of the structured universe `displayLevel L`.
The isomorphism preserves the actual code and family in every test context, including their
dependence on the context. For a classifier `D`, with its universe `D.universeOf` and its
structured universe `level D`, the comparison is that of the fibrant display
`D.toFibrantDisplay`.

## Main definitions

* `PR178.displayPolynomialIso`: the natural isomorphism of polynomial functors, for a fibrant
  display.
* `PR178.polynomialIso`: the natural isomorphism of polynomial functors, for a classifier.

## Main results

* `PR178.displayPolynomialIso_mk`, `PR178.polynomialIso_mk`: the isomorphism sends the pair of a
  code and a family to the same pair.

## Implementation notes

`Model.SimplicialUniverse` is the model's own structured universe with its polynomial functors,
declared as `Model.StructuredUniverse` in `SimplicialHoTT.NaturalModel.PolynomialCore` and renamed
in the bridge's staged copy of the model, so that `Model.StructuredUniverse` is the pull request's
structure.
-/
noncomputable section
open CategoryTheory Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178

universe v

namespace DisplayPolynomial
variable (L : FibrantDisplay.{v}) {Γ X Y : Kan.{v}}
local notation "M" => L.universeOf
local notation "N" => displayLevel L

/-- Send the concrete universal pair to the native one. -/
def encode (X : Kan.{v}) : (M).Ptp.obj X ⟶ (N).Ptp.obj X :=
  StructuredUniverse.PtpEquiv.mk (N) ((M).generic X).a ((M).generic X).b

/-- The map `encode` sends the concrete pair of a code `A` and a family `B` to the native pair. -/
theorem encode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk (M) A B ≫ encode L X =
      StructuredUniverse.PtpEquiv.mk (N) A B := by
  unfold encode
  refine (StructuredUniverse.PtpEquiv.mk_comp_left (N) _ _ A
    (((M).generic X).first A B) _).trans ?_
  exact congrArg (StructuredUniverse.PtpEquiv.mk (N) A) (((M).generic X).second A B)

/-- Composing a map into the concrete polynomial with `encode` pairs its code and family in the
native polynomial. -/
theorem encode_apply (f : Γ ⟶ (M).Ptp.obj X) :
    f ≫ encode L X = StructuredUniverse.PtpEquiv.mk (N)
      (SimplicialUniverse.PtpEquiv.fst (M) f) (SimplicialUniverse.PtpEquiv.snd (M) f) :=
  StructuredUniverse.PtpEquiv.mk_comp_left (N) f _ _ rfl _

open StructuredUniverse.PtpEquiv in
/-- Send the native universal pair to the concrete one. -/
def decode (X : Kan.{v}) : (N).Ptp.obj X ⟶ (M).Ptp.obj X :=
  SimplicialUniverse.PtpEquiv.mk (M) (fst (N) (𝟙 _)) (snd (N) (𝟙 _))

open StructuredUniverse.PtpEquiv in
/-- The map `decode` sends the native pair of a code `A` and a family `B` to the concrete pair. -/
theorem decode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    mk (N) A B ≫ decode L X = SimplicialUniverse.PtpEquiv.mk (M) A B := by
  let f := mk (N) A B
  have e : f ≫ fst (N) (𝟙 _) = A :=
    (fst_comp_left (N) (AB := 𝟙 _) f).symm.trans (by rw [Category.comp_id]; exact fst_mk ..)
  unfold decode
  refine (SimplicialUniverse.PtpEquiv.mk_comp_left (M) f _ A e _).trans ?_
  apply congrArg (SimplicialUniverse.PtpEquiv.mk (M) A)
  have h := snd_comp_left (N) (AB := 𝟙 _) rfl e
  rw! [Category.comp_id] at h
  exact h.symm.trans (snd_mk (N) A B)

/-- The component at `X` of the comparison of polynomials: `encode` and `decode` are inverse. -/
def iso (X : Kan.{v}) : (M).Ptp.obj X ≅ (N).Ptp.obj X where
  hom := encode L X
  inv := decode L X
  hom_inv_id := by
    unfold encode
    refine (decode_mk L ((M).generic X).a ((M).generic X).b).trans ?_
    apply Eq.symm
    apply ((M).generic X).unique _ _ _ (Category.id_comp _)
    simp [SimplicialUniverse.wk_id]
  inv_hom_id := by
    unfold decode
    refine (encode_mk L _ _).trans ?_
    exact StructuredUniverse.PtpEquiv.eta (N) (𝟙 _)

/-- The maps `encode` are natural in the argument of the polynomials. -/
theorem naturality (g : X ⟶ Y) :
    (M).Ptp.map g ≫ encode L Y = encode L X ≫ (N).Ptp.map g := by
  unfold encode
  refine Eq.trans ?_ (StructuredUniverse.PtpEquiv.mk_comp_right (N) g
    ((M).generic X).a ((M).generic X).b).symm
  exact (StructuredUniverse.PtpEquiv.mk_comp_left (N) _ _ _
    ((M).polyMap_a g) _).trans
      (congrArg (StructuredUniverse.PtpEquiv.mk (N) _) ((M).polyMap_b g))

end DisplayPolynomial

section
variable (L : FibrantDisplay.{v})

/-- The native polynomial functor of `displayLevel L` is naturally isomorphic to the model's, the
simplicial dependent product of constant families. -/
def displayPolynomialIso : L.universeOf.Ptp ≅ (displayLevel L).Ptp :=
  NatIso.ofComponents (DisplayPolynomial.iso L) (fun g => DisplayPolynomial.naturality L g)

/-- The comparison leaves each code and its dependent family unchanged. -/
@[reassoc]
theorem displayPolynomialIso_mk {Γ X : Kan.{v}} (A : Γ ⟶ L.universeOf.Ty)
    (B : L.universeOf.ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk L.universeOf A B ≫ (displayPolynomialIso L).hom.app X =
      StructuredUniverse.PtpEquiv.mk (displayLevel L) A B :=
  DisplayPolynomial.encode_mk L A B

end

variable {κ : Cardinal.{v}} (D : Classifier κ)
local notation "M" => D.universeOf
local notation "N" => level D

namespace Polynomial
variable {Γ X Y : Kan.{v}}

/-- Send the concrete universal pair to the native one. -/
def encode (X : Kan.{v}) : (M).Ptp.obj X ⟶ (N).Ptp.obj X :=
  DisplayPolynomial.encode D.toFibrantDisplay X

/-- The map `encode` sends the concrete pair of a code `A` and a family `B` to the native pair. -/
theorem encode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk (M) A B ≫ encode D X =
      StructuredUniverse.PtpEquiv.mk (N) A B :=
  DisplayPolynomial.encode_mk D.toFibrantDisplay A B

/-- Composing a map into the concrete polynomial with `encode` pairs its code and family in the
native polynomial. -/
theorem encode_apply (f : Γ ⟶ (M).Ptp.obj X) :
    f ≫ encode D X = StructuredUniverse.PtpEquiv.mk (N)
      (SimplicialUniverse.PtpEquiv.fst (M) f) (SimplicialUniverse.PtpEquiv.snd (M) f) :=
  DisplayPolynomial.encode_apply D.toFibrantDisplay f

/-- Send the native universal pair to the concrete one. -/
def decode (X : Kan.{v}) : (N).Ptp.obj X ⟶ (M).Ptp.obj X :=
  DisplayPolynomial.decode D.toFibrantDisplay X

open StructuredUniverse.PtpEquiv in
/-- The map `decode` sends the native pair of a code `A` and a family `B` to the concrete pair. -/
theorem decode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    mk (N) A B ≫ decode D X = SimplicialUniverse.PtpEquiv.mk (M) A B :=
  DisplayPolynomial.decode_mk D.toFibrantDisplay A B

/-- The component at `X` of the comparison of polynomials: `encode` and `decode` are inverse. -/
def iso (X : Kan.{v}) : (M).Ptp.obj X ≅ (N).Ptp.obj X :=
  DisplayPolynomial.iso D.toFibrantDisplay X

/-- The maps `encode` are natural in the argument of the polynomials. -/
theorem naturality (g : X ⟶ Y) :
    (M).Ptp.map g ≫ encode D Y = encode D X ≫ (N).Ptp.map g :=
  DisplayPolynomial.naturality D.toFibrantDisplay g

end Polynomial

/-- The native polynomial functor of `level D` is naturally isomorphic to the model's, the
simplicial dependent product of constant families. -/
def polynomialIso : (M).Ptp ≅ (N).Ptp :=
  displayPolynomialIso D.toFibrantDisplay

/-- The comparison leaves each code and its dependent family unchanged. -/
@[reassoc]
theorem polynomialIso_mk {Γ X : Kan.{v}} (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk (M) A B ≫ (polynomialIso D).hom.app X =
      StructuredUniverse.PtpEquiv.mk (N) A B :=
  displayPolynomialIso_mk D.toFibrantDisplay A B

end SimplicialHoTT.PR178
