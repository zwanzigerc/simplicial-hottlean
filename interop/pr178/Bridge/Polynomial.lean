import Bridge.Tower

/-!
# The two representations of the universe polynomial

Compare the simplicial object of pairs with HoTTLean's intrinsic
polynomial. The isomorphism preserves the actual code and family in
every test context, including their dependence on the context.
-/
noncomputable section
open CategoryTheory Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.PR178

universe v
variable {κ : Cardinal.{v}} (D : Classifier κ)
local notation "M" => D.universeOf
local notation "N" => level D

namespace Polynomial
variable {Γ X Y : Kan.{v}}

/-- Send the concrete universal pair to the native one. -/
def encode (X : Kan.{v}) : (M).Ptp.obj X ⟶ (N).Ptp.obj X :=
  StructuredUniverse.PtpEquiv.mk (N) ((M).generic X).a ((M).generic X).b

theorem encode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk (M) A B ≫ encode D X =
      StructuredUniverse.PtpEquiv.mk (N) A B := by
  unfold encode
  refine (StructuredUniverse.PtpEquiv.mk_comp_left (N) _ _ A
    (((M).generic X).first A B) _).trans ?_
  exact congrArg (StructuredUniverse.PtpEquiv.mk (N) A) (((M).generic X).second A B)

theorem encode_apply (f : Γ ⟶ (M).Ptp.obj X) :
    f ≫ encode D X = StructuredUniverse.PtpEquiv.mk (N)
      (SimplicialUniverse.PtpEquiv.fst (M) f) (SimplicialUniverse.PtpEquiv.snd (M) f) :=
  StructuredUniverse.PtpEquiv.mk_comp_left (N) f _ _ rfl _

open StructuredUniverse.PtpEquiv in
def decode (X : Kan.{v}) : (N).Ptp.obj X ⟶ (M).Ptp.obj X :=
  SimplicialUniverse.PtpEquiv.mk (M) (fst (N) (𝟙 _)) (snd (N) (𝟙 _))

open StructuredUniverse.PtpEquiv in
theorem decode_mk (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    mk (N) A B ≫ decode D X = SimplicialUniverse.PtpEquiv.mk (M) A B := by
  let f := mk (N) A B
  have e : f ≫ fst (N) (𝟙 _) = A :=
    (fst_comp_left (N) (AB := 𝟙 _) f).symm.trans (by rw [Category.comp_id]; exact fst_mk ..)
  unfold decode
  refine (SimplicialUniverse.PtpEquiv.mk_comp_left (M) f _ A e _).trans ?_
  apply congrArg (SimplicialUniverse.PtpEquiv.mk (M) A)
  have h := snd_comp_left (N) (AB := 𝟙 _) rfl e
  rw! [Category.comp_id] at h
  exact h.symm.trans (snd_mk (N) A B)

def iso (X : Kan.{v}) : (M).Ptp.obj X ≅ (N).Ptp.obj X where
  hom := encode D X
  inv := decode D X
  hom_inv_id := by
    unfold encode
    refine (decode_mk D ((M).generic X).a ((M).generic X).b).trans ?_
    apply Eq.symm
    apply ((M).generic X).unique _ _ _ (Category.id_comp _)
    simp [SimplicialUniverse.wk_id]
  inv_hom_id := by
    unfold decode
    refine (encode_mk D _ _).trans ?_
    exact StructuredUniverse.PtpEquiv.eta (N) (𝟙 _)

theorem naturality (g : X ⟶ Y) :
    (M).Ptp.map g ≫ encode D Y = encode D X ≫ (N).Ptp.map g := by
  unfold encode
  refine Eq.trans ?_ (StructuredUniverse.PtpEquiv.mk_comp_right (N) g
    ((M).generic X).a ((M).generic X).b).symm
  exact (StructuredUniverse.PtpEquiv.mk_comp_left (N) _ _ _
    ((M).polyMap_a g) _).trans
      (congrArg (StructuredUniverse.PtpEquiv.mk (N) _) ((M).polyMap_b g))

end Polynomial

/-- The native polynomial realizes the simplicial dependent product of
constant families, naturally in its argument. -/
def polynomialIso : (M).Ptp ≅ (N).Ptp :=
  NatIso.ofComponents (Polynomial.iso D) (fun g => Polynomial.naturality D g)

/-- The comparison leaves each code and its dependent family unchanged. -/
@[reassoc]
theorem polynomialIso_mk {Γ X : Kan.{v}} (A : Γ ⟶ (M).Ty) (B : (M).ext A ⟶ X) :
    SimplicialUniverse.PtpEquiv.mk (M) A B ≫ (polynomialIso D).hom.app X =
      StructuredUniverse.PtpEquiv.mk (N) A B :=
  Polynomial.encode_mk D A B

#print axioms polynomialIso
#print axioms polynomialIso_mk
end SimplicialHoTT.PR178
