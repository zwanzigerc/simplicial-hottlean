/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.PolynomialCore

/-!
# Composition of universe projections

For structured universes `M` and `N`, a map `Γ ⟶ M.Ptp.obj N.Ty` classifies a pair of codes: a
type `A` of `M` and a family `B` of `N`-types over `A`. Over the object of pairs of codes, extend
twice by the generic pair, first by its type `compA` and then by its family `compB`. The result
is `compDom`, with the composite `compP` of the two display maps as its projection; Σ-types are
given by a pullback square from `compP` (`PolymorphicSigma` in `Adapters`). A map `Γ ⟶ compDom`
amounts to a term `α` of `M`, of some type `A`, a family `B` of `N`-types over `A`, and a term
`β` of `N` of type `B[α]` (namespace `compDomEquiv`). The universal property of this composite
follows from the two display pullbacks and the naturality of the polynomial representation.

## Main definitions

* `compA`, `compB`: the type and the family of the generic pair of codes.
* `compDom`, `compP`: the twice extended object and its projection to `M.Ptp.obj N.Ty`.
* `compDomEquiv.fst`, `compDomEquiv.dependent`, `compDomEquiv.snd`: the components of a map into
  `compDom`.
* `compDomEquiv.mk`: the map into `compDom` with given components.

## Main results

* `compDomEquiv.fst_mk`, `compDomEquiv.snd_mk`, `compDomEquiv.mk_comp`: the components of `mk`.
* `compDomEquiv.eta`, `compDomEquiv.ext`: a map into `compDom` is determined by its components.
* `compDomEquiv.comp_mk`: `mk` is stable under substitution.

## References

* API adapted from sinhp/HoTTLean, branch TYPES2026, commit
  a9344e9fde264bcf375a0c5ea0f0d370080f9db7, Apache License 2.0:
  `HoTTLean/Model/Structured/StructuredUniverse.lean`, lines 188–352.
-/

noncomputable section
open CategoryTheory Limits Opposite
namespace Model.StructuredUniverse
open Model.UnstructuredUniverse

universe u v
variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx} [HasPolynomials R]
  (M N : StructuredUniverse R)

/-- The first code of the generic pair. -/
abbrev compA : M.Ptp.obj N.Ty ⟶ M.Ty := PtpEquiv.fst M (𝟙 (M.Ptp.obj N.Ty))

/-- The second code, depending on the generic element of the first. -/
abbrev compB : M.ext (M.compA N) ⟶ N.Ty := PtpEquiv.snd M (𝟙 (M.Ptp.obj N.Ty))

/-- The object of pairs of codes extended by the generic type and then by the generic family: a
point is a pair of codes `(A, B)` with a term `a` of type `A` and a term `b` of type `B[a]`. -/
abbrev compDom : Ctx := N.ext (M.compB N)

/-- The projection of `compDom` to the object of pairs of codes, the composite of the two display
maps. -/
abbrev compP : M.compDom N ⟶ M.Ptp.obj N.Ty :=
  N.disp (M.compB N) ≫ M.disp (M.compA N)

namespace compDomEquiv

variable {M N : StructuredUniverse R} {Γ Δ : Ctx}

private theorem fst_generic (f : Γ ⟶ M.Ptp.obj N.Ty) :
    PtpEquiv.fst M f = f ≫ M.compA N := by
  simpa only [Category.comp_id] using
    PtpEquiv.fst_comp_left M (AB := 𝟙 (M.Ptp.obj N.Ty)) f

private theorem snd_generic (f : Γ ⟶ M.Ptp.obj N.Ty) {A} (e : PtpEquiv.fst M f = A) :
    PtpEquiv.snd M f A e =
      M.substWk f (M.compA N) A ((fst_generic (N := N) f).symm.trans e) ≫ M.compB N := by
  have h := PtpEquiv.snd_comp_left M (AB := 𝟙 (M.Ptp.obj N.Ty)) (σ := f)
      rfl ((fst_generic (N := N) f).symm.trans e)
  rw! [Category.comp_id] at h
  exact h

/-- The first term `α`, a term of `M`, of a map `ab : Γ ⟶ compDom`. -/
abbrev fst (ab : Γ ⟶ M.compDom N) : Γ ⟶ M.Tm :=
  ab ≫ N.disp (M.compB N) ≫ M.var (M.compA N)

theorem fst_tp (ab : Γ ⟶ M.compDom N) :
    fst ab ≫ M.tp = PtpEquiv.fst M (ab ≫ M.compP N) := by
  rw [fst_generic (N := N)]
  simp [fst, compP]

@[reassoc]
theorem fst_comp (ab : Γ ⟶ M.compDom N) (σ : Δ ⟶ Γ) :
    fst (σ ≫ ab) = σ ≫ fst ab := Category.assoc ..

/-- The family `B` of `N`-types of a map `ab : Γ ⟶ compDom`, over the extension by any type `A`
equal to the type of `fst ab`. -/
def dependent (ab : Γ ⟶ M.compDom N)
    (A := fst ab ≫ M.tp) (eq : fst ab ≫ M.tp = A := by rfl) : M.ext A ⟶ N.Ty :=
  PtpEquiv.snd M (ab ≫ M.compP N) A ((fst_tp ab).symm.trans eq)

lemma dependent_eq (ab : Γ ⟶ M.compDom N)
    (A := fst ab ≫ M.tp) (eq : fst ab ≫ M.tp = A := by rfl) :
    dependent ab A eq = PtpEquiv.snd M (ab ≫ M.compP N) A ((fst_tp ab).symm.trans eq) := rfl

/-- The second term `β`, a term of `N`, of a map `ab : Γ ⟶ compDom`; its type is the family
`dependent ab` at `fst ab` (`snd_tp`). -/
abbrev snd (ab : Γ ⟶ M.compDom N) : Γ ⟶ N.Tm := ab ≫ N.var (M.compB N)

@[reassoc]
theorem snd_comp (ab : Γ ⟶ M.compDom N) (σ : Δ ⟶ Γ) :
    snd (σ ≫ ab) = σ ≫ snd ab := Category.assoc ..

theorem snd_tp (ab : Γ ⟶ M.compDom N) {A} (eq : fst ab ≫ M.tp = A := by rfl) :
    snd ab ≫ N.tp = M.sec A (fst ab) eq ≫ dependent ab A eq := by
  rw [dependent_eq ab A eq, snd_generic (N := N), ← Category.assoc (M.sec _ _ _)]
  have e : (ab ≫ M.compP N) ≫ M.compA N = A :=
    (fst_generic (N := N) _).symm.trans ((fst_tp ab).symm.trans eq)
  have hs : M.sec A (fst ab) eq ≫ M.substWk (ab ≫ M.compP N) _ _ e =
      ab ≫ N.disp (M.compB N) := by
    apply (M.disp_pullback _).hom_ext <;> simp [fst, compP]
  rw [hs]
  simp [snd]

/-- The map into `compDom` with components a term `α` of type `A`, a family `B` of `N`-types over
`A` and a term `β` of type `B[α]`. Extend the classifying map once by each term, in order. -/
def mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty) (β : Γ ⟶ N.Tm)
    (h : β ≫ N.tp = M.sec A α eq ≫ B) : Γ ⟶ M.compDom N :=
  N.substCons (M.sec A α eq ≫ M.substWk (PtpEquiv.mk M A B) (M.compA N) A
    ((fst_generic (N := N) _).symm.trans (PtpEquiv.fst_mk M A B))) (M.compB N) β (by
      rw [Category.assoc, ← snd_generic (N := N) _ (PtpEquiv.fst_mk M A B), PtpEquiv.snd_mk]
      exact h)

@[simp]
theorem fst_mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A := by rfl) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (h : β ≫ N.tp = M.sec A α eq ≫ B) : fst (mk α eq B β h) = α := by
  simp [mk, fst]

@[simp]
theorem snd_mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (h : β ≫ N.tp = M.sec A α eq ≫ B) : snd (mk α eq B β h) = β := by
  simp [mk, snd]

@[reassoc]
lemma mk_comp (α : Γ ⟶ M.Tm) {A} (e1 : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (e2 : β ≫ N.tp = M.sec A α e1 ≫ B) :
    mk α e1 B β e2 ≫ M.compP N = PtpEquiv.mk M A B := by
  simp [mk, compP]

theorem ext_over {ab₁ ab₂ : Γ ⟶ M.compDom N}
    (h : ab₁ ≫ M.compP N = ab₂ ≫ M.compP N)
    (h1 : fst ab₁ = fst ab₂) (h2 : snd ab₁ = snd ab₂) : ab₁ = ab₂ := by
  refine (N.disp_pullback _).hom_ext h2 ?_
  apply (M.disp_pullback _).hom_ext
  · simpa only [fst, Category.assoc] using h1
  · simpa only [compP, Category.assoc] using h

theorem ext {ab₁ ab₂ : Γ ⟶ M.compDom N}
    {A} (eq : fst ab₁ ≫ M.tp = A) (h1 : fst ab₁ = fst ab₂)
    (h2 : dependent ab₁ A eq = dependent ab₂ A (h1 ▸ eq))
    (h3 : snd ab₁ = snd ab₂) : ab₁ = ab₂ := by
  refine ext_over ?_ h1 h3
  refine PtpEquiv.ext M A ((fst_tp ab₁).symm.trans eq) ?_ h2
  rw [← fst_tp, ← fst_tp, h1]

theorem comp_mk (α : Γ ⟶ M.Tm) {A} (e1 : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (e2 : β ≫ N.tp = M.sec A α e1 ≫ B) (σ : Δ ⟶ Γ) {σA} (e3 : σ ≫ A = σA) :
    σ ≫ mk α e1 B β e2 =
    mk (σ ≫ α) (by simp [e1, e3])
      (M.substWk σ A _ e3 ≫ B) (σ ≫ β)
      (by rw [Category.assoc, e2, ← Category.assoc, comp_sec _ _ _ _ e3, Category.assoc]) := by
  apply ext_over
  · rw [Category.assoc, mk_comp, mk_comp, PtpEquiv.mk_comp_left M σ A σA e3]
  · simp only [fst_comp, fst_mk]
  · rw [snd_comp, snd_mk, snd_mk]

theorem eta (ab : Γ ⟶ M.compDom N) {A} (eq : fst ab ≫ M.tp = A) :
    mk (fst ab) eq (dependent ab A eq) (snd ab) (snd_tp ab eq) = ab := by
  apply ext_over
  · rw [mk_comp]
    refine PtpEquiv.ext M A (PtpEquiv.fst_mk ..) ?_ (PtpEquiv.snd_mk M A (dependent ab A eq))
    rw [PtpEquiv.fst_mk, ← fst_tp, eq]
  · exact fst_mk _ eq _ _ _
  · rw [snd_mk]

end compDomEquiv
end Model.StructuredUniverse
