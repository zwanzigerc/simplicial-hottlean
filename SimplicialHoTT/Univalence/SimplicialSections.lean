/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.Homotopy.InverseData
import SimplicialHoTT.Univalence.SimplicialFunctions

/-!
# Decoding sections as vertical homotopies

For a self-map `m` of a context extension `Γ.A` over `Γ`, a term of `Π a, Id(m a, a)`
is exactly a simplicial homotopy over `Γ` from `m` to the identity. The
interval map is computed in the ambient simplicial category.

The correspondence `readSection` composes three steps: take the body of the function, a term of
the identity type `Id(m a, a)` over `Γ.A`; read that term as a path in the fibres of the display,
by its path type; and lift the path through the pullback square of `Γ.A`. It commutes with
substitution, and the term `λ a. refl a` decodes to the constant homotopy.

## Main definitions

* `Operations.sectionCode`: the code of the section law `Π a, Id(m a, a)`.
* `Operations.readSection`: terms of `Π a, Id(m a, a)` correspond to homotopies over `Γ` from `m`
  to the identity.
* `Operations.sectionRefl`: the term `λ a. refl a`, when `m` is the identity.

## Main results

* `Operations.sectionCode_subst`: the section law commutes with substitution.
* `Operations.readSection_subst`: the decoded homotopy commutes with substitution.
* `Operations.readSection_refl`: `λ a. refl a` decodes to the constant homotopy.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open MonoidalCategory CartesianMonoidalCategory SSet SimplicialHoTT.Labelled
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v

variable (M : Operations.{v}) {Γ Δ : Kan.{v}} (A : M.Ty Γ) (m : M.Map A A)

/-- Apply the map to the generic element. -/
def sectionValue : M.U.ext A ⟶ M.U.Tm := ObjectProperty.homMk (m.val ≫ M.x A)

theorem sectionValue_tp : M.sectionValue A m ≫ M.U.tp = M.U.disp A ≫ A :=
  ((M.maps A A).symm m).property

/-- The identity type `Id(m a, a)` over `Γ.A`, between the value of `m` at the variable `a` and
`a` itself. -/
def sectionBody : M.Ty (M.U.ext A) :=
  M.D.idIntro.Id (M.sectionValue A m) (M.U.var A) (M.sectionValue_tp A m) (M.U.var_tp A)

/-- The code of the section law `Π a, Id(m a, a)` for a self-map `m` of `Γ.A` over `Γ`. -/
def sectionCode : M.Ty Γ := M.pi.Pi (M.sectionBody A m)

/-- Paths in the fibres of the display from the value of `m` at the variable to the variable: maps
`Γ.A ⊗ Δ[1] ⟶ Tm` of simplicial sets that lie over the type `A` at every time and have these two
endpoints. -/
abbrev SectionPath :=
  {H : M.X A ⊗ Δ[1] ⟶ M.D.ambient.Tm //
    H ≫ M.D.ambient.tp = fst (M.X A) Δ[1] ≫ M.p A ≫ A.hom ∧
    ι₀ ≫ H = m.val ≫ M.x A ∧ ι₁ ≫ H = M.x A}

/-- Terms of `Id(m a, a)` over `Γ.A` correspond to the paths of `SectionPath`, by the path type of
the display. -/
def sectionPaths : M.Tm (M.sectionBody A m) ≃ M.SectionPath A m :=
  M.D.pathTerms (M.sectionValue A m) (M.U.var A) (M.sectionValue_tp A m) (M.U.var_tp A)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
private def liftSection (H : M.SectionPath A m) :
    SliceHomotopy (M.p A) (M.p A) m.val (𝟙 (M.X A)) := by
  let L := (M.square A).lift H.val (fst _ Δ[1] ≫ M.p A)
    (by rw [Category.assoc, H.property.1])
  have hx : L ≫ M.x A = H.val := (M.square A).lift_fst ..
  have hp : L ≫ M.p A = fst _ Δ[1] ≫ M.p A := (M.square A).lift_snd ..
  refine ⟨.mk' L ?_ ?_, ?_⟩
  · apply (M.square A).hom_ext
    · rw [Category.assoc, hx, H.property.2.1]
    · rw [Category.assoc, hp, ι₀_fst_assoc, m.property]
  · apply (M.square A).hom_ext
    · rw [Category.assoc, hx, H.property.2.2, Category.id_comp]
    · rw [Category.assoc, hp, ι₁_fst_assoc, Category.id_comp]
  · rw [Homotopy.mk'_h, hp]

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The paths of `SectionPath` correspond to homotopies over `Γ` from `m` to the identity of `Γ.A`,
by the pullback square of `Γ.A`. -/
def sectionHomotopy :
    M.SectionPath A m ≃ SliceHomotopy (M.p A) (M.p A) m.val (𝟙 (M.X A)) where
  toFun := M.liftSection A m
  invFun H := ⟨H.homotopy.h ≫ M.x A, by
    rw [Category.assoc, (M.square A).w, ← Category.assoc, H.over, Category.assoc],
    by rw [← Category.assoc, H.homotopy.h₀],
    by rw [← Category.assoc, H.homotopy.h₁, Category.id_comp]⟩
  left_inv _ := Subtype.ext ((M.square A).lift_fst ..)
  right_inv H := InverseData.slice_ext ((M.square A).hom_ext
    ((M.square A).lift_fst ..) (((M.square A).lift_snd ..).trans H.over.symm))

/-- Terms of the section law `Π a, Id(m a, a)` correspond to homotopies over `Γ` from `m` to the
identity of `Γ.A`. -/
def readSection : M.Tm (M.sectionCode A m) ≃
    SliceHomotopy (M.p A) (M.p A) m.val (𝟙 (M.X A)) :=
  (M.bodies A (M.sectionBody A m)).trans
    ((M.sectionPaths A m).trans (M.sectionHomotopy A m))

theorem readSection_x (t : M.Tm (M.sectionCode A m)) :
    (M.readSection A m t).homotopy.h ≫ M.x A =
      (M.sectionPaths A m (M.bodies A (M.sectionBody A m) t)).val :=
  (M.square A).lift_fst ..

section Substitution
variable (σ : Δ ⟶ Γ) (m' : M.Map (σ ≫ A) (σ ≫ A))
  (hm : m'.val ≫ M.wk A σ = M.wk A σ ≫ m.val)
include hm

theorem sectionValue_subst :
    M.sectionValue (σ ≫ A) m' = M.U.substWk σ A ≫ M.sectionValue A m := by
  apply ObjectProperty.hom_ext
  change m'.val ≫ M.x (σ ≫ A) = M.wk A σ ≫ m.val ≫ M.x A
  rw [← Category.assoc, ← hm, Category.assoc, M.wk_x]

theorem sectionBody_subst :
    M.sectionBody (σ ≫ A) m' = M.U.substWk σ A ≫ M.sectionBody A m := by
  simp only [sectionBody, ← M.D.idIntro.Id_comp, substWk_disp_assoc, substWk_var,
    ← M.sectionValue_subst A m σ m' hm]

theorem sectionCode_subst : M.sectionCode (σ ≫ A) m' = σ ≫ M.sectionCode A m := by
  rw [sectionCode, M.sectionBody_subst A m σ m' hm, sectionCode, M.pi.Pi_comp]

omit hm in
private theorem pathTerms_congr (D : PathDisplay.{v}) {Y : Kan.{v}}
    {T T' : Y ⟶ D.closed.restrict.Ty}
    {a b a' b' : Y ⟶ D.closed.restrict.Tm}
    {ha : a ≫ D.closed.restrict.tp = T} {hb : b ≫ D.closed.restrict.tp = T}
    {ha' : a' ≫ D.closed.restrict.tp = T'} {hb' : b' ≫ D.closed.restrict.tp = T'}
    {r : {t : Y ⟶ D.closed.restrict.Tm // t ≫ D.closed.restrict.tp = D.idIntro.Id a b ha hb}}
    {r' : {t : Y ⟶ D.closed.restrict.Tm // t ≫ D.closed.restrict.tp = D.idIntro.Id a' b' ha' hb'}}
    (eT : T = T') (ea : a = a') (eb : b = b') (er : r.val = r'.val) :
    (D.pathTerms a b ha hb r).val = (D.pathTerms a' b' ha' hb' r').val := by
  cases eT
  cases ea
  cases eb
  rw [show r = r' from Subtype.ext er]

theorem readSection_subst (t : M.Tm (M.sectionCode A m))
    (t' : M.Tm (M.sectionCode (σ ≫ A) m')) (ht : t'.val = σ ≫ t.val) :
    (M.readSection _ _ t').homotopy.h ≫ M.wk A σ =
      M.wk A σ ▷ Δ[1] ≫ (M.readSection _ _ t).homotopy.h := by
  apply (M.square A).hom_ext
  · rw [Category.assoc, M.wk_x, M.readSection_x, Category.assoc, M.readSection_x]
    let r := M.bodies A (M.sectionBody A m) t
    refine Eq.trans ?_ (M.D.pathTerms_subst (M.sectionValue A m) (M.U.var A)
      (M.sectionValue_tp A m) (M.U.var_tp A) (M.U.substWk σ A) r.val r.property)
    unfold sectionPaths
    apply pathTerms_congr
    · rw [substWk_disp_assoc]
    · exact M.sectionValue_subst A m σ m' hm
    · exact (M.U.substWk_var σ A _ rfl).symm
    · exact M.bodies_subst A σ _ _ (M.sectionBody_subst A m σ m' hm) t t' ht
  · rw [Category.assoc, M.wk_p, ← Category.assoc, (M.readSection _ _ t').over,
      Category.assoc, Category.assoc, (M.readSection _ _ t).over, whiskerRight_fst_assoc, M.wk_p]

end Substitution

section Reflexivity
variable (hm : m.val = 𝟙 (M.X A))
include hm

theorem sectionValue_id : M.sectionValue A m = M.U.var A := by
  apply ObjectProperty.hom_ext
  change m.val ≫ M.x A = M.x A
  rw [hm, Category.id_comp]

/-- For `m` equal to the identity, the term `λ a. refl a` of the section law
`Π a, Id(m a, a)`. -/
def sectionRefl : M.Tm (M.sectionCode A m) :=
  (M.bodies A (M.sectionBody A m)).symm
    ⟨M.D.idIntro.refl (M.U.var A) (M.U.var_tp A), by
      simp only [M.D.idIntro.refl_tp, sectionBody, M.sectionValue_id A m hm]⟩

theorem readSection_refl :
    (M.readSection A m (M.sectionRefl A m hm)).homotopy.h = fst (M.X A) Δ[1] := by
  apply (M.square A).hom_ext
  · rw [readSection_x]
    refine Eq.trans ?_ (M.D.pathTerms_refl (M.U.var A) (M.U.var_tp A))
    unfold sectionPaths
    apply pathTerms_congr
    · rfl
    · exact M.sectionValue_id A m hm
    · rfl
    · simp only [sectionRefl, Equiv.apply_symm_apply]
  · exact (M.readSection _ _ _).over

end Reflexivity
end SimplicialHoTT.Operations
