/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Simplicial.PathTypes.SimplicialIdentity

/-!
# What identity terms mean on Kan contexts

A `PathDisplay` is a Kan fibration `p : E ⟶ B` between Kan complexes whose context extensions of
Kan complexes are Kan, with HoTTLean path types for the cylinder `X ⊗ Δ[1]`. Its identity types on
Kan contexts are those of the path types (`PathDisplay.idIntro`). The type of identity terms over
Γ is equivalent to the type of vertical simplicial homotopies with the prescribed endpoints
(`PathDisplay.pathTerms`); reflexivity corresponds to the constant homotopy, and the equivalence
commutes with substitution. The latter calculation is in the ambient category, since Γ × Δ[1] can
fail to be Kan. The display of a `Presentation` is a `PathDisplay` (`Presentation.display`), and
the results are restated for it.

## Main definitions

* `displayOf`: the universe in simplicial sets given by a single map.
* `PathDisplay`: a Kan fibration between Kan complexes with path types.
* `PathDisplay.pathTerms`, `Presentation.pathTerms`: identity terms as vertical homotopies.

## Main results

* `PathDisplay.pathTerms_refl`, `Presentation.pathTerms_refl`: reflexivity decodes to the constant
  homotopy.
* `PathDisplay.pathTerms_subst`, `Presentation.pathTerms_subst`: decoding commutes with
  substitution.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet SimplicialHoTT.ClanPresentation
open scoped Simplicial SSet.modelCategoryQuillen

section
universe v
open HomotopicalAlgebra Model Model.UnstructuredUniverse
namespace SimplicialHoTT

/-- The universe in simplicial sets with codes `B`, terms `E` and display `p`: the ingredients used
by the interpretation of equivalences, independent of a cardinal cutoff. Context extensions use the
ambient pullback. -/
def displayOf {E B : SSet.{v}} (p : E ⟶ B) : UnstructuredUniverse SSet.{v} where
  Ty := B
  Tm := E
  tp := p
  ext A := Limits.pullback p A
  var A := Limits.pullback.fst p A
  disp A := Limits.pullback.snd p A
  disp_pullback A := IsPullback.of_hasPullback p A

/-- A display with path types: a Kan fibration between Kan complexes whose context extensions of
Kan complexes are Kan, with HoTTLean path types for the cylinder `X ⊗ Δ[1]`. -/
structure PathDisplay where
  /-- The object of terms. -/
  E : SSet.{v}
  /-- The object of codes. -/
  B : SSet.{v}
  /-- The display, sending a term to its code. -/
  p : E ⟶ B
  /-- The display is a Kan fibration. -/
  fib : Fibration p
  /-- The terms and codes are Kan complexes, and so are the context extensions of Kan
  complexes. -/
  closed : (displayOf p).Closed fibrantContexts
  /-- Path types for the universe `displayOf p` and the cylinder `X ⊗ Δ[1]`. -/
  pathType : PathType cylinder (displayOf p)

namespace PathDisplay
/-- The universe of the display on arbitrary simplicial contexts, `displayOf D.p`. -/
abbrev ambient (D : PathDisplay.{v}) := displayOf D.p

/-- Identity types and reflexivity on Kan contexts: the restriction of those of the path type
`D.pathType`. -/
def idIntro (D : PathDisplay.{v}) : PolymorphicIdIntro D.closed.restrict D.closed.restrict :=
  D.closed.introOn D.pathType.polymorphicIdIntro

variable (D : PathDisplay.{v}) {Γ Δ : Kan.{v}}
  {A : Γ ⟶ D.closed.restrict.Ty} (a b : Γ ⟶ D.closed.restrict.Tm)
  (ha : a ≫ D.closed.restrict.tp = A) (hb : b ≫ D.closed.restrict.tp = A)

/-- Terms of the identity type of `a` and `b` over a Kan context `Γ` are equivalent to vertical
homotopies `Γ ⊗ Δ[1] ⟶ E` over `A` from `a` to `b`. Decode and encode terms over an actual Kan
context using the ambient path type. -/
def pathTerms :
    {t : Γ ⟶ D.closed.restrict.Tm // t ≫ D.closed.restrict.tp = D.idIntro.Id a b ha hb} ≃
    {H : Γ.obj ⊗ Δ[1] ⟶ D.ambient.Tm //
      H ≫ D.p = fst Γ.obj Δ[1] ≫ A.hom ∧ ι₀ ≫ H = a.hom ∧ ι₁ ≫ H = b.hom} := by
  have h₀ : a.hom ≫ D.p = A.hom := congrArg (fun k => k.hom) ha
  have h₁ : b.hom ≫ D.p = A.hom := congrArg (fun k => k.hom) hb
  refine {
    toFun := fun t =>
      let ht : t.val.hom ≫ D.p = D.pathType.Path a.hom b.hom h₀ h₁ :=
        congrArg (fun k => k.hom) t.property
      ⟨D.pathType.unpath a.hom b.hom h₀ h₁ t.val.hom ht,
        D.pathType.unpath_tp _ _ _ _ _ ht, D.pathType.δ0_unpath _ _ _ _ _ ht,
        D.pathType.δ1_unpath _ _ _ _ _ ht⟩
    invFun := fun H =>
      ⟨ObjectProperty.homMk (D.pathType.path (A := A.hom) H.val H.property.1),
        ObjectProperty.hom_ext _ (D.pathType.path_tp (A := A.hom) a.hom b.hom H.val
          H.property.1 H.property.2.1 H.property.2.2)⟩
    left_inv := fun t => Subtype.ext (ObjectProperty.hom_ext _
      (D.pathType.path_unpath a.hom b.hom h₀ h₁ t.val.hom (congrArg (fun k => k.hom) t.property)))
    right_inv := fun H => Subtype.ext (D.pathType.unpath_path (A := A.hom) a.hom b.hom H.val
      H.property.1 H.property.2.1 H.property.2.2) }

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- Reflexivity at `a` decodes to the constant homotopy at `a`. -/
theorem pathTerms_refl :
    (D.pathTerms a a ha ha ⟨D.idIntro.refl a ha, D.idIntro.refl_tp a ha⟩).val =
      fst Γ.obj Δ[1] ≫ a.hom :=
  D.pathType.unpath_path (A := A.hom) a.hom a.hom (cylinder.π.app Γ.obj ≫ a.hom)
    (by rw
        [Category.assoc, show a.hom ≫ (displayOf D.p).tp = A.hom from congrArg (fun k => k.hom) ha])
    (by simp) (by simp)

/-- Decoding commutes with substitution: the homotopy of a substituted term is the reindexed
homotopy. -/
theorem pathTerms_subst (σ : Δ ⟶ Γ) (t : Γ ⟶ D.closed.restrict.Tm)
    (ht : t ≫ D.closed.restrict.tp = D.idIntro.Id a b ha hb) :
    (D.pathTerms (A := σ ≫ A) (σ ≫ a) (σ ≫ b) (by simp [ha]) (by simp [hb])
      ⟨σ ≫ t, by rw [Category.assoc, ht, D.idIntro.Id_comp σ a b ha hb]⟩).val =
    σ.hom ▷ Δ[1] ≫ (D.pathTerms a b ha hb ⟨t, ht⟩).val :=
  D.pathType.unpath_comp σ.hom a.hom b.hom (congrArg (fun k => k.hom) ha)
    (congrArg (fun k => k.hom) hb) t.hom (congrArg (fun k => k.hom) ht)

end PathDisplay

/-- The display of a presentation, with its universal family and the path type
`Presentation.pathType`, as a `PathDisplay`. -/
def Presentation.display (D : Presentation.{v}) : PathDisplay.{v + 1} :=
  ⟨_, _, D.ambient.tp, D.small_tp.1, D.closed, D.pathType⟩

end SimplicialHoTT

end

namespace SimplicialHoTT.Presentation
universe v
variable (D : Presentation.{v}) {Γ Δ : Kan.{v + 1}}
  {A : Γ ⟶ D.closed.restrict.Ty} (a b : Γ ⟶ D.closed.restrict.Tm)
  (ha : a ≫ D.closed.restrict.tp = A) (hb : b ≫ D.closed.restrict.tp = A)

/-- Terms of the identity type of `a` and `b` over a Kan context `Γ` are equivalent to vertical
homotopies over `A` from `a` to `b`. Decode and encode terms over an actual Kan context using the
ambient path type. -/
def pathTerms :
    {t : Γ ⟶ D.closed.restrict.Tm // t ≫ D.closed.restrict.tp = D.idIntro.Id a b ha hb} ≃
    {H : Γ.obj ⊗ Δ[1] ⟶ D.ambient.Tm //
      H ≫ D.ambient.tp = fst Γ.obj Δ[1] ≫ A.hom ∧ ι₀ ≫ H = a.hom ∧ ι₁ ≫ H = b.hom} :=
  D.display.pathTerms a b ha hb

/-- Reflexivity at `a` decodes to the constant homotopy at `a`. -/
theorem pathTerms_refl :
    (D.pathTerms a a ha ha ⟨D.idIntro.refl a ha, D.idIntro.refl_tp a ha⟩).val =
      fst Γ.obj Δ[1] ≫ a.hom :=
  D.display.pathTerms_refl a ha

/-- Decoding commutes with substitution: the homotopy of a substituted term is the reindexed
homotopy. -/
theorem pathTerms_subst (σ : Δ ⟶ Γ) (t : Γ ⟶ D.closed.restrict.Tm)
    (ht : t ≫ D.closed.restrict.tp = D.idIntro.Id a b ha hb) :
    (D.pathTerms (A := σ ≫ A) (σ ≫ a) (σ ≫ b) (by simp [ha]) (by simp [hb])
      ⟨σ ≫ t, by rw [Category.assoc, ht, D.idIntro.Id_comp σ a b ha hb]⟩).val =
    σ.hom ▷ Δ[1] ≫ (D.pathTerms a b ha hb ⟨t, ht⟩).val :=
  D.display.pathTerms_subst a b ha hb σ t ht

end SimplicialHoTT.Presentation
