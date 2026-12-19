/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.CodeRec
import SimplicialHoTT.Univalence.SimplicialFunctions

/-!
# Transport as a term of the interpreted function type

The function term over the context of paths is obtained from the first
path induction in HoTTLean's `test/hott0.lean`. Pulling it back to the diagonal gives
the identity function as an equality of terms.

For a universe `V` with path induction on its codes, `UniverseJ.codeTransport` sends an element
over the source of a path of codes to an element over its target. It is obtained by path
induction with the type at the target of the path as motive, and it is the identity on constant
paths. For `Operations`, `transportTerm` is this map as a term of the function type `src → tgt`
over the context `pathCtx` of paths of codes, and its restriction along the constant paths `diag`
is the identity function `identityTerm`.

## Main definitions

* `UniverseJ.transported`, `UniverseJ.codeTransport`: transport along paths of codes.
* `Operations.pathCtx`: the context of paths of codes, with the codes `src` and `tgt` of the
  endpoints and the constant paths `diag`.
* `Operations.transportTerm`: transport as a term of the function type `src → tgt`.
* `Operations.identityTerm`: the identity function of a type, as a term.

## Main results

* `UniverseJ.codeTransport_refl`: transport along constant paths is the identity.
* `Operations.transportTerm_refl`: restricted to constant paths, the transport term is the identity
  term.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

universe v

namespace SimplicialHoTT.UniverseJ

variable (V : Model.UnstructuredUniverse SSet.{v}) (R : Recursor V.Ty V)

private lemma startType :
    pullback.fst V.tp (p₀ V.Ty) ≫ V.tp =
      pullback.snd V.tp (p₀ V.Ty) ≫ p₀ V.Ty ≫ refl V.Ty ≫ p₁ V.Ty := by
  rw [refl_p₁, Category.comp_id, pullback.condition]

/-- The first heterogeneous identity elimination has the type at the
target as motive and the given source element as its reflexivity datum. -/
def transported : X V.tp ⟶ V.Tm :=
  R.run (p₁ V.Ty) (pullback.snd V.tp (p₀ V.Ty))
    (pullback.fst V.tp (p₀ V.Ty)) (startType V)

@[reassoc]
theorem transported_tp :
    transported V R ≫ V.tp = pullback.snd V.tp (p₀ V.Ty) ≫ p₁ V.Ty :=
  R.tp _ _ _ (startType V)

@[reassoc]
theorem transported_refl : reflX V.tp ≫ transported V R = 𝟙 V.Tm :=
  (R.on_refl _ _ _ (startType V) (reflX V.tp) V.tp
    (reflX_snd V.tp)).trans (reflX_fst V.tp)

/-- The map of context extensions induced by the transported term. -/
def codeTransport : X V.tp ⟶ Y V.tp :=
  pullback.lift (transported V R) (pullback.snd V.tp (p₀ V.Ty)) (transported_tp V R)

@[reassoc (attr := simp)]
theorem codeTransport_fst :
    codeTransport V R ≫ pullback.fst V.tp (p₁ V.Ty) = transported V R :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem codeTransport_over :
    codeTransport V R ≫ pullback.snd V.tp (p₁ V.Ty) = pullback.snd V.tp (p₀ V.Ty) :=
  pullback.lift_snd ..

@[reassoc (attr := simp)]
theorem codeTransport_refl : reflX V.tp ≫ codeTransport V R = reflY V.tp := by
  apply pullback.hom_ext
  · rw [Category.assoc, codeTransport_fst, transported_refl, reflY_fst]
  · rw [Category.assoc, codeTransport_over, reflX_snd, reflY_snd]

end SimplicialHoTT.UniverseJ

namespace SimplicialHoTT.Operations

variable (M : Operations.{v}) {Γ Δ : Kan.{v}}

/-- Context of two codes together with a path between them. -/
def pathCtx : Kan.{v} :=
  letI : IsFibrant M.D.ambient.Ty := M.D.closed.types
  ⟨UniverseJ.P M.D.ambient.Ty, UniverseJ.fibrant_P _⟩

/-- The source of a path of codes, as a type over the context of paths. -/
def src : M.Ty M.pathCtx := ObjectProperty.homMk (UniverseJ.p₀ M.D.ambient.Ty)
/-- The target of a path of codes, as a type over the context of paths. -/
def tgt : M.Ty M.pathCtx := ObjectProperty.homMk (UniverseJ.p₁ M.D.ambient.Ty)

/-- The constant paths, as a map from the Kan complex of codes to the context of paths. -/
def diag : M.U.Ty ⟶ M.pathCtx := ObjectProperty.homMk (UniverseJ.refl M.D.ambient.Ty)

@[reassoc (attr := simp)]
theorem diag_src : M.diag ≫ M.src = 𝟙 M.U.Ty :=
  ObjectProperty.hom_ext _ (UniverseJ.refl_p₀ M.D.ambient.Ty)

@[reassoc (attr := simp)]
theorem diag_tgt : M.diag ≫ M.tgt = 𝟙 M.U.Ty :=
  ObjectProperty.hom_ext _ (UniverseJ.refl_p₁ M.D.ambient.Ty)

/-- The function that transports an element along the generic path of codes. -/
def transportTerm : M.Tm (M.arr M.src M.tgt) :=
  (M.readMap M.src M.tgt).symm
    ⟨UniverseJ.codeTransport M.D.ambient M.recursor, UniverseJ.codeTransport_over M.D.ambient
        M.recursor⟩

theorem read_transport :
    (M.readMap M.src M.tgt M.transportTerm).val =
      UniverseJ.codeTransport M.D.ambient M.recursor := by
  unfold transportTerm
  rw [Equiv.apply_symm_apply]

/-- The identity function of `A`: the term of `A → A` whose decoded map is the identity of
`Γ.A`. -/
def identityTerm (A : M.Ty Γ) : M.Tm (M.arr A A) :=
  (M.readMap A A).symm ⟨𝟙 _, Category.id_comp _⟩

theorem read_identity (A : M.Ty Γ) :
    (M.readMap A A (M.identityTerm A)).val = 𝟙 _ := by
  rw [identityTerm, Equiv.apply_symm_apply]

/-- Read a substituted function on elements using any map of the source
extensions with the indicated components. -/
theorem readMap_subst_x (A B : M.Ty Γ) (σ : Δ ⟶ Γ) (A' B' : M.Ty Δ)
    (hA : σ ≫ A = A') (hB : σ ≫ B = B') (i : M.X A' ⟶ M.X A)
    (ix : i ≫ M.x A = M.x A') (ip : i ≫ M.p A = M.p A' ≫ σ.hom)
    (t : M.Tm (M.arr A B)) (t' : M.Tm (M.arr A' B')) (ht : t'.val = σ ≫ t.val) :
    (M.readMap A' B' t').val ≫ M.x B' = i ≫ (M.readMap A B t).val ≫ M.x B := by
  subst A' B'
  have hi : i = M.wk A σ := (M.square A).hom_ext
    (ix.trans (M.wk_x A σ).symm) (ip.trans (M.wk_p A σ).symm)
  rw [hi, ← M.wk_x B σ, ← Category.assoc, M.readMap_subst A B σ t t' ht, Category.assoc]

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- Transport along reflexivity computes strictly to the identity term. -/
theorem transportTerm_refl :
    M.diag ≫ M.transportTerm.val = (M.identityTerm (𝟙 M.U.Ty)).val := by
  let C : M.Ty M.U.Ty := 𝟙 M.U.Ty
  let t : M.Tm (M.arr C C) := ⟨M.diag ≫ M.transportTerm.val, by
    rw [Category.assoc, M.transportTerm.property, ← M.arr_subst, M.diag_src, M.diag_tgt]⟩
  suffices ht : t = M.identityTerm C from congrArg Subtype.val ht
  apply (M.readMap C C).injective
  apply Subtype.ext
  apply (M.square C).hom_ext
  · let i : M.X C ⟶ M.X M.src := M.x C ≫ UniverseJ.reflX M.D.ambient.tp
    have ix : i ≫ M.x M.src = M.x C := by
      change (M.x C ≫ UniverseJ.reflX _) ≫ pullback.fst M.D.ambient.tp
        (UniverseJ.p₀ M.D.ambient.Ty) = _
      rw [Category.assoc, UniverseJ.reflX_fst, Category.comp_id]
    have ip : i ≫ M.p M.src = M.p C ≫ M.diag.hom := by
      change (M.x C ≫ UniverseJ.reflX _) ≫ pullback.snd M.D.ambient.tp
        (UniverseJ.p₀ M.D.ambient.Ty) = M.p C ≫ UniverseJ.refl M.D.ambient.Ty
      rw [Category.assoc, UniverseJ.reflX_snd, ← Category.assoc, (M.square C).w]
      rfl
    rw [M.readMap_subst_x M.src M.tgt M.diag C C M.diag_src M.diag_tgt
      i ix ip M.transportTerm t rfl, M.read_identity, Category.id_comp, M.read_transport]
    change (M.x C ≫ UniverseJ.reflX _) ≫ UniverseJ.codeTransport M.D.ambient M.recursor ≫
      pullback.fst M.D.ambient.tp (UniverseJ.p₁ M.D.ambient.Ty) = M.x C
    rw [Category.assoc, UniverseJ.codeTransport_refl_assoc, UniverseJ.reflY_fst]
    exact Category.comp_id _
  · exact (M.readMap C C t).property.trans (M.readMap C C (M.identityTerm C)).property.symm

end SimplicialHoTT.Operations
