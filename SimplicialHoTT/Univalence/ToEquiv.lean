/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.IdentityEquivalence
import SimplicialHoTT.Univalence.EquivalenceNaturality

/-!
# `Identity.toEquiv₀₀`

The motive of the second recursion is `isEquiv₀₀` applied to the function
obtained by the first recursion. Pair these terms only after both eliminations.

This module interprets HoTTLean's `Identity.toEquiv₀₀` over the context of paths of codes. The
first path induction gives the transport function `transportTerm` (`JTransport`); the second, with
`identityProof` as its case for reflexivity, gives `transportProof`. Their pair `toEquivTerm` is,
on constant paths, the pair `identityPair` of the identity function and `identityProof`.

For a witness object `W` of the display (`WitnessObject`), `toEquiv'` is the map from paths of
codes to `W` that represents `toEquivTerm` over the pair of endpoints. It restricts on constant
paths to the reflexivity of `W`. For the witness object of a `WitnessSemantics` it is `toEquiv`,
which lies over the pair of endpoints and decodes to the transport map with the bi-inverse data
read from `transportProof`.

## Main definitions

* `Operations.transportProof`: the interpretation of `isEquiv₀₀_transport₀`.
* `Operations.toEquivTerm`: the interpreted pair in the body of `Identity.toEquiv₀₀`.
* `Operations.codePaths`: the path object of the codes.
* `Operations.toEquiv'`: the map from paths of codes to a witness object `W` that represents
  `toEquivTerm`.
* `Operations.toEquiv`: `toEquiv'` for the witness object of a `WitnessSemantics`.

## Main results

* `Operations.toEquivTerm_refl`: on constant paths, `toEquivTerm` is `identityPair`.
* `Operations.toEquiv'_refl`, `Operations.toEquiv_refl`: on constant paths, `toEquiv'` is the
  reflexivity of `W`, including both constant homotopies.
* `Operations.toEquiv_decode`: `toEquiv` decodes to precisely the two terms produced by J.
-/

noncomputable section
open CategoryTheory Limits Opposite HomotopicalAlgebra SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v
variable (M : Operations.{v})

/-- The motive of the second path induction: the interpreted `isEquiv₀₀` of the transport
function, over the context of paths of codes. -/
abbrev transportMotive := M.isEquivCode M.src M.tgt M.transportTerm

private lemma parameters_refl :
    M.forward.Tm.map M.diag.op ⟨(M.src, M.tgt), M.transportTerm⟩ =
      ⟨(𝟙 M.U.Ty, 𝟙 M.U.Ty), M.identityTerm (𝟙 M.U.Ty)⟩ :=
  M.forward.total_ext (Prod.ext M.diag_src M.diag_tgt) M.transportTerm_refl

lemma transportMotive_refl :
    M.diag ≫ M.transportMotive =
      M.isEquivCode (𝟙 M.U.Ty) (𝟙 M.U.Ty) (M.identityTerm (𝟙 M.U.Ty)) := by
  exact (M.isEquiv.naturality M.diag ⟨(M.src, M.tgt), M.transportTerm⟩).symm.trans
    (congrArg M.isEquiv.code M.parameters_refl)

private lemma branch_tp :
    (M.identityProof (𝟙 M.U.Ty)).val.hom ≫ M.D.ambient.tp =
      UniverseJ.refl M.D.ambient.Ty ≫ M.transportMotive.hom :=
  congrArg (fun t => t.hom)
    ((M.identityProof (𝟙 M.U.Ty)).property.trans M.transportMotive_refl.symm)

private def start := UniverseJ.p₀ M.D.ambient.Ty ≫ (M.identityProof (𝟙 M.U.Ty)).val.hom

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
private lemma start_tp :
    M.start ≫ M.D.ambient.tp =
      𝟙 _ ≫ UniverseJ.p₀ M.D.ambient.Ty ≫ UniverseJ.refl M.D.ambient.Ty ≫
        M.transportMotive.hom := by
  rw [start, Category.assoc, M.branch_tp, Category.id_comp]

/-- The interpretation of `isEquiv₀₀_transport₀`. -/
def transportProof : M.Tm M.transportMotive :=
  ⟨ObjectProperty.homMk (M.recursor.run M.transportMotive.hom
    (𝟙 _) M.start M.start_tp), ObjectProperty.hom_ext _
      ((M.recursor.tp _ _ _ M.start_tp).trans (Category.id_comp _))⟩

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
theorem transportProof_refl :
    M.diag ≫ M.transportProof.val = (M.identityProof (𝟙 M.U.Ty)).val := by
  apply ObjectProperty.hom_ext
  refine (M.recursor.on_refl _ _ _ M.start_tp
    (UniverseJ.refl M.D.ambient.Ty) (𝟙 _) (by simp)).trans ?_
  rw [start, UniverseJ.refl_p₀_assoc]

/-- The interpreted pair in the body of `Identity.toEquiv₀₀`. -/
def toEquivTerm : M.Tm (M.equivCode M.src M.tgt) :=
  (M.split M.src M.tgt).symm ⟨M.transportTerm, M.transportProof⟩

private lemma pair_subst {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ)
    {u : M.pairs.obj (op Γ)} {v : M.pairs.obj (op Δ)} (hu : M.pairs.map σ.op u = v)
    (f : M.forward.Term u) (g : M.forward.Term v)
    (t : M.isEquiv.Term ⟨u, f⟩) (t' : M.isEquiv.Term ⟨v, g⟩)
    (hf : σ ≫ f.val = g.val) (ht : σ ≫ t.val = t'.val) :
    σ ≫ ((M.forward.sigmaEquiv M.isEquiv M.sigma u).symm ⟨f, t⟩).val =
      ((M.forward.sigmaEquiv M.isEquiv M.sigma v).symm ⟨g, t'⟩).val := by
  subst v
  let r := (M.forward.sigmaEquiv M.isEquiv M.sigma u).symm ⟨f, t⟩
  suffices h : M.equivFamily.reindex σ (p := u) r =
      (M.forward.sigmaEquiv M.isEquiv M.sigma _).symm ⟨g, t'⟩ from congrArg Subtype.val h
  apply (M.forward.sigmaEquiv M.isEquiv M.sigma _).injective
  refine (M.forward.sigmaEquiv_reindex M.isEquiv M.sigma σ u r).trans ?_
  rw [Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]
  exact M.forward.fibre_ext M.isEquiv _ hf ht

theorem toEquivTerm_refl :
    M.diag ≫ M.toEquivTerm.val = (M.identityPair (𝟙 M.U.Ty)).val :=
  M.pair_subst M.diag (u := (M.src, M.tgt)) (v := (𝟙 _, 𝟙 _))
    (Prod.ext M.diag_src M.diag_tgt) M.transportTerm (M.identityTerm _)
    M.transportProof (M.identityProof _) M.transportTerm_refl M.transportProof_refl

/-- The path object `UniverseJ.pathObject` of the Kan complex of codes. -/
abbrev codePaths : PathObject M.D.ambient.Ty :=
  letI : IsFibrant M.D.ambient.Ty := M.D.closed.types
  UniverseJ.pathObject M.D.ambient.Ty

theorem codePaths_good : M.codePaths.IsGood :=
  letI : IsFibrant M.D.ambient.Ty := M.D.closed.types
  (UniverseJ.pathObject_veryGood M.D.ambient.Ty).toIsGood

section WitnessObject

variable (W : WitnessObject M.D.ambient.tp)

/-- The map from paths of codes to the witness object `W` that represents the interpreted pair
`toEquivTerm` over the pair of endpoints (`Interpretation.compare'`). -/
def toEquiv' : M.codePaths.P ⟶ W.W :=
  (M.interpretation.compare' W M.src M.tgt M.toEquivTerm).val

private lemma compare'_at {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ)
    (A B : M.Ty Γ) (A' B' : M.Ty Δ) (ha : σ ≫ A = A') (hb : σ ≫ B = B')
    (t : M.Tm (M.equivCode A B)) (t' : M.Tm (M.equivCode A' B'))
    (ht : σ ≫ t.val = t'.val) :
    σ.hom ≫ (M.interpretation.compare' W A B t).val =
      (M.interpretation.compare' W A' B' t').val := by
  subst A' B'
  exact (M.interpretation.compare'_natural W A B σ t t' ht.symm).symm

/-- Equality with the original identity witness, including both constant homotopies. -/
theorem toEquiv'_refl : M.codePaths.ι ≫ M.toEquiv' W = W.refl := by
  refine (M.compare'_at W M.diag M.src M.tgt _ _ M.diag_src M.diag_tgt
    M.toEquivTerm (M.identityPair _) M.toEquivTerm_refl).trans ?_
  exact (M.interpretation.compare'_refl W _ _ (M.read_identityPair _)).trans (Category.id_comp _)

end WitnessObject

variable (W : WitnessSemantics M.D.ambient.tp)

/-- The map from paths of codes to the witness object `W` that represents the interpreted pair
`toEquivTerm` over the pair of endpoints: `toEquiv'` for the witness object of `W`. -/
def toEquiv : M.codePaths.P ⟶ W.W :=
  M.toEquiv' W.toWitnessObject

theorem toEquiv_over : M.toEquiv W ≫ W.pair = M.codePaths.p :=
  (M.interpretation.compare W M.src M.tgt M.toEquivTerm).property

private lemma compare_at {Γ Δ : Kan.{v}} (σ : Δ ⟶ Γ)
    (A B : M.Ty Γ) (A' B' : M.Ty Δ) (ha : σ ≫ A = A') (hb : σ ≫ B = B')
    (t : M.Tm (M.equivCode A B)) (t' : M.Tm (M.equivCode A' B'))
    (ht : σ ≫ t.val = t'.val) :
    σ.hom ≫ (M.interpretation.compare W A B t).val =
      (M.interpretation.compare W A' B' t').val :=
  M.compare'_at W.toWitnessObject σ A B A' B' ha hb t t' ht

/-- Equality with the original identity witness, including both constant homotopies. -/
theorem toEquiv_refl : M.codePaths.ι ≫ M.toEquiv W = W.refl :=
  M.toEquiv'_refl W.toWitnessObject

/-- Evaluation of the comparison returns precisely the two terms produced by J. -/
theorem toEquiv_decode :
    W.decode (M.square M.src) (M.square M.tgt) ⟨M.toEquiv W, M.toEquiv_over W⟩ =
      ⟨(M.readMap _ _ M.transportTerm).val, M.readIsEquiv _ _ M.transportTerm M.transportProof⟩ :=
  (M.interpretation.compare_decode W M.src M.tgt M.toEquivTerm).trans
    (M.readEquiv_pair _ _ _ M.transportProof)

end SimplicialHoTT.Operations
