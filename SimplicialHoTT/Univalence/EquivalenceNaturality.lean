/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.EquivalenceCode
import SimplicialHoTT.Univalence.WitnessComparison

/-!
# Substitution for the interpretation of equivalences

The interpreted type of equivalences between two types, with its decoding as maps of context
extensions with bi-inverse data (`Operations.readEquiv`), forms an `Interpretation`: its decoding
is natural in all maps of Kan contexts (`Operations.interpretation`). The proof first extracts
the five terms from the four nested dependent sums: the function, the two inverses and the two
section laws. Substitution of these terms induces the three squares for maps of context
extensions and the two squares for their homotopies.

## Main definitions

* `Operations.interpretation`: the interpreted type of equivalences, with its naturality.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Operations
universe v

variable (M : Operations.{v}) {Γ Δ : Kan.{v}}

/-- Peel off one binder. The induction hypothesis concerns the fields
remaining over the chosen first component. -/
private theorem componentStep {P : Kan.{v}ᵒᵖ ⥤ Type v}
    (A : Family M.U P) (B : Family M.U A.Tm) (σ : Δ ⟶ Γ)
    (p : P.obj (op Γ)) (t : (A.sigma B M.sigma).Term p)
    {R : Type v} (read : (q : A.Tm.obj (op Δ)) → B.Term q → R) (r : R)
    (h : let d := A.sigmaEquiv B M.sigma p t
         read (A.Tm.map σ.op ⟨p, d.1⟩) (B.reindex σ (p := ⟨p, d.1⟩) d.2) = r) :
    let e := A.sigmaEquiv B M.sigma (P.map σ.op p) ((A.sigma B M.sigma).reindex σ t)
    (e.1.val, read ⟨P.map σ.op p, e.1⟩ e.2) =
      (σ ≫ (A.sigmaEquiv B M.sigma p t).1.val, r) := by
  have he := congrArg (fun e => (e.1.val, read ⟨P.map σ.op p, e.1⟩ e.2))
    (A.sigmaEquiv_reindex B M.sigma σ p t)
  exact he.trans (Prod.ext rfl h)

private def lawTerms (p : M.inverse₂.Tm.obj (op Γ)) (t : M.laws.Term p) :=
  let w := M.leftLaw.sigmaEquiv (M.rightLaw.pull M.leftLaw.proj) M.sigma p t
  (w.1.val, w.2.val)

private def lastInverseTerms (p : M.inverse₁.Tm.obj (op Γ)) (t : M.secondInverse.Term p) :=
  let z := M.inverse₂.sigmaEquiv M.laws M.sigma p t
  (z.1.val, M.lawTerms ⟨p, z.1⟩ z.2)

private def inverseTerms (p : M.forward.Tm.obj (op Γ)) (t : M.isEquiv.Term p) :=
  let e := M.inverse₁.sigmaEquiv M.secondInverse M.sigma p t
  (e.1.val, M.lastInverseTerms ⟨p, e.1⟩ e.2)

/-- The five underlying maps into the term object, before decoding. -/
private def components (p : M.pairs.obj (op Γ)) (t : M.equivFamily.Term p) :=
  let d := M.forward.sigmaEquiv M.isEquiv M.sigma p t
  (d.1.val, M.inverseTerms ⟨p, d.1⟩ d.2)

private theorem components_subst (p : M.pairs.obj (op Γ)) (σ : Δ ⟶ Γ)
    (t : M.equivFamily.Term p) :
    M.components (M.pairs.map σ.op p) (M.equivFamily.reindex σ t) =
      let z := M.components p t
      (σ ≫ z.1, σ ≫ z.2.1, σ ≫ z.2.2.1, σ ≫ z.2.2.2.1, σ ≫ z.2.2.2.2) := by
  let d := M.forward.sigmaEquiv M.isEquiv M.sigma p t
  let e := M.inverse₁.sigmaEquiv M.secondInverse M.sigma ⟨p, d.1⟩ d.2
  let z := M.inverse₂.sigmaEquiv M.laws M.sigma ⟨⟨p, d.1⟩, e.1⟩ e.2
  refine M.componentStep M.forward M.isEquiv σ p t M.inverseTerms _ ?_
  refine M.componentStep M.inverse₁ M.secondInverse σ ⟨p, d.1⟩ d.2 M.lastInverseTerms _ ?_
  refine M.componentStep M.inverse₂ M.laws σ ⟨⟨p, d.1⟩, e.1⟩ e.2 M.lawTerms _ ?_
  exact congrArg (fun w => (w.1.val, w.2.val))
    (M.leftLaw.sigmaEquiv_reindex (M.rightLaw.pull M.leftLaw.proj) M.sigma σ
      ⟨⟨⟨p, d.1⟩, e.1⟩, z.1⟩ z.2)

/-- The interpreted equivalence type, with its full naturality over all
maps of Kan contexts. -/
def interpretation : Interpretation M where
  code := M.equivCode
  subst := M.equivCode_subst
  decode := M.readEquiv
  natural {Γ Δ} A B σ t t' ht := by
    have et : t' = M.equivFamily.reindex σ (p := (A, B)) t := Subtype.ext ht
    have k := (congrArg (M.components (M.pairs.map σ.op (A, B))) et).trans
      (M.components_subst (A, B) σ t)
    let d := M.split A B t
    let d' := M.split (σ ≫ A) (σ ≫ B) t'
    let w := M.unpack A B d.1 d.2
    let w' := M.unpack (σ ≫ A) (σ ≫ B) d'.1 d'.2
    have hf : d'.1.val = σ ≫ d.1.val := congrArg Prod.fst k
    have hg : w'.1.val = σ ≫ w.1.val := congrArg (fun z => z.2.1) k
    have hh : w'.2.1.val = σ ≫ w.2.1.val := congrArg (fun z => z.2.2.1) k
    have hL : w'.2.2.1.val = σ ≫ w.2.2.1.val := congrArg (fun z => z.2.2.2.1) k
    have hR : w'.2.2.2.val = σ ≫ w.2.2.2.val := congrArg (fun z => z.2.2.2.2) k
    exact ⟨M.readMap_subst A B σ d.1 d'.1 hf,
      M.readMap_subst B A σ w.1 w'.1 hg,
      M.readMap_subst B A σ w.2.1 w'.2.1 hh,
      M.readSection_subst A _ σ _
        (M.composite_subst A B σ d.1 w.1 d'.1 w'.1 hf hg) w.2.2.1 w'.2.2.1 hL,
      M.readSection_subst B _ σ _
        (M.composite_subst B A σ w.2.1 d.1 w'.2.1 d'.1 hh hf) w.2.2.2 w'.2.2.2 hR⟩

end SimplicialHoTT.Operations
