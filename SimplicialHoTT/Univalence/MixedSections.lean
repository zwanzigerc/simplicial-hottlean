/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.MixedMaps
import SimplicialHoTT.Univalence.CardinalIdentity
import SimplicialHoTT.Univalence.SimplicialSections

/-!
# The same section interpretation at both levels

The two section equations of a mixed equivalence live at different levels.
Each is a self-map equation, so the existing interpretation of isSection
applies once at each cutoff, including its substitution proof.

`Classifier.ops` packages a classifier at an inaccessible cutoff as `Operations`, so that the
section law of `SimplicialSections` applies to it.

## Main definitions

* `Classifier.ops`: the operations of a classifier at an inaccessible cutoff.
* `Classifier.sectionCode`: the code of the section law `Π a, Id(m a, a)` at that cutoff.
* `Classifier.readSection`: its terms correspond to homotopies over `Γ` from `m` to the identity.

## Main results

* `Classifier.sectionCode_subst`: the section law commutes with substitution.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.Classifier
universe v
variable {κ : Cardinal.{v}} (D : Classifier κ) (hκ : κ.IsInaccessible)

/-- The operations of a classifier at an inaccessible cutoff `κ`: its display with the path type
`pathType`, Π- and Σ-types within the universe at `κ`, and path induction on codes by
`UniverseJ.standard`. -/
def ops : Operations.{v} where
  D := ⟨D.total, D.base, D.p, D.small.1, D.closed, D.pathType hκ⟩
  pi := D.pi D D hκ le_rfl le_rfl
  sigma := D.sigma D D hκ le_rfl le_rfl
  recursor := @UniverseJ.standard _ D.ambient D.small.1

variable {Γ Δ : Kan.{v}} (A : D.Ty Γ) (m : D.Map D A A)

/-- The value of the self-map `m` of `Γ.A` at the variable, as a map from `Γ.A` to the terms. -/
abbrev sectionValue : D.model.ext A ⟶ D.model.Tm := ObjectProperty.homMk (m.val ≫ D.x A)

/-- The code of the section law `Π a, Id(m a, a)` for a self-map `m` of `Γ.A` over `Γ`, in the
universe at `κ`. -/
abbrev sectionCode : D.Ty Γ := (D.ops hκ).sectionCode A m

/-- Terms of the section law `Π a, Id(m a, a)` correspond to homotopies over `Γ` from `m` to the
identity of `Γ.A`. -/
def readSection : D.Tm (D.sectionCode hκ A m) ≃
    SliceHomotopy (D.pairMap A) (D.pairMap A) m.val (𝟙 (D.X A)) :=
  (D.ops hκ).readSection A m

theorem sectionCode_subst (σ : Δ ⟶ Γ) (m' : D.Map D (σ ≫ A) (σ ≫ A))
    (hm : m'.val ≫ D.wk A σ = D.wk A σ ≫ m.val) :
    D.sectionCode hκ (σ ≫ A) m' = σ ≫ D.sectionCode hκ A m :=
  (D.ops hκ).sectionCode_subst A m σ m' hm

end SimplicialHoTT.Classifier
