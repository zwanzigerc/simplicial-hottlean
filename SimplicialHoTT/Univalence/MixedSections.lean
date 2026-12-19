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
applies once at each level, including its substitution proof.

A Kan level with Π- and Σ-types into itself has `Operations` (`KanLevel.ops`), so that the
section law of `SimplicialSections` applies to it. A classifier at an inaccessible cutoff is such
a level (`Classifier.toKanLevel`, `Classifier.kanFormers`), and `Classifier.ops` packages it as
`Operations`.

## Main definitions

* `KanLevel.sectionCode`: the code of the section law `Π a, Id(m a, a)` at a level.
* `KanLevel.readSection`: its terms correspond to homotopies over `Γ` from `m` to the identity.
* `Classifier.ops`: the operations of a classifier at an inaccessible cutoff.
* `Classifier.sectionCode`, `Classifier.readSection`: the same at that cutoff.

## Main results

* `KanLevel.sectionCode_subst`: the section law commutes with substitution.
* `Classifier.sectionCode_subst`: the same for classifiers.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace FibrantDisplay
variable (D : FibrantDisplay.{v}) {Γ : Kan.{v}} (A : D.Ty Γ) (m : D.Map D A A)

/-- The value of the self-map `m` of `Γ.A` at the variable, as a map from `Γ.A` to the terms. -/
abbrev sectionValue : D.model.ext A ⟶ D.model.Tm := ObjectProperty.homMk (m.val ≫ D.x A)

end FibrantDisplay

namespace KanLevel
variable (D : KanLevel.{v}) (hκ : KanFormers D D D) {Γ Δ : Kan.{v}} (A : D.Ty Γ)
  (m : D.Map D A A)

/-- The code of the section law `Π a, Id(m a, a)` for a self-map `m` of `Γ.A` over `Γ`, in the
universe of `D`, with the Π- and Σ-types `hκ` of `D` into itself. -/
abbrev sectionCode : D.Ty Γ := (D.ops hκ).sectionCode A m

/-- Terms of the section law `Π a, Id(m a, a)` correspond to homotopies over `Γ` from `m` to the
identity of `Γ.A`. -/
def readSection : D.Tm (D.sectionCode hκ A m) ≃
    SliceHomotopy (D.pairMap A) (D.pairMap A) m.val (𝟙 (D.X A)) :=
  (D.ops hκ).readSection A m

/-- The section law commutes with substitution. -/
theorem sectionCode_subst (σ : Δ ⟶ Γ) (m' : D.Map D (σ ≫ A) (σ ≫ A))
    (hm : m'.val ≫ D.wk A σ = D.wk A σ ≫ m.val) :
    D.sectionCode hκ (σ ≫ A) m' = σ ≫ D.sectionCode hκ A m :=
  (D.ops hκ).sectionCode_subst A m σ m' hm

end KanLevel

namespace Classifier
variable {κ : Cardinal.{v}} (D : Classifier κ) (hκ : κ.IsInaccessible)

/-- The operations of a classifier at an inaccessible cutoff `κ`: its display with the path type
`pathType`, Π- and Σ-types within the universe at `κ`, and path induction on codes by
`UniverseJ.standard`. -/
def ops : Operations.{v} :=
  (D.toKanLevel hκ).ops (D.kanFormers D D hκ le_rfl le_rfl)

variable {Γ Δ : Kan.{v}} (A : D.Ty Γ) (m : D.Map D A A)

/-- The value of the self-map `m` of `Γ.A` at the variable, as a map from `Γ.A` to the terms. -/
abbrev sectionValue : D.model.ext A ⟶ D.model.Tm := D.toFibrantDisplay.sectionValue A m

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

end Classifier

end SimplicialHoTT
