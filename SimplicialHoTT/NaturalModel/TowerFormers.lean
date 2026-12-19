/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.NaturalModel.UniverseTower

/-!
# Mixed-level operations and finite restrictions

Specify each operation for its input levels (`Tower.Formers`): Π- and Σ-types of a type of level
`i` and a family of level `j`, at level `max i j`, and identity types at each level `i` with a J
eliminator into every level `j`. The finite interfaces of HoTTLean, `UHomSeq.PiSeq`,
`UHomSeq.SigSeq` and `UHomSeq.IdSeq` on each prefix `Tower.truncate n`, are obtained by ignoring
the proofs of the upper bounds.

## Main definitions

* `Tower.Formers`: the type formers of a tower, for all input levels.
* `Tower.Formers.piSeq`, `Tower.Formers.sigSeq`, `Tower.Formers.idSeq`: their restrictions to a
  finite prefix.

## Main results

* `Tower.Formers.truncate_pi`, `Tower.Formers.truncate_sigma`, `Tower.Formers.truncate_idIntro`,
  `Tower.Formers.truncate_idElim`: the restrictions are the formers of the tower, by definition.
-/

noncomputable section
open CategoryTheory
namespace Model.UnstructuredUniverse.Tower

variable {C : Type*} [Category C] [ChosenTerminal C]

/-- Type formers on a tower, for all input levels: Π- and Σ-types of a type of level `i` and a
family of level `j`, at level `max i j`, and identity types at each level `i` with a J eliminator
into every level `j`. -/
structure Formers (s : Tower C) where
  /-- Π-types of a type of level `i` and a family of level `j`, at level `max i j`. -/
  pi (i j : ℕ) : PolymorphicPi (s.obj i) (s.obj j) (s.obj (max i j))
  /-- Σ-types of a type of level `i` and a family of level `j`, at level `max i j`. -/
  sigma (i j : ℕ) : PolymorphicSigma (s.obj i) (s.obj j) (s.obj (max i j))
  /-- Identity types of the terms of level `i`, at level `i`, with reflexivity. -/
  idIntro (i : ℕ) : PolymorphicIdIntro (s.obj i) (s.obj i)
  /-- The J eliminator for the identity types of level `i`, with motives of level `j`. -/
  idElim (i j : ℕ) : PolymorphicIdElim (idIntro i) (s.obj j)

namespace Formers
variable {s : Tower C} (F : Formers s)

/-- HoTTLean's Π-formers on the prefix `s.truncate n`: those of `F`, with the proofs of the upper
bounds ignored. -/
@[instance_reducible] def piSeq (n : ℕ) : UHomSeq.PiSeq (s.truncate n) where
  polyPi i j _ _ := F.pi i j

/-- HoTTLean's Σ-formers on the prefix `s.truncate n`: those of `F`, with the proofs of the upper
bounds ignored. -/
@[instance_reducible] def sigSeq (n : ℕ) : UHomSeq.SigSeq (s.truncate n) where
  polySig i j _ _ := F.sigma i j

/-- HoTTLean's identity types and J eliminators on the prefix `s.truncate n`: those of `F`, with
the proofs of the upper bounds ignored. -/
@[instance_reducible] def idSeq (n : ℕ) : UHomSeq.IdSeq (s.truncate n) where
  idIntro i _ := F.idIntro i
  idElim i j _ _ := F.idElim i j

variable {i j n : ℕ} (hi : i < n + 1) (hj : j < n + 1)
include hi hj

theorem truncate_pi :
    (F.piSeq n).polyPi i j hi hj = F.pi i j := rfl

theorem truncate_sigma :
    (F.sigSeq n).polySig i j hi hj = F.sigma i j := rfl

omit hj in
theorem truncate_idIntro :
    (F.idSeq n).idIntro i hi = F.idIntro i := rfl

theorem truncate_idElim :
    (F.idSeq n).idElim i j hi hj = F.idElim i j := rfl

end Formers
end Model.UnstructuredUniverse.Tower
