import SimplicialHoTT.NaturalModel.UniverseTower

/-!
# Mixed-level operations and finite restrictions

Specify each operation for its input levels. The finite interfaces of
HoTTLean are obtained by ignoring the proofs of the upper bounds.
-/

noncomputable section
open CategoryTheory
namespace Model.UnstructuredUniverse.Tower

variable {C : Type*} [Category C] [ChosenTerminal C]

structure Formers (s : Tower C) where
  pi (i j : ℕ) : PolymorphicPi (s.obj i) (s.obj j) (s.obj (max i j))
  sigma (i j : ℕ) : PolymorphicSigma (s.obj i) (s.obj j) (s.obj (max i j))
  idIntro (i : ℕ) : PolymorphicIdIntro (s.obj i) (s.obj i)
  idElim (i j : ℕ) : PolymorphicIdElim (idIntro i) (s.obj j)

namespace Formers
variable {s : Tower C} (F : Formers s)

@[instance_reducible] def piSeq (n : ℕ) : UHomSeq.PiSeq (s.truncate n) where
  polyPi i j _ _ := F.pi i j

@[instance_reducible] def sigSeq (n : ℕ) : UHomSeq.SigSeq (s.truncate n) where
  polySig i j _ _ := F.sigma i j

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
