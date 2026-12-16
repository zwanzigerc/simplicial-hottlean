import SimplicialHoTT.NaturalModel.TowerFormers
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.CardinalFormers
import SimplicialHoTT.Univalence.CardinalIdentity

/-!
# Simplicial universes indexed by the natural numbers

The existence of the sequence of cutoffs is a hypothesis of this construction.
The two-cutoff embedding and the operations are independent of this hypothesis.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

structure Cutoffs where
  κ : ℕ → Cardinal.{v}
  inaccessible : ∀ i, (κ i).IsInaccessible
  increasing : StrictMono κ

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

def tower : Tower Kan.{v} where
  obj i := (D i).model
  step i := (D i).successor (D (i + 1)) (K.inaccessible i) (K.inaccessible (i + 1))
    (K.increasing (Nat.lt_succ_self i))

def formers : (K.tower D).Formers where
  pi i j := (D i).pi (D j) (D (max i j)) (K.inaccessible _)
    (K.increasing.monotone (le_max_left i j)) (K.increasing.monotone (le_max_right i j))
  sigma i j := (D i).sigma (D j) (D (max i j)) (K.inaccessible _)
    (K.increasing.monotone (le_max_left i j)) (K.increasing.monotone (le_max_right i j))
  idIntro i := (D i).idIntro (K.inaccessible i)
  idElim i j := (D i).idElim (D j) (K.inaccessible i)

end Cutoffs

variable (K : Cutoffs.{v})


end SimplicialHoTT
