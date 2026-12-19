/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.HigherComparison
import SimplicialHoTT.Univalence.SimplicialTower

/-!
# The mixed-level `isEquiv` witness for the transported comparison

Use the actual upper identity type as the source and the interpreted lower sum
(`EquivalenceCode`) as the target. The map is obtained by reindexing
the two higher J terms along the identity-space isomorphism.

For a map of context extensions with bi-inverse data, `functionTerm` and `witnessTerm` are the
function term and the term of the mixed-level `isEquiv` that decode to them. Applied to the
higher comparison `KanLevelPair.higherMap` with its bi-inverse data
`KanLevelPair.higherUnivalence`, they give the comparison term and the univalence term between
two levels. Any two levels `i < j` of an infinite tower of Kan levels form such a pair; for a
sequence of cutoffs, any two levels `i < j` of the tower of classifiers give such a pair of
`Levels`, whose constructions are those of its pair of Kan levels.

## Main definitions

* `KanLevelPair.readTotal`: pairs of a function term and a mixed-level `isEquiv` term correspond
  to maps with bi-inverse data.
* `KanLevelPair.comparisonTerm`: the function term of the higher comparison.
* `KanLevelPair.univalenceTerm`: the mixed-level `isEquiv` term of the higher comparison.
* `KanUniverseTower.Infinite.univalenceAt`: the univalence term between the levels `i < j` of an
  infinite tower of Kan levels.
* `Levels.readTotal`, `Levels.comparisonTerm`, `Levels.univalenceTerm`: the same for `Levels`.
* `Cutoffs.levels`: two levels `i < j` of a sequence of cutoffs.
* `Cutoffs.univalenceAt`: the univalence term between the levels `i < j` of the tower.

## Main results

* `KanLevelPair.univalenceTerm_decode`: the comparison term and the univalence term decode to the
  higher comparison and its bi-inverse data.
* `Levels.univalenceTerm_decode`: the same for `Levels`.
-/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace KanLevelPair
variable (L : KanLevelPair.{v}) {Γ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

/-- Pairs of a function term `f : A → B` and a term of its mixed-level type of bi-inverse data
correspond to pairs of a map `Γ.A ⟶ Γ.B` over `Γ` and bi-inverse data for it. -/
def readTotal :
    (Σ f : L.high.Tm (L.arrow A B), L.high.Tm (L.isEquivCode A B f)) ≃
    Σ m : L.high.Map L.low A B, BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val :=
  Equiv.sigmaCongr (L.read A B) (L.readIsEquiv A B)

variable (m : L.high.X A ⟶ L.low.X B) (w : BiInverse (L.high.pairMap A) (L.low.pairMap B) m)

/-- Abstract the supplied arrow with the mixed-level Π. -/
def functionTerm : L.high.Tm (L.arrow A B) :=
  (L.read A B).symm ⟨m, w.over⟩

/-- The three nested sums contain both inverses and their respective section laws. -/
def witnessTerm : L.high.Tm (L.isEquivCode A B (L.functionTerm A B m w)) :=
  ((L.readTotal A B).symm ⟨⟨m, w.over⟩, w⟩).2

/-- The function term and the witness term decode to the given map and its bi-inverse data. -/
theorem decode_terms :
    L.readTotal A B ⟨L.functionTerm A B m w, L.witnessTerm A B m w⟩ = ⟨⟨m, w.over⟩, w⟩ :=
  (L.readTotal A B).apply_symm_apply ⟨⟨m, w.over⟩, w⟩

end KanLevelPair

namespace KanLevelPair
variable (L : KanLevelPair.{v}) (e : L.low.model.UHom L.high.model) (b : Bridge L.lowOps)

/-- The comparison term, for a Russell embedding `e` of the lower universe into the higher one and
a bridge `b` at the lower level: the mixed-level function term, over the pairs of lower codes,
from the higher identity type of the two codes to the lower interpreted type of equivalences
between them, whose decoded map is the higher comparison `higherMap`. -/
def comparisonTerm :=
  L.functionTerm (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

/-- The univalence term between two levels, for `e` and `b` as in `comparisonTerm`: the term of
the mixed-level `isEquiv` of `comparisonTerm` that decodes to the bi-inverse data
`higherUnivalence`. -/
def univalenceTerm :
    L.high.Tm (L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)) :=
  L.witnessTerm (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

/-- The comparison term and the univalence term decode to the higher comparison and its
bi-inverse data. -/
theorem univalenceTerm_decode :
    L.readTotal (L.sourceCode e) (L.targetCode e)
      ⟨L.comparisonTerm e b, L.univalenceTerm e b⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ :=
  L.decode_terms (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

end KanLevelPair

namespace KanUniverseTower.Infinite
variable (T : KanUniverseTower.Infinite.{v}) (B : ∀ i, Bridge (T.ops i)) {i j : ℕ} (ij : i < j)

/-- The univalence term between the levels `i < j` of the tower, given bridges `B` at every level.
Use the composite embeddings of this tower even when levels are skipped. -/
def univalenceAt :=
  (T.pair ij.le).univalenceTerm (T.toTower.hom i j ij) (B i)

end KanUniverseTower.Infinite

namespace Levels
variable (L : Levels.{v}) {Γ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

/-- Pairs of a function term `f : A → B` and a term of its mixed-level type of bi-inverse data
correspond to pairs of a map `Γ.A ⟶ Γ.B` over `Γ` and bi-inverse data for it. -/
def readTotal :
    (Σ f : L.high.Tm (L.arrow A B), L.high.Tm (L.isEquivCode A B f)) ≃
    Σ m : L.high.Map L.low A B, BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val :=
  L.toKanLevelPair.readTotal A B

variable (m : L.high.X A ⟶ L.low.X B) (w : BiInverse (L.high.pairMap A) (L.low.pairMap B) m)

/-- Abstract the supplied arrow with the mixed-level Π. -/
def functionTerm : L.high.Tm (L.arrow A B) :=
  L.toKanLevelPair.functionTerm A B m w

/-- The three nested sums contain both inverses and their respective section laws. -/
def witnessTerm : L.high.Tm (L.isEquivCode A B (L.functionTerm A B m w)) :=
  L.toKanLevelPair.witnessTerm A B m w

theorem decode_terms :
    L.readTotal A B ⟨L.functionTerm A B m w, L.witnessTerm A B m w⟩ = ⟨⟨m, w.over⟩, w⟩ :=
  L.toKanLevelPair.decode_terms A B m w

end Levels

namespace Levels
variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model) (b : Bridge (L.low.ops L.hκ))

/-- The comparison term, for a Russell embedding `e` of the lower universe into the higher one and
a bridge `b` at the lower level: the mixed-level function term, over the pairs of lower codes,
from the higher identity type of the two codes to the lower interpreted type of equivalences
between them, whose decoded map is the higher comparison `higherMap`. -/
def comparisonTerm :=
  L.functionTerm (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

/-- The univalence term between two levels, for `e` and `b` as in `comparisonTerm`: the term of
the mixed-level `isEquiv` of `comparisonTerm` that decodes to the bi-inverse data
`higherUnivalence`. -/
def univalenceTerm :
    L.high.Tm (L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)) :=
  L.toKanLevelPair.univalenceTerm e b

theorem univalenceTerm_decode :
    L.readTotal (L.sourceCode e) (L.targetCode e)
      ⟨L.comparisonTerm e b, L.univalenceTerm e b⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ :=
  L.toKanLevelPair.univalenceTerm_decode e b

end Levels

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
  (B : ∀ i, Bridge ((D i).ops (K.inaccessible i)))
  {i j : ℕ} (ij : i < j)

/-- The levels `i < j` of a sequence of cutoffs, with the classifiers `D i` and `D j`. -/
def levels : Levels.{v} :=
  ⟨_, _, K.inaccessible i, K.inaccessible j, (K.increasing ij).le, D i, D j⟩

/-- The univalence term between the levels `i < j` of the tower, given bridges `B` at every level.
Use the composite embeddings of this tower even when levels are skipped. -/
def univalenceAt :=
  (K.levels D ij).univalenceTerm ((K.tower D).hom i j ij) (B i)

end Cutoffs

end SimplicialHoTT
