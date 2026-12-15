import SimplicialHoTT.Hierarchy.HigherComparison
import SimplicialHoTT.Hierarchy.SimplicialTower

/-!
# The mixed-level isEquiv witness for the transported comparison

Use the actual upper identity type as the source and the previously
interpreted lower sum as the target. The map is obtained by reindexing
the two higher J terms along the identity-space isomorphism.
-/

noncomputable section
open CategoryTheory ClanPresentation Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace Levels
variable (L : Levels.{v}) {Γ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

def readTotal :
    (Σ f : L.high.Tm (L.arrow A B), L.high.Tm (L.isEquivCode A B f)) ≃
    Σ m : L.high.Map L.low A B, BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val :=
  Equiv.sigmaCongr (L.read A B) (L.readIsEquiv A B)

variable (m : L.high.X A ⟶ L.low.X B) (w : BiInverse (L.high.pairMap A) (L.low.pairMap B) m)

/-- Abstract the supplied arrow with the mixed-level Π. -/
def functionTerm : L.high.Tm (L.arrow A B) :=
  (L.read A B).symm ⟨m,w.over⟩

/-- The three nested sums contain both inverses and their respective section laws. -/
def witnessTerm : L.high.Tm (L.isEquivCode A B (L.functionTerm A B m w)) :=
  ((L.readTotal A B).symm ⟨⟨m,w.over⟩,w⟩).2

theorem decode_terms :
    L.readTotal A B ⟨L.functionTerm A B m w, L.witnessTerm A B m w⟩ = ⟨⟨m,w.over⟩,w⟩ :=
  (L.readTotal A B).apply_symm_apply ⟨⟨m,w.over⟩,w⟩

end Levels

namespace Levels
variable (L : Levels.{v}) (e : L.low.model.UHom L.high.model) (b : Bridge (L.low.ops L.hκ))

def comparisonTerm :=
  L.functionTerm (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

def univalenceTerm :
    L.high.Tm (L.isEquivCode (L.sourceCode e) (L.targetCode e) (L.comparisonTerm e b)) :=
  L.witnessTerm (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

theorem univalenceTerm_decode :
    L.readTotal (L.sourceCode e) (L.targetCode e)
      ⟨L.comparisonTerm e b, L.univalenceTerm e b⟩ =
      ⟨⟨L.higherMap e, (L.higherUnivalence e b).over⟩, L.higherUnivalence e b⟩ :=
  L.decode_terms (L.sourceCode e) (L.targetCode e) (L.higherMap e) (L.higherUnivalence e b)

end Levels

namespace Cutoffs
variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
  (B : ∀ i, Bridge ((D i).ops (K.inaccessible i)))
  {i j : ℕ} (ij : i < j)

def levels : Levels.{v} :=
  ⟨_, _, K.inaccessible i, K.inaccessible j, (K.increasing ij).le, D i, D j⟩

/-- Use the composite embeddings of this tower even when levels are skipped. -/
def univalenceAt :=
  (K.levels D ij).univalenceTerm ((K.tower D).hom i j ij) (B i)

end Cutoffs

variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

def levels : Levels.{v} :=
  ⟨κ, μ, hκ, hμ, lt.le, classifier κ hκ, classifier μ hμ⟩

def univalenceTerm :=
  (levels hκ hμ lt).univalenceTerm (successor hκ hμ lt) (bridgeAt hκ)

def univalenceAt (K : Cutoffs.{v}) {i j : ℕ} (ij : i < j) :=
  K.univalenceAt (fun k => classifier _ (K.inaccessible k))
    (fun k => bridgeAt (K.inaccessible k)) ij

end Direct

#print axioms Levels.univalenceTerm_decode
#print axioms Direct.univalenceTerm
#print axioms Direct.univalenceAt

end SimplicialHoTT
