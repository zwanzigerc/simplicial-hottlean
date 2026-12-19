/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Direct.Univalence
import SimplicialHoTT.Univalence.Successor
import SimplicialHoTT.Univalence.SimplicialTower
import SimplicialHoTT.Univalence.MixedUnivalence

/-!
# The direct presentation: the tower of universes and univalence between levels

For inaccessible cardinals κ < μ, the model of the direct classifier at κ embeds into the model at
μ as a Russell universe (`Direct.successor`). For a strictly increasing sequence of inaccessible
cardinals `K`, these embeddings form the direct tower `Direct.tower K`, with Π and Σ for any two
levels and identity types eliminating into every level (`Direct.formers K`). The sequence is an
input: no result asserts that it exists. For levels i < j, `Direct.univalenceAt` is a term of
level j, in the context of two codes `A` and `B` of the universe of level i, of the mixed-level
type `isEquiv` of bi-inverse data for the comparison from their identity type, formed at level j,
to the type of equivalences between their decodings, formed at level i.

## Main definitions

* `Direct.successor`: the Russell embedding of the model at κ into the model at μ.
* `Direct.tower`, `Direct.formers`: the direct tower and its type formers.
* `Direct.levels`: two inaccessible cardinals κ < μ with their direct classifiers.
* `Direct.univalenceTerm`, `Direct.univalenceAt`: the mixed-level univalence terms, for two
  cardinals and for two levels of the tower.
-/

noncomputable section

section
open CategoryTheory Limits Model Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

/-- The Russell universe embedding of the direct model at κ into the direct model at μ, for
inaccessible κ < μ (`Classifier.successor`): the display at κ is a pullback of the display at μ,
and the codes at κ are the terms of a closed type of the model at μ. -/
def successor : UHom (classifier κ hκ).model (classifier μ hμ).model :=
  (classifier κ hκ).successor (classifier μ hμ) hκ hμ lt

end Direct

end SimplicialHoTT
end

section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable (K : Cutoffs.{v})

namespace Direct

/-- The direct tower: at level `i`, the model of the direct classifier at the `i`-th cutoff, with
the Russell embeddings `Classifier.successor` between consecutive levels. -/
def tower : Tower Kan.{v} :=
  K.tower (fun i => classifier _ (K.inaccessible i))

/-- The type formers of the direct tower: Π and Σ for any two levels, at the larger of the two,
and identity types at each level with elimination into every level. -/
def formers : (tower K).Formers :=
  K.formers (fun i => classifier _ (K.inaccessible i))

end Direct

end SimplicialHoTT
end

section
open CategoryTheory SimplicialHoTT.ClanPresentation SimplicialHoTT.Labelled
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v
variable {κ μ : Cardinal.{v}} (hκ : κ.IsInaccessible) (hμ : μ.IsInaccessible) (lt : κ < μ)

namespace Direct

/-- The pair of levels given by inaccessible cardinals κ < μ and their direct classifiers. -/
def levels : Levels.{v} :=
  ⟨κ, μ, hκ, hμ, lt.le, classifier κ hκ, classifier μ hμ⟩

/-- The mixed-level univalence term for inaccessible κ < μ: in the context of two codes `A` and
`B` of the universe at κ, a term of level μ of the mixed-level type `isEquiv` of bi-inverse data
for the comparison from the identity type `A = B`, formed at μ, to the type of equivalences
between the decodings of `A` and `B`, formed at κ. The comparison is defined by identity
elimination at μ with a motive at κ, along the embedding `Direct.successor`; the bi-inverse data
come from `Direct.bridgeAt`. -/
def univalenceTerm :=
  (levels hκ hμ lt).univalenceTerm (successor hκ hμ lt) (bridgeAt hκ)

/-- The mixed-level univalence term between levels `i < j` of the direct tower: the analogue of
`Direct.univalenceTerm` for the universes at the `i`-th and `j`-th cutoffs, along the composite
embedding of level `i` into level `j` of the tower, with the bridge at level `i`. -/
def univalenceAt (K : Cutoffs.{v}) {i j : ℕ} (ij : i < j) :=
  K.univalenceAt (fun k => classifier _ (K.inaccessible k))
    (fun k => bridgeAt (K.inaccessible k)) ij

end Direct

end SimplicialHoTT
end
