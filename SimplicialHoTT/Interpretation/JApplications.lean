/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.JSubstitution
import SimplicialHoTT.Univalence.TermEquations

/-!
# Opening the two uses of J in `Identity.toEquiv₀₀`

The semantic comparison pairs two terms defined by path induction on codes: the transport function
`Operations.transportTerm` and the proof `Operations.transportProof` that it is an equivalence.
For a tower of Kan levels of length `univMax` and a map `z` to the Kan complex of paths of lower
codes, this module writes both, reindexed along `z`, with the recursor
`KanUniverseTower.FrontJ.run`, the form in which `KanUniverseTower.FrontJ.mem` evaluates
HoTTLean's `idRec`. The first calculation reindexes J under the binder for an element of the
source type: transport along `z` is the λ-abstraction of J at `z`, with the target type as motive
and the bound element as reflexivity branch (`transport_eq`). The second uses the same path
directly, with the equivalence predicate of transport as motive and the proof that the identity is
an equivalence as reflexivity branch (`transportProof_eq`).

The results in the namespace `FrontJ` are the same for the simplicial tower of a sequence of
cutoffs, with the recursor `FrontJ.run`; they are those for the tower
`(K.kanUniverseTower D).truncate univMax`.

## Main results

* `KanUniverseTower.FrontJ.transport_eq`: transport reindexed along `z` as a λ-abstraction of
  `KanUniverseTower.FrontJ.run`.
* `KanUniverseTower.FrontJ.transportProof_eq`: the proof for transport reindexed along `z` as an
  application of `KanUniverseTower.FrontJ.run`.
* `FrontJ.transport_eq`, `FrontJ.transportProof_eq`: the same for `Cutoffs`, with `FrontJ.run`.
-/

noncomputable section
open CategoryTheory Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation
open SynthLean (univMax)
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT.KanUniverseTower.FrontJ
universe v

variable (T : KanUniverseTower.{v} univMax)
    {Θ : Kan.{v}} (z : Θ ⟶ (T.lowerPair.operations T.embedding).pathCtx)

local notation "M" => KanLevelPair.operations T.lowerPair T.embedding
local notation "U" => FibrantDisplay.model (T.level 0)

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the universe of the operations with the universe of the level 0 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- The bound element of the source type is a reflexivity branch for transport, with the target
type as motive. -/
theorem transport_branch :
    (U).var (z ≫ (M).src) ≫ (U).tp =
      ((U).disp (z ≫ (M).src) ≫ z) ≫ (M).src ≫ (M).diag ≫ (M).tgt := by
  rw [var_tp, Category.assoc, Operations.diag_tgt, Category.comp_id]

/-- The type of J at `z` under the binder for an element of the source type. -/
theorem transport_tp :
    run T ((U).disp (z ≫ (M).src) ≫ z) (M).tgt ((U).var (z ≫ (M).src))
      (transport_branch T z) ≫ (U).tp =
    (U).disp (z ≫ (M).src) ≫ z ≫ (M).tgt := by
  rw [← Category.assoc]
  exact ObjectProperty.hom_ext _ ((M).recursor.tp _ _ _
    (congrArg (fun f => f.hom) (transport_branch T z)))

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the universe of the operations with the universe of the level 0 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- Transport reindexed along `z` is the λ-abstraction of J at `z`, with the target type as motive
and the bound element as reflexivity branch. -/
theorem transport_eq :
    z ≫ (M).transportTerm.val =
    (M).pi.lam ((U).disp (z ≫ (M).src) ≫ z ≫ (M).tgt)
      (run T ((U).disp (z ≫ (M).src) ≫ z) (M).tgt ((U).var (z ≫ (M).src))
        (transport_branch T z)) (transport_tp T z) := by
  rw [Operations.transportTerm_lam, ← (M).pi.lam_comp z rfl]
  congr 1
  · rw [substWk_disp_assoc]; rfl
  · have hc : (U).var (M).src ≫ (U).tp =
        (U).disp (M).src ≫ (M).src ≫ (M).diag ≫ (M).tgt := by
      rw [var_tp, Operations.diag_tgt, Category.comp_id]
    change (U).substWk z (M).src ≫
      run T ((U).disp (M).src) (M).tgt ((U).var (M).src) hc = _
    rw [← run_subst]
    congr 1
    · exact (U).substWk_disp z (M).src _ rfl
    · exact (U).substWk_var z (M).src _ rfl

/-- The proof that the identity is an equivalence is a reflexivity branch for the equivalence
predicate of transport. -/
theorem proof_branch :
    ((z ≫ (M).src) ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) ≫ (M).U.tp =
      z ≫ (M).src ≫ (M).diag ≫ (M).transportMotive := by
  rw [Category.assoc, ((M).identityProof (𝟙 (M).U.Ty)).property,
    Operations.transportMotive_refl, Category.assoc]

-- Unifies implicit arguments at default transparency, as Lean did before this option: the rewrites
-- identify the universe of the operations with the universe of the level 0 of `T`.
set_option backward.isDefEq.respectTransparency false in
/-- The proof for transport reindexed along `z` is J at `z`, with the equivalence predicate of
transport as motive and the proof that the identity is an equivalence as reflexivity branch. -/
theorem transportProof_eq :
    z ≫ (M).transportProof.val = run T z (M).transportMotive
      ((z ≫ (M).src) ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) (proof_branch T z) := by
  have hc : ((M).src ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) ≫ (M).U.tp =
      𝟙 _ ≫ (M).src ≫ (M).diag ≫ (M).transportMotive := by
    simpa only [Category.id_comp] using proof_branch T (𝟙 (M).pathCtx)
  change z ≫ run T (𝟙 _) (M).transportMotive ((M).src ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) hc =
      _
  rw [← run_subst]
  congr 1

end SimplicialHoTT.KanUniverseTower.FrontJ

namespace SimplicialHoTT.FrontJ
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
    {T : Kan.{v}} (z : T ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx)

local notation "M" => Levels.operations (K.lowerPair D) (K.embedding D)
local notation "U" => Classifier.model (D 0)

theorem transport_branch :
    (U).var (z ≫ (M).src) ≫ (U).tp =
      ((U).disp (z ≫ (M).src) ≫ z) ≫ (M).src ≫ (M).diag ≫ (M).tgt :=
  KanUniverseTower.FrontJ.transport_branch ((K.kanUniverseTower D).truncate univMax) z

theorem transport_tp :
    run K D ((U).disp (z ≫ (M).src) ≫ z) (M).tgt ((U).var (z ≫ (M).src))
      (transport_branch K D z) ≫ (U).tp =
    (U).disp (z ≫ (M).src) ≫ z ≫ (M).tgt :=
  KanUniverseTower.FrontJ.transport_tp ((K.kanUniverseTower D).truncate univMax) z

theorem transport_eq :
    z ≫ (M).transportTerm.val =
    (M).pi.lam ((U).disp (z ≫ (M).src) ≫ z ≫ (M).tgt)
      (run K D ((U).disp (z ≫ (M).src) ≫ z) (M).tgt ((U).var (z ≫ (M).src))
        (transport_branch K D z)) (transport_tp K D z) :=
  KanUniverseTower.FrontJ.transport_eq ((K.kanUniverseTower D).truncate univMax) z

theorem proof_branch :
    ((z ≫ (M).src) ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) ≫ (M).U.tp =
      z ≫ (M).src ≫ (M).diag ≫ (M).transportMotive :=
  KanUniverseTower.FrontJ.proof_branch ((K.kanUniverseTower D).truncate univMax) z

theorem transportProof_eq :
    z ≫ (M).transportProof.val = run K D z (M).transportMotive
      ((z ≫ (M).src) ≫ ((M).identityProof (𝟙 (M).U.Ty)).val) (proof_branch K D z) :=
  KanUniverseTower.FrontJ.transportProof_eq ((K.kanUniverseTower D).truncate univMax) z

end SimplicialHoTT.FrontJ
