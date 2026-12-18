import Bridge.Clan
import SimplicialHoTT.Direct.Hierarchy
import HoTTLean.Model.Structured.UHom

/-!
# The labelled hierarchy in HoTTLean's structured semantics

A classifier supplies a chosen pullback for every code and a proof that its
projection is a Kan fibration. Keep those choices at every level, including
the two pullback squares of each Russell embedding.
-/

noncomputable section
open CategoryTheory Model SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.PR178
universe u v

/-- The corresponding natural model on the original category of contexts.
Each presheaf code is represented by a map into the type object. Its
extension is the chosen extension of that map in the given universe. -/
def naturalModel {C : Type u} [Category.{v} C] (U : UnstructuredUniverse C) :
    RepresentableChosenPullbacks (yoneda.map U.tp) where
  ext A := U.ext (yoneda.preimage A)
  disp A := U.disp (yoneda.preimage A)
  var A := yoneda.map (U.var (yoneda.preimage A))
  disp_pullback A := by
    simpa only [Functor.map_preimage] using (U.disp_pullback (yoneda.preimage A)).map yoneda


/-- The native structured universe has the original extensions and projections. -/
def level {κ : Cardinal.{v}} (D : Classifier κ) : StructuredUniverse KanDisplay.{v} where
  toUnstructuredUniverse := D.model
  morphismProperty := D.universeOf.morphismProperty

theorem classified_iff {κ : Cardinal.{v}} (D : Classifier κ)
    {X Y : Kan.{v}} (p : X ⟶ Y) :
    (∃ (A : Y ⟶ (level D).Ty) (a : X ⟶ (level D).Tm),
      IsPullback a p (level D).tp A) ↔ KanBelow κ p.hom :=
  D.principal p

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))

/-- Every finite prefix of the same infinite tower, including the one-level case. -/
def sequence (n : ℕ) : StructuredUniverse.UHomSeq KanDisplay.{v} where
  length := n
  objs i _ := level (D i)
  homSucc' i _ := StructuredUniverse.UHom.ofUnstructured ((K.tower D).step i)

variable (n : ℕ)

theorem forget_sequence :
    (sequence K D n).toUnstructured = (K.tower D).truncate n := rfl

/-- Restricting a longer prefix does not change its universes. -/
theorem same_level {m i : ℕ} (h : i < n + 1) (h' : i < m + 1) :
    (sequence K D n).objs i h = (sequence K D m).objs i h' := rfl

theorem forget_step (i : ℕ) (hi : i < n) :
    ((sequence K D n).homSucc i hi).toUnstructured = (K.tower D).step i := rfl

theorem forget_embedding (i j : ℕ) (ij : i < j) (jn : j ≤ n) :
    ((sequence K D n).hom i j ij (Nat.lt_succ_of_le jn)).toUnstructured =
      (K.tower D).hom i j ij := by
  rw [← StructuredUniverse.UHomSeq.toUnstructured_hom (sequence K D n) i j ij
    (Nat.lt_succ_of_le jn)]
  exact (K.tower D).truncate_hom ij jn

/-- The polynomial pullback squares are obtained from the existing mixed-level
operations. All indices and upper-bound proofs are retained. -/
instance piSeq : (sequence K D n).PiSeq :=
  StructuredUniverse.UHomSeq.PiSeq.ofUnstructured _ ((K.formers D).piSeq n)

instance sigSeq : (sequence K D n).SigSeq :=
  StructuredUniverse.UHomSeq.SigSeq.ofUnstructured _ ((K.formers D).sigSeq n)

/-- Turn substitution-stable simplicial J into a coherent weak pullback. -/
instance idSeq : (sequence K D n).IdSeq :=
  StructuredUniverse.UHomSeq.IdSeq.ofUnstructured _ ((K.formers D).idSeq n)

theorem coherent (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) :
    (StructuredUniverse.UHomSeq.IdSeq.idElim (sequence K D n) i j hi hj).IsCoherent :=
  StructuredUniverse.UHomSeq.IdSeq.coherent (sequence K D n) i j hi hj

/-- The public labelled model uses the classifier of all degreewise small
Kan fibrations at each of the supplied inaccessible cardinals. -/
abbrev direct (n : ℕ) : StructuredUniverse.UHomSeq KanDisplay.{v} :=
  sequence K (fun i => Direct.classifier _ (K.inaccessible i)) n

theorem direct_forget :
    (direct K n).toUnstructured = (Direct.tower K).truncate n :=
  forget_sequence K _ n

#print axioms naturalModel
#print axioms classified_iff
#print axioms forget_embedding
#print axioms piSeq
#print axioms sigSeq
#print axioms coherent
#print axioms direct_forget
end SimplicialHoTT.PR178
