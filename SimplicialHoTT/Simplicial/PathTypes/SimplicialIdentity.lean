import SimplicialHoTT.Simplicial.Clan.SimplicialFormers
import SimplicialHoTT.NaturalModel.RestrictId
import SimplicialHoTT.Simplicial.PathTypes.Vertical
import SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath

/-!
# Identity types in the two labelled simplicial universes

The generic family of paths is classified once. Its code and the chosen
normal lift give HoTTLean's eliminator in simplicial sets. We then restrict
the result to the same Kan contexts and context extensions as Π and Σ.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open SimplicialHoTT.ClanPresentation Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v
namespace Presentation
variable (D F : Presentation.{v})

/-- Use the same display with arbitrary simplicial contexts. -/
def ambient : UnstructuredUniverse SSet.{v+1} where
  Ty := D.universeOf.Ty.obj
  Tm := D.universeOf.Tm.obj
  tp := D.universeOf.tp.hom
  ext A := pullback D.universeOf.tp.hom A
  var A := pullback.fst _ A
  disp A := pullback.snd _ A
  disp_pullback A := IsPullback.of_hasPullback _ A

theorem closed : D.ambient.Closed fibrantContexts where
  terms := D.universeOf.Tm.property
  types := D.universeOf.Ty.property
  extension h A := kan.domain h
    (kan.baseChange (D.ambient.disp_pullback A) D.universeOf.morphismProperty)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- The endpoint map represents paths over a fixed code with both ends prescribed.
Its base and total space are Kan, so the principal classification on Kan contexts
suffices. Transport that single pullback square back to simplicial sets. -/
theorem path_square :
    ∃ (χ : pullback D.ambient.tp D.ambient.tp ⟶ D.ambient.Ty)
      (t : Vertical.paths D.ambient.tp ⟶ D.ambient.Tm),
      IsPullback t (Vertical.endpoints D.ambient.tp) D.ambient.tp χ := by
  have hp := Vertical.small_endpoints D.ambient.tp D.small_tp
  let B : Kan.{v+1} := ⟨_, D.closed.extension D.closed.terms D.ambient.tp⟩
  let E : Kan.{v+1} := ⟨_, kan.domain B.property ((fibration_iff _).mp hp.1)⟩
  let q : E ⟶ B := ObjectProperty.homMk (Vertical.endpoints D.ambient.tp)
  obtain ⟨χ, t, sq⟩ := (D.principal q).mpr hp
  refine ⟨χ.hom, t.hom, ?_⟩
  let h := D.universeOf.disp_pullback χ
  let e := h.isoIsPullback _ _ sq
  refine (KanPolynomial.ambient D.universeOf χ).of_iso
    (fibrantContexts.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp [ambient]) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (h.isoIsPullback_hom_fst _ _ sq).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => f.hom) (h.isoIsPullback_hom_snd _ _ sq).symm

def pathType : PathType cylinder D.ambient :=
  classifiedPath D.ambient D.path_square.choose D.path_square.choose_spec.choose
    D.path_square.choose_spec.choose_spec

def liftTp : cylinder.Hurewicz D.ambient.tp := by
  letI : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage D.ambient.tp

instance instIsUniformSSetLiftTp : D.liftTp.IsUniform := by
  have : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage_uniform _

instance instIsNormalSSetLiftTp : D.liftTp.IsNormal := by
  have : Fibration D.ambient.tp := D.small_tp.1
  exact cleavage_normal _

def idIntro : PolymorphicIdIntro D.closed.restrict D.closed.restrict :=
  D.closed.introOn D.pathType.polymorphicIdIntro

def idElim : PolymorphicIdElim D.idIntro F.closed.restrict :=
  D.closed.elimOn F.closed D.pathType.polymorphicIdIntro
    (D.pathType.polymorphicIdElim D.liftTp F.ambient F.liftTp)

end Presentation

end SimplicialHoTT
