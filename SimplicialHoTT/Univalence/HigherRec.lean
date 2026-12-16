import SimplicialHoTT.Univalence.RussellPaths
import SimplicialHoTT.Univalence.CodeRec
import SimplicialHoTT.NaturalModel.RestrictedRec

/-!
# Higher identity elimination with a lower motive

Use the same upper Hurewicz eliminator that provides J in the tower.
Pull the motive back to its context via the two classifying squares.
-/

noncomputable section
open CategoryTheory Limits Model Model.UnstructuredUniverse
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT
universe v

namespace UniverseJ.RussellPaths
variable {U : SSet.{v}} {V W : UnstructuredUniverse SSet.{v}}
    {I : PolymorphicIdIntro V V} (R : RussellPaths U V I)
    (J : PolymorphicIdElim I W) {T D : SSet.{v}}
    (d : P U ⟶ W.Ty) (z : T ⟶ P U) (c : T ⟶ W.Tm)
    (h : c ≫ W.tp = z ≫ p₀ U ≫ refl U ≫ d)

def applyRec (h : c ≫ W.tp = z ≫ p₀ U ≫ refl U ≫ d) : T ⟶ W.Tm :=
  J.idRec _ (R.typed (z ≫ p₀ U)) _ rfl (R.decode (z ≫ p₀ U) ≫ d) c (by
    change c ≫ W.tp = I.reflInst _ (R.typed (z ≫ p₀ U)) ≫ R.decode (z ≫ p₀ U) ≫ d
    rw [← Category.assoc, decode_refl, Category.assoc, Category.assoc, h])
    _ (R.typed (z ≫ p₁ U)) _ (R.path_tp z)

theorem applyRec_tp : R.applyRec J d z c h ≫ W.tp = z ≫ d := by
  unfold applyRec
  rw [J.idRec_tp _ _ _ rfl]
  change I.motiveInst _ (R.typed (z ≫ p₀ U)) _ (R.typed (z ≫ p₁ U)) _ (R.path_tp z) ≫
      R.decode (z ≫ p₀ U) ≫ d = _
  rw [← Category.assoc, decode_path]

theorem applyRec_on_refl (σ : D ⟶ T) (a : D ⟶ U) (hz : σ ≫ z = a ≫ refl U) :
    σ ≫ R.applyRec J d z c h = σ ≫ c := by
  unfold applyRec PolymorphicIdElim.idRec
  rw [← Category.assoc, inst_refl R z σ a hz, Category.assoc, J.reflSubst_jElim]

def recursor : Recursor U W where
  run d z c h := R.applyRec J d z c h
  tp d z c h := R.applyRec_tp J d z c h
  on_refl d z c h σ a hz := R.applyRec_on_refl J d z c h σ a hz

end UniverseJ.RussellPaths

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
    (e : D.model.UHom F.model) (hμ : μ.IsInaccessible)

def russellPaths : UniverseJ.RussellPaths D.base F.ambient
    (F.pathType hμ).polymorphicIdIntro where
  u := e.U.hom
  a := e.asTm.hom
  codes := D.ambient_codes F e
  t := D.pathTerm F e hμ
  paths := D.higherId_square F e hμ
  constant := D.pathTerm_refl F e hμ

def higherRecursor : UniverseJ.Recursor D.base D.ambient :=
  (D.russellPaths F e hμ).recursor (F.ambientElim D hμ)

end Classifier

#print axioms Classifier.higherRecursor
end SimplicialHoTT
