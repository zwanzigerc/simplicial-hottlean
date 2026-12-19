/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.RussellPaths
import SimplicialHoTT.Univalence.CodeRec
import SimplicialHoTT.NaturalModel.RestrictedRec

/-!
# Higher identity elimination with a lower motive

This module derives path induction on the codes of a fibrant display `D` from the identity types
of a Kan level `F`, given a Russell universe embedding `e` of the universe of `D` into that of
`F`. Given Russell paths data (`UniverseJ.RussellPaths`), that is, the two classifying squares for
the codes and for their identity type, compatible with reflexivity, any identity eliminator gives
path induction on codes: the motive is pulled back to its context via the two classifying squares
(`UniverseJ.RussellPaths.recursor`). We use the same upper Hurewicz eliminator that provides J in
the tower, `KanLevel.ambientElim`, with motives in the ambient universe of `D`
(`FibrantDisplay.higherRecursor`). For classifiers `D` and `F`, with `F` at an inaccessible cutoff
μ, these are `Classifier.russellPaths` and `Classifier.higherRecursor`.

## Main definitions

* `UniverseJ.RussellPaths.applyRec`, `UniverseJ.RussellPaths.recursor`: path induction on codes
  from an identity eliminator, through Russell paths data.
* `FibrantDisplay.russellPaths`: the Russell paths data of the codes of `D` in the ambient
  universe of `F`.
* `FibrantDisplay.higherRecursor`: path induction on the codes of `D`, with motives in the ambient
  universe of `D`, from the identity eliminator of `F`.
* `Classifier.russellPaths`, `Classifier.higherRecursor`: the same for classifiers.

## Main results

* `UniverseJ.RussellPaths.applyRec_tp`, `UniverseJ.RussellPaths.applyRec_on_refl`: the typing and
  computation equations.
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

/-- Path induction along the family of paths `z`: HoTTLean's `idRec` for the eliminator `J`,
applied to `z` read as an identity term through `R`, with the motive `d` pulled back to the motive
context by `RussellPaths.decode` and the term `c` of the motive at the constant paths on the
starting points of `z`. -/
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

/-- Path induction on the codes `U` with motives in `W`, from the identity eliminator `J` through
the Russell paths data `R`. -/
def recursor : Recursor U W where
  run d z c h := R.applyRec J d z c h
  tp d z c h := R.applyRec_tp J d z c h
  on_refl d z c h σ a hz := R.applyRec_on_refl J d z c h σ a hz

end UniverseJ.RussellPaths

namespace FibrantDisplay
variable (D : FibrantDisplay.{v}) (F : KanLevel.{v}) (e : D.model.UHom F.model)

/-- The Russell paths data of the codes of `D` in the ambient universe of `F`: the code `e.U` of
the universe of `D`, the inclusion `e.asTm` of codes as terms, the map `pathTerm` from paths of
codes to identity terms, the classifying squares `ambient_codes` and `higherId_square`, and the
compatibility `pathTerm_refl` with reflexivity. -/
def russellPaths : UniverseJ.RussellPaths D.base F.ambient
    F.pathType.polymorphicIdIntro where
  u := e.U.hom
  a := e.asTm.hom
  codes := D.ambient_codes F e
  t := D.pathTerm F e
  paths := D.higherId_square F e
  constant := D.pathTerm_refl F e

/-- Path induction on the codes of `D`, with motives in the ambient universe of `D`, from the
ambient identity eliminator `ambientElim` of `F` through `russellPaths`. -/
def higherRecursor : UniverseJ.Recursor D.base D.ambient :=
  (D.russellPaths F e).recursor (F.ambientElim D)

end FibrantDisplay

namespace Classifier
variable {κ μ : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ)
    (e : D.model.UHom F.model) (hμ : μ.IsInaccessible)

/-- The Russell paths data of the codes of `D` in the ambient universe of `F`: the code `e.U` of
the universe of `D`, the inclusion `e.asTm` of codes as terms, the map `pathTerm` from paths of
codes to identity terms, the classifying squares `ambient_codes` and `higherId_square`, and the
compatibility `pathTerm_refl` with reflexivity. -/
def russellPaths : UniverseJ.RussellPaths D.base F.ambient
    (F.pathType hμ).polymorphicIdIntro :=
  D.toFibrantDisplay.russellPaths (F.toKanLevel hμ) e

/-- Path induction on the codes of `D`, with motives in the ambient universe of `D`, from the
ambient identity eliminator `ambientElim` of `F` through `russellPaths`. -/
def higherRecursor : UniverseJ.Recursor D.base D.ambient :=
  D.toFibrantDisplay.higherRecursor (F.toKanLevel hμ) e

end Classifier

end SimplicialHoTT
