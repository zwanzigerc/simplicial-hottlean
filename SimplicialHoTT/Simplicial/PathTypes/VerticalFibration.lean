/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
module
public import SimplicialHoTT.Simplicial.Homotopy.RightExtension
import all SimplicialHoTT.Simplicial.Homotopy.RightExtension

/-!
# Vertical path fibrations

For a map `p : E ⟶ B` of simplicial sets, `Vertical.paths p` is the object of vertical paths: a
simplex of `E` together with a path in `E` that starts at it and whose image in `B` is constant.
`Vertical.endpoints p` sends a vertical path to its pair of endpoints in the fibre product
`E ×_B E`. For a Kan fibration, the paired endpoint map of vertical paths is again a Kan
fibration. The two endpoints supply the whole boundary condition for extension along an anodyne
simplicial map.

The endpoint map serves as the relative path object of path types:
`SimplicialHoTT.Simplicial.PathTypes.ClassifiedPath` builds HoTTLean path types from a pullback
square that classifies it.

## Main definitions

* `Vertical.paths`: the object of vertical paths of `p`.
* `Vertical.endpoints`: the map sending a vertical path to its endpoints.

## Main results

* `Vertical.endpoints_lifts`: for a Kan fibration `p`, the endpoint map has the right lifting
  property against anodyne extensions.
* `Vertical.endpoints_fibration`: for a Kan fibration `p`, the endpoint map is a Kan fibration.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open SSet SimplicialHoTT.Labelled.RelativePath
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialHoTT.Vertical

universe u v
variable {E B : SSet.{u}} (p : E ⟶ B)

/-- The object of vertical paths of `p`: a simplex of `E` with a path in `E` starting at it whose
image under `p` is constant. It is the relative mapping path object of `𝟙 E` over `p`. -/
abbrev paths := Labelled.RelativePath.obj p (𝟙 E)

/-- The pair of endpoints of a vertical path, in the fibre product `E ×_B E`. -/
def endpoints : paths p ⟶ pullback p p :=
  pullback.lift (source p (𝟙 E)) (target p (𝟙 E)) (by rw [target_over, Category.id_comp])

@[reassoc (attr := simp)]
theorem endpoints_fst : endpoints p ≫ pullback.fst p p = source p (𝟙 E) :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem endpoints_snd : endpoints p ≫ pullback.snd p p = target p (𝟙 E) :=
  pullback.lift_snd ..

/-- For a Kan fibration `p`, the endpoint map of vertical paths has the right lifting property
against every anodyne extension. -/
theorem endpoints_lifts [Fibration p] {T U : SSet.{u}} {i : T ⟶ U}
    (hi : anodyneExtensions i) : HasLiftingProperty i (endpoints p) := by
  refine ⟨fun {s t} sq ↦ ?_⟩
  let a := t ≫ pullback.fst p p
  let b := t ≫ pullback.snd p p
  have hab : a ≫ p = b ≫ p := by
    simp only [a, b, Category.assoc, pullback.condition]
  have hs : s ≫ source p (𝟙 E) = i ≫ a := by
    rw [← endpoints_fst, ← Category.assoc, sq.w, Category.assoc]
  have ht : s ≫ target p (𝟙 E) = i ≫ b := by
    rw [← endpoints_snd, ← Category.assoc, sq.w, Category.assoc]
  let H := s ▷ Δ[1] ≫ trace p (𝟙 E)
  have h₀ : ι₀ ≫ H = i ≫ a := by
    dsimp only [H]
    rw [ι₀_comp_assoc, trace_zero, Category.comp_id, hs]
  have h₁ : ι₁ ≫ H = i ≫ b := by
    dsimp only [H]
    rw [ι₁_comp_assoc]
    exact ht
  have ho : H ≫ p = fst _ _ ≫ i ≫ b ≫ p := by
    dsimp only [H]
    rw [Category.assoc, trace_over, whiskerRight_fst_assoc,
      Category.id_comp, ← Category.assoc s, hs, Category.assoc i, hab]
  obtain ⟨K, k₀, k₁, ko, kh⟩ := Labelled.RelativePath.fillCylinder hi p a b hab H h₀ h₁ ho
  let l := Labelled.RelativePath.mk (q := p) (f := 𝟙 E) a K (by rw [k₀, Category.comp_id])
    (by rw [ko, Category.id_comp, hab])
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply Labelled.RelativePath.ext
    · rw [Category.assoc, show l ≫ source p (𝟙 E) = a from mk_source, hs]
    · rw [comp_whiskerRight_assoc, show l ▷ Δ[1] ≫ trace p (𝟙 E) = K from mk_trace, kh]
  · apply pullback.hom_ext
    · rw [Category.assoc, endpoints_fst]
      exact mk_source
    · rw [Category.assoc, endpoints_snd]
      exact mk_target.trans k₁

/-- For a Kan fibration `p`, the endpoint map of vertical paths is a Kan fibration. -/
theorem endpoints_fibration [Fibration p] : Fibration (endpoints p) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  exact endpoints_lifts p (fun _ _ q hq ↦ (modelCategoryQuillen.fibration_iff q).mp
    ((HomotopicalAlgebra.fibration_iff q).mpr hq) _ hi)

end SimplicialHoTT.Vertical
