/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT

/-!
# The proposal: generating lifts and displays

Tests for the six headline theorems of the proposal modules: discrete chosen fillers against the
two Kan–Quillen generating families, their restriction from `I + J` to `J`, and Kan displays.
Everything is in universe `0`. Both directions of each equivalence are used. The Kan complex
`𝕊`, written `nerve (SingleObj (Multiplicative ℤ))` below, is the nerve of `ℤ` as a one-object
groupoid, a model of the circle.

* `SimplicialHoTT.SimplicialLifts.horns_iff`: horn fillers built by hand for the identity of
  `Δ[1]` give a Kan fibration (`.mp`); the map from `𝕊` to the terminal object has chosen horn
  fillers (`.mpr`).
* `SimplicialHoTT.SimplicialLifts.boundaries_iff` and `.enlarged_iff`: fillers built by hand for
  the identity of `Δ[1]` give a trivial fibration (`.mp`). The evaluation at the start of the
  path object of `𝕊`, a trivial fibration that is not an isomorphism, has chosen fillers
  (`.mpr`).
* `SimplicialHoTT.SimplicialLifts.restrictToHorns_forget` and `.restrictToHorns_filler`: the
  identity of `Δ[1]` with its fillers against `I + J`, the horn `Λ[1, 0] ⊆ Δ[1]`, and the square
  from that horn whose bottom map is the identity.
* `SimplicialHoTT.ClanPresentation.display_iff`: the map from `𝕊` to the terminal object as a
  map of Kan complexes (`.mp`), and the identity of `𝕊` with fillers built by hand (`.mpr`).

## Hypotheses left as variables

None, for each of the six theorems: every argument and hypothesis is a concrete term. None of
the theorems has a cardinal hypothesis.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
  SimplicialHoTT.SimplicialLifts SimplicialHoTT.ClanPresentation
open scoped Simplicial SSet.modelCategoryQuillen

/-! ### `horns_iff`

For `.mp`, the identity of `Δ[1]`: the diagonal of each square is its bottom map. For `.mpr`, the
map from `𝕊` to the terminal object, a Kan fibration since `𝕊` is a Kan complex. -/

example : Fibration (𝟙 (Δ[1] : SSet.{0})) :=
  (horns_iff (Arrow.mk (𝟙 Δ[1]))).mp ⟨fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩

example :
    Nonempty (Choices horns (Arrow.mk (terminal.from (nerve (SingleObj (Multiplicative ℤ)))))) :=
  (horns_iff _).mpr
    (inferInstance : Fibration (terminal.from (nerve (SingleObj (Multiplicative ℤ)))))

/-! ### `boundaries_iff`

For `.mp`, the identity of `Δ[1]` as in the previous group. For `.mpr`, the evaluation at the
start of the path object of `𝕊`, whose points are a point of `𝕊` and an edge from it. It has the
right lifting property against all monomorphisms by `RelativePath.source_rlp`. -/

example : trivialFibrations SSet.{0} (𝟙 Δ[1]) :=
  (boundaries_iff (Arrow.mk (𝟙 Δ[1]))).mp
    ⟨fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩

example : Nonempty (Choices boundaries (Arrow.mk (SimplicialHoTT.Labelled.RelativePath.source
    (terminal.from (nerve (SingleObj (Multiplicative ℤ)))) (𝟙 _)))) :=
  (boundaries_iff _).mpr (by
    rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
    exact SimplicialHoTT.Labelled.RelativePath.source_rlp _ _)

/-! ### `enlarged_iff`

The two instances of the previous group, against the enlarged generators `I + J`. -/

example : trivialFibrations SSet.{0} (𝟙 Δ[1]) :=
  (enlarged_iff (Arrow.mk (𝟙 Δ[1]))).mp
    ⟨fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩

example : Nonempty (Choices enlarged (Arrow.mk (SimplicialHoTT.Labelled.RelativePath.source
    (terminal.from (nerve (SingleObj (Multiplicative ℤ)))) (𝟙 _)))) :=
  (enlarged_iff _).mpr (by
    rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
    exact SimplicialHoTT.Labelled.RelativePath.source_rlp _ _)

/-! ### `restrictToHorns_forget`

Evaluated at the identity of `Δ[1]` equipped with fillers against `I + J`, each diagonal being
the bottom map of its square. -/

example :
    (restrictToHorns ⋙ Equipped.forget horns).obj (⟨Arrow.mk (𝟙 (Δ[1] : SSet.{0})),
      fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩ : Equipped enlarged) =
    (Equipped.forget enlarged).obj
      ⟨Arrow.mk (𝟙 Δ[1]), fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩ :=
  Functor.congr_obj restrictToHorns_forget _

/-! ### `restrictToHorns_filler`

The equipped identity of the previous group, the horn index `⟨0, 0⟩` of `Λ[1, 0] ⊆ Δ[1]`, and
the square from that horn with top map its inclusion and bottom map the identity of `Δ[1]`. -/

example :
    ((restrictToHorns.obj ⟨Arrow.mk (𝟙 (Δ[1] : SSet.{0})),
        fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩).lifts ⟨0, 0⟩
      (Arrow.homMk Λ[1, 0].ι (𝟙 Δ[1]))).l =
    ((⟨Arrow.mk (𝟙 Δ[1]), fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩ :
      Equipped enlarged).lifts (.inr ⟨0, 0⟩) (Arrow.homMk Λ[1, 0].ι (𝟙 Δ[1]))).l :=
  restrictToHorns_filler _ _ _

/-! ### `display_iff`

For `.mp`, the map from `𝕊` to the terminal object as a map of Kan complexes. For `.mpr`, the
identity of `𝕊` with each diagonal the bottom map of its square. -/

example :
    Nonempty (Choices horns (Arrow.mk (terminal.from (nerve (SingleObj (Multiplicative ℤ)))))) :=
  (display_iff (E := ⟨nerve (SingleObj (Multiplicative ℤ)), nerve.kanComplex⟩)
    (B := ⟨⊤_ SSet, (inferInstance : SSet.KanComplex (⊤_ SSet))⟩)
    (ObjectProperty.homMk (terminal.from _))).mp
      (mem_fibrations (terminal.from (nerve (SingleObj (Multiplicative ℤ)))))

example : KanDisplay (𝟙 (⟨nerve (SingleObj (Multiplicative ℤ)), nerve.kanComplex⟩ : Kan)) :=
  (display_iff _).mpr ⟨fun _ s ↦ ⟨s.right, by simpa using s.w.symm, by simp⟩⟩
