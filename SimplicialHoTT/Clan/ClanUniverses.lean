/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Clan.PiClan

/-!
# Algebraic universes in a Π-clan

Hua–Xu, Definitions 2.1 and 4.1, for a Π-clan presented in an ambient category. A universe
(Definition 2.1) is a map `tp : Tm ⟶ Ty` with a chosen pullback `Γ.A` of `tp` along every type
`A : Γ ⟶ Ty`, and it is algebraic for a class `R` of displays when `tp` is in `R`
(Definition 4.1). For a Π-clan presented in an ambient category with pullbacks (`Clan/PiClan`),
every display `p : X ⟶ Y` into a context gives an algebraic universe on the full subcategory of
contexts, whose extensions are the ambient chosen pullbacks of `p` (`PiClan.asUniverse`); the maps
it classifies are exactly the maps between contexts whose underlying ambient maps are pullbacks
of `p` (`PiClan.classified_iff`).

"Algebraic" has Hua and Xu's meaning here: an `AlgebraicUniverse` is a display with chosen
pullbacks, without an algebra structure (for instance for the monad of an algebraic weak
factorization system), and this library does not construct Hua and Xu's algebraic identity types
(Definition 4.7). An `AlgebraicUniverse R` carries the same data as a `Model.StructuredUniverse R`,
both this package's (`NaturalModel/PolynomialCore`) and that of HoTTLean pull request #178;
`docs/PR178.md` records the correspondence with that pull request.

## Main definitions

* `AlgebraicUniverse`: a display with a chosen pullback along every map into its base.
* `Classified`: a map is a pullback of the projection of an algebraic universe.
* `PiClan.asUniverse`: the algebraic universe of a display into a context.

## Main results

* `PiClan.classified_iff`: the maps classified by `PiClan.asUniverse p` are the pullbacks of `p`.

## References

* Hua and Xu, *Polynomial Functors in π-clans for the Semantics of Type Theory*,
  arXiv:2602.05689, Definitions 2.1, 4.1 and 4.7.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace SimplicialHoTT.ClanPresentation
universe u v
variable {C : Type u} [Category.{v} C]

/-- An algebraic universe for a class `R` of displays: a display `tp : Tm ⟶ Ty` with a chosen
pullback of `tp` along every map `A : Γ ⟶ Ty`, the context extension `Γ.A`. When `R` is the class
of displays of a π-clan, this is an algebraic universe in the sense of Hua and Xu
(Definition 4.1). No algebra structure on `tp` is part of the data. -/
structure AlgebraicUniverse (R : MorphismProperty C) where
  /-- The object of terms. -/
  Tm : C
  /-- The object of types. -/
  Ty : C
  /-- The projection sending a term to its type. -/
  tp : Tm ⟶ Ty
  /-- The projection is a display. -/
  display : R tp
  /-- The chosen context extension `Γ.A` of `Γ` by a type `A`. -/
  ext {Γ : C} (A : Γ ⟶ Ty) : C
  /-- The variable of the extension, a term of type `A` over `Γ.A`. -/
  var {Γ : C} (A : Γ ⟶ Ty) : ext A ⟶ Tm
  /-- The projection `Γ.A ⟶ Γ` of the extension. -/
  disp {Γ : C} (A : Γ ⟶ Ty) : ext A ⟶ Γ
  /-- The chosen square is a pullback of `tp` along `A`. -/
  cartesian {Γ : C} (A : Γ ⟶ Ty) : IsPullback (var A) (disp A) tp A

/-- A map `p : E ⟶ B` is classified by `U` when it is a pullback of `U.tp` along some map
`B ⟶ U.Ty`. Only the existence of the square is asserted. -/
def Classified {R : MorphismProperty C} (U : AlgebraicUniverse R)
    {E B : C} (p : E ⟶ B) : Prop :=
  ∃ (χ : B ⟶ U.Ty) (t : E ⟶ U.Tm), IsPullback t p U.tp χ

namespace PiClan
variable [HasPullbacks C] [HasTerminal C] {R : MorphismProperty C} {O : ObjectProperty C}
    (M : PiClan R O) {X Y : C} (p : X ⟶ Y) (hY : O Y) (hp : R p)

/-- The algebraic universe on the contexts given by a display `p : X ⟶ Y` into a context `Y`.
Use the ambient chosen pullback, whose total object is a context. -/
def asUniverse (M : PiClan R O) (p : X ⟶ Y) (hY : O Y) (hp : R p) :
    AlgebraicUniverse (arrows R O) where
  Tm := ⟨X, M.domain hY hp⟩
  Ty := ⟨Y, hY⟩
  tp := ObjectProperty.homMk p
  display := hp
  ext {Γ} A := ⟨pullback p A.hom,
    M.domain Γ.property (M.baseChange (IsPullback.of_hasPullback _ _) hp)⟩
  var A := ObjectProperty.homMk (pullback.fst p A.hom)
  disp A := ObjectProperty.homMk (pullback.snd p A.hom)
  cartesian A := IsPullback.of_map_of_faithful O.ι (IsPullback.of_hasPullback p A.hom)

-- Unifies implicit arguments at default transparency, as Lean did before this option.
set_option backward.isDefEq.respectTransparency false in
/-- A map between contexts is classified by `asUniverse p` exactly when its underlying ambient map
is a pullback of `p`. -/
theorem classified_iff {E B : O.FullSubcategory} (q : E ⟶ B) :
    Classified (M.asUniverse p hY hp) q ↔
      ∃ (χ : B.obj ⟶ Y) (t : E.obj ⟶ X), IsPullback t q.hom p χ := by
  constructor
  · rintro ⟨χ, t, h⟩
    let U := M.asUniverse p hY hp
    let e := (U.cartesian χ).isoIsPullback _ _ h
    refine ⟨χ.hom, t.hom, ?_⟩
    have H : IsPullback (O.ι.map (U.var χ)) (O.ι.map (U.disp χ)) p χ.hom :=
      IsPullback.of_hasPullback p χ.hom
    refine H.of_iso (O.ι.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (fun a => a.hom) ((U.cartesian χ).isoIsPullback_hom_fst _ _ h).symm
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (fun a => a.hom) ((U.cartesian χ).isoIsPullback_hom_snd _ _ h).symm
    · simp
    · simp
  · rintro ⟨χ, t, h⟩
    exact ⟨ObjectProperty.homMk χ, ObjectProperty.homMk t, IsPullback.of_map_of_faithful O.ι h⟩

end PiClan

end SimplicialHoTT.ClanPresentation
