/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Univalence.FamilyFormers
import SimplicialHoTT.Univalence.MixedSections

/-!
# HoTTLean's mixed-level bi-inverse type

For `f : A → B` with `A` in the higher and `B` in the lower universe, the
final section law still lives in the lower universe. Use the heterogeneous
Σ only at this innermost binder. Both choices of inverse are retained.

Let `L` be a pair of Kan levels (`KanLevelPair`). Over the presheaf `pairs` of a higher type `A`
and a lower type `B`, the families `forward`, `inverse₁`, `inverse₂`, `leftLaw` and `rightLaw`
give the types of `f : A → B`, of the inverses `g h : B → A`, and of the section laws
`Π a, Id(g (f a), a)` in the higher universe and `Π b, Id(f (h b), b)` in the lower one. Their
iterated Σ-type `isEquiv` collects `g`, `h` and the two section laws: the type of bi-inverse data
for `f`. Its terms decode to bi-inverse data over the context for the decoded map of `f`.

`Levels` fixes two classifiers at inaccessible cutoffs `κ ≤ μ`. They form a pair of Kan levels
(`Levels.toKanLevelPair`), and the constructions for `Levels` are those of that pair.

## Main definitions

* `KanLevelPair.isEquiv`: the mixed-level type of bi-inverse data, as a family over function
  terms.
* `KanLevelPair.isEquivCode`: its code for a function term `f : A → B`.
* `KanLevelPair.readIsEquiv`: terms of `isEquivCode A B f` correspond to bi-inverse data for the
  map decoded from `f`.
* `Levels`: classifiers at two inaccessible cutoffs `κ ≤ μ`.
* `Levels.toKanLevelPair`: the two classifiers as a pair of Kan levels.
* `Levels.isEquiv`, `Levels.isEquivCode`, `Levels.readIsEquiv`: the same for `Levels`.

## Main results

* `KanLevelPair.isEquivCode_subst`: the type of bi-inverse data commutes with substitution.
* `Levels.isEquivCode_subst`: the same for `Levels`.
-/

noncomputable section
open CategoryTheory Opposite SimplicialHoTT.ClanPresentation
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace KanLevelPair
variable (L : KanLevelPair.{v}) {Γ Δ : Kan.{v}}

/-- The presheaf of pairs of a higher type and a lower type over each Kan context. -/
def pairs : Kan.{v}ᵒᵖ ⥤ Type v where
  obj Γ := L.high.Ty Γ.unop × L.low.Ty Γ.unop
  map σ := ↾fun ab => (σ.unop ≫ ab.1, σ.unop ≫ ab.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.id_comp _) (Category.id_comp _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.assoc ..) (Category.assoc ..)

/-- The function type `A → B` over a pair `(A, B)` of a higher type and a lower type. -/
def forward : Family L.high.model L.pairs where
  code ab := L.high.arr L.low L.down ab.1 ab.2
  naturality σ _ := L.high.arr_subst L.low L.down _ _ σ

/-- The function type `B → A` over a function `f : A → B`: the type of the first inverse `g`. -/
def inverse₁ : Family L.high.model L.forward.Tm where
  code x := L.low.arr L.high L.up x.1.2 x.1.1
  naturality σ _ := L.low.arr_subst L.high L.up _ _ σ

/-- The function type `B → A` over a function `f : A → B` and a first inverse `g`: the type of
the second inverse `h`. -/
def inverse₂ := L.inverse₁.pull L.inverse₁.proj

end KanLevelPair

namespace FibrantDisplay
open Model.UnstructuredUniverse
variable (D F : FibrantDisplay.{v}) {G : FibrantDisplay.{v}}
    (P : PolymorphicPi D.model F.model G.model) (Q : PolymorphicPi F.model D.model G.model)
    {Γ Δ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ)

/-- The composite of the maps decoded from `f : A → B` and `g : B → A`, that is `g ∘ f`, as a
self-map of `Γ.A` over `Γ`. -/
def composite (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A)) : D.Map D A A :=
  ⟨(D.readMap F P A B f).val ≫ (F.readMap D Q B A g).val, by
    rw [Category.assoc, (F.readMap D Q B A g).property, (D.readMap F P A B f).property]⟩

lemma composite_subst (σ : Δ ⟶ Γ)
    (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A))
    (f' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (g' : G.Tm (F.arr D Q (σ ≫ B) (σ ≫ A)))
    (hf : f'.val = σ ≫ f.val) (hg : g'.val = σ ≫ g.val) :
    (D.composite F P Q _ _ f' g').val ≫ D.wk A σ =
      D.wk A σ ≫ (D.composite F P Q A B f g).val := by
  dsimp only [composite]
  rw [Category.assoc, F.readMap_subst D Q B A σ g g' hg, ← Category.assoc,
    D.readMap_subst F P A B σ f f' hf, Category.assoc]

end FibrantDisplay

namespace KanLevelPair
variable (L : KanLevelPair.{v}) {Γ Δ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

/-- The left section law `Π a, Id(g (f a), a)`, in the higher universe, over `f`, `g` and `h`. -/
def leftLaw : Family L.high.model L.inverse₂.Tm where
  code z := L.high.sectionCode L.high_formers z.1.1.1.1
    (L.high.composite L.low L.down L.up _ _ z.1.1.2 z.1.2)
  naturality σ z := L.high.sectionCode_subst L.high_formers _ _ σ _
    (L.high.composite_subst L.low L.down L.up _ _ σ z.1.1.2 z.1.2
      (L.forward.reindex σ z.1.1.2) (L.inverse₁.reindex σ z.1.2) rfl rfl)

/-- The right section law `Π b, Id(f (h b), b)`, in the lower universe, over `f`, `g` and `h`. -/
def rightLaw : Family L.low.model L.inverse₂.Tm where
  code z := L.low.sectionCode L.low_formers z.1.1.1.2
    (L.low.composite L.high L.up L.down _ _ z.2 z.1.1.2)
  naturality σ z := L.low.sectionCode_subst L.low_formers _ _ σ _
    (L.low.composite_subst L.high L.up L.down _ _ σ z.2 z.1.1.2
      (L.inverse₂.reindex σ z.2) (L.forward.reindex σ z.1.1.2) rfl rfl)

/-- Both section laws: the Σ-type of the left law and the right law, in the higher universe. -/
def laws := L.leftLaw.sigma (L.rightLaw.pull L.leftLaw.proj) L.mixed
/-- The second inverse with both section laws: `Σ h, laws`, over `f` and `g`. -/
def secondInverse := L.inverse₂.sigma L.laws L.same
/-- The mixed-level type of bi-inverse data `Σ g, Σ h, laws` over a function `f : A → B`. -/
def isEquiv := L.inverse₁.sigma L.secondInverse L.same

/-- The code of the function type `A → B` from a higher type to a lower type. -/
abbrev arrow := L.high.arr L.low L.down A B
/-- The code of the function type `B → A` from a lower type to a higher type. -/
abbrev back := L.low.arr L.high L.up B A
/-- Function terms of `A → B` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`. -/
abbrev read := L.high.readMap L.low L.down A B
/-- Function terms of `B → A` correspond to maps `Γ.B ⟶ Γ.A` over `Γ`. -/
abbrev readBack := L.low.readMap L.high L.up B A

variable (f : L.high.Tm (L.arrow A B))

/-- The code of the mixed-level type of bi-inverse data for a function term `f : A → B`. -/
abbrev isEquivCode := L.isEquiv.code ⟨(A, B), f⟩

/-- The four fields of the mixed-level type of bi-inverse data for `f`, before decoding: the two
inverses `g` and `h`, the left section law in the higher universe and the right section law in
the lower universe. -/
abbrev Fields :=
  Σ g : L.high.Tm (L.back A B), Σ h : L.high.Tm (L.back A B),
    Σ _ : L.high.Tm
      (L.high.sectionCode L.high_formers A (L.high.composite L.low L.down L.up A B f g)),
      L.low.Tm (L.low.sectionCode L.low_formers B (L.low.composite L.high L.up L.down B A h f))

/-- Terms of the mixed-level type of bi-inverse data for `f` correspond to its four fields, by
the three Σ-types. -/
def unpack : L.high.Tm (L.isEquivCode A B f) ≃ L.Fields A B f :=
  (L.inverse₁.sigmaEquiv L.secondInverse L.same ⟨(A, B), f⟩).trans
    (Equiv.sigmaCongrRight fun g =>
      (L.inverse₂.sigmaEquiv L.laws L.same ⟨⟨(A, B), f⟩, g⟩).trans
        (Equiv.sigmaCongrRight fun h =>
          L.leftLaw.sigmaEquiv (L.rightLaw.pull L.leftLaw.proj) L.mixed ⟨⟨⟨(A, B), f⟩, g⟩, h⟩))

open SimplicialHoTT.Labelled (SliceHomotopy BiInverse)

/-- Bi-inverse data over `Γ` for a map `m : Γ.A ⟶ Γ.B`, rearranged: two maps `g h : Γ.B ⟶ Γ.A`
over `Γ` with homotopies over `Γ` from `g ∘ m` and from `m ∘ h` to the identities. -/
def biData (m : L.high.Map L.low A B) :
    (Σ g : L.low.Map L.high B A, Σ h : L.low.Map L.high B A,
      Σ _ : SliceHomotopy (L.high.pairMap A) (L.high.pairMap A) (m.val ≫ g.val) (𝟙 _),
        SliceHomotopy (L.low.pairMap B) (L.low.pairMap B) (h.val ≫ m.val) (𝟙 _)) ≃
      BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val where
  toFun z := ⟨m.property, z.1.val, z.1.property, z.2.2.1, z.2.1.val, z.2.1.property, z.2.2.2⟩
  invFun w := ⟨⟨w.leftInv, w.leftInv_over⟩, ⟨w.rightInv, w.rightInv_over⟩, w.left, w.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The four fields for `f` correspond to bi-inverse data over `Γ` for the map decoded from `f`:
decode both inverses as maps and both section laws as homotopies. -/
def readFields : L.Fields A B f ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  Equiv.trans (Equiv.sigmaCongr (L.readBack A B) fun g =>
    Equiv.sigmaCongr (L.readBack A B) fun h =>
      Equiv.sigmaCongr (L.high.readSection L.high_formers A
        (L.high.composite L.low L.down L.up A B f g)) fun _ =>
        L.low.readSection L.low_formers B (L.low.composite L.high L.up L.down B A h f))
    (L.biData A B (L.read A B f))

/-- Terms of the mixed-level type of bi-inverse data for `f` correspond to bi-inverse data over
`Γ` for the map decoded from `f`. This is an equivalence of witness types, with no truncation. -/
def readIsEquiv : L.high.Tm (L.isEquivCode A B f) ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  (L.unpack A B f).trans (L.readFields A B f)

/-- The type of bi-inverse data commutes with substitution. -/
theorem isEquivCode_subst (σ : Δ ⟶ Γ) :
    L.isEquivCode (σ ≫ A) (σ ≫ B) (L.forward.reindex σ (p := (A, B)) f) =
      σ ≫ L.isEquivCode A B f :=
  L.isEquiv.naturality σ ⟨(A, B), f⟩

end KanLevelPair

/-- Two universe levels: classifiers at inaccessible cutoffs `κ ≤ μ`. -/
structure Levels where
  /-- The lower cutoff. -/
  κ : Cardinal.{v}
  /-- The higher cutoff. -/
  μ : Cardinal.{v}
  /-- The lower cutoff is inaccessible. -/
  hκ : κ.IsInaccessible
  /-- The higher cutoff is inaccessible. -/
  hμ : μ.IsInaccessible
  /-- The lower cutoff is at most the higher one. -/
  le : κ ≤ μ
  /-- The classifier of the lower universe. -/
  low : Classifier κ
  /-- The classifier of the higher universe. -/
  high : Classifier μ

namespace Levels
variable (L : Levels.{v}) {Γ Δ : Kan.{v}}

/-- Π-types from a higher type to a lower family, in the higher universe. -/
abbrev down := L.high.pi L.low L.high L.hμ le_rfl L.le
/-- Π-types from a lower type to a higher family, in the higher universe. -/
abbrev up := L.low.pi L.high L.high L.hμ L.le le_rfl
/-- Σ-types of a higher type and a lower family, in the higher universe. -/
abbrev mixed := L.high.sigma L.low L.high L.hμ le_rfl L.le
/-- Σ-types within the higher universe. -/
abbrev same := L.high.sigma L.high L.high L.hμ le_rfl le_rfl

/-- The two classifiers as a pair of levels, with the Π- and Σ-types of `Classifier.kanFormers`
within each level and from either level into the higher one. -/
def toKanLevelPair : KanLevelPair.{v} where
  low := L.low.toKanLevel L.hκ
  high := L.high.toKanLevel L.hμ
  low_formers := L.low.kanFormers L.low L.low L.hκ le_rfl le_rfl
  high_formers := L.high.kanFormers L.high L.high L.hμ le_rfl le_rfl
  down_formers := L.high.kanFormers L.low L.high L.hμ le_rfl L.le
  up_formers := L.low.kanFormers L.high L.high L.hμ L.le le_rfl

-- Definitionally `L.toKanLevelPair.pairs`, but stated with the types of the classifiers: the
-- elaborator unfolds `pairs` to type a pair `(A, B)`, as in `isEquivCode_subst`.
/-- The presheaf of pairs of a higher type and a lower type over each Kan context. -/
def pairs : Kan.{v}ᵒᵖ ⥤ Type v where
  obj Γ := L.high.Ty Γ.unop × L.low.Ty Γ.unop
  map σ := ↾fun ab => (σ.unop ≫ ab.1, σ.unop ≫ ab.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.id_comp _) (Category.id_comp _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.assoc ..) (Category.assoc ..)

/-- The function type `A → B` over a pair `(A, B)` of a higher type and a lower type. -/
def forward : Family L.high.model L.pairs :=
  L.toKanLevelPair.forward

/-- The function type `B → A` over a function `f : A → B`: the type of the first inverse `g`. -/
def inverse₁ : Family L.high.model L.forward.Tm :=
  L.toKanLevelPair.inverse₁

/-- The function type `B → A` over a function `f : A → B` and a first inverse `g`: the type of
the second inverse `h`. -/
def inverse₂ := L.inverse₁.pull L.inverse₁.proj

end Levels

namespace Classifier
open Model.UnstructuredUniverse
variable {κ μ ν : Cardinal.{v}} (D : Classifier κ) (F : Classifier μ) {G : Classifier ν}
    (P : PolymorphicPi D.model F.model G.model) (Q : PolymorphicPi F.model D.model G.model)
    {Γ Δ : Kan.{v}} (A : D.Ty Γ) (B : F.Ty Γ)

/-- The composite of the maps decoded from `f : A → B` and `g : B → A`, that is `g ∘ f`, as a
self-map of `Γ.A` over `Γ`. -/
def composite (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A)) : D.Map D A A :=
  D.toFibrantDisplay.composite F.toFibrantDisplay P Q A B f g

lemma composite_subst (σ : Δ ⟶ Γ)
    (f : G.Tm (D.arr F P A B)) (g : G.Tm (F.arr D Q B A))
    (f' : G.Tm (D.arr F P (σ ≫ A) (σ ≫ B))) (g' : G.Tm (F.arr D Q (σ ≫ B) (σ ≫ A)))
    (hf : f'.val = σ ≫ f.val) (hg : g'.val = σ ≫ g.val) :
    (D.composite F P Q _ _ f' g').val ≫ D.wk A σ =
      D.wk A σ ≫ (D.composite F P Q A B f g).val :=
  D.toFibrantDisplay.composite_subst F.toFibrantDisplay P Q A B σ f g f' g' hf hg

end Classifier

namespace Levels
variable (L : Levels.{v}) {Γ Δ : Kan.{v}} (A : L.high.Ty Γ) (B : L.low.Ty Γ)

/-- The left section law `Π a, Id(g (f a), a)`, in the higher universe, over `f`, `g` and `h`. -/
def leftLaw : Family L.high.model L.inverse₂.Tm :=
  L.toKanLevelPair.leftLaw

/-- The right section law `Π b, Id(f (h b), b)`, in the lower universe, over `f`, `g` and `h`. -/
def rightLaw : Family L.low.model L.inverse₂.Tm :=
  L.toKanLevelPair.rightLaw

/-- Both section laws: the Σ-type of the left law and the right law, in the higher universe. -/
def laws := L.leftLaw.sigma (L.rightLaw.pull L.leftLaw.proj) L.mixed
/-- The second inverse with both section laws: `Σ h, laws`, over `f` and `g`. -/
def secondInverse := L.inverse₂.sigma L.laws L.same
/-- The mixed-level type of bi-inverse data `Σ g, Σ h, laws` over a function `f : A → B`. -/
def isEquiv := L.inverse₁.sigma L.secondInverse L.same

/-- The code of the function type `A → B` from a higher type to a lower type. -/
abbrev arrow := L.high.arr L.low L.down A B
/-- The code of the function type `B → A` from a lower type to a higher type. -/
abbrev back := L.low.arr L.high L.up B A
/-- Function terms of `A → B` correspond to maps `Γ.A ⟶ Γ.B` over `Γ`. -/
abbrev read := L.high.readMap L.low L.down A B
/-- Function terms of `B → A` correspond to maps `Γ.B ⟶ Γ.A` over `Γ`. -/
abbrev readBack := L.low.readMap L.high L.up B A

variable (f : L.high.Tm (L.arrow A B))

/-- The code of the mixed-level type of bi-inverse data for a function term `f : A → B`. -/
abbrev isEquivCode := L.isEquiv.code ⟨(A, B), f⟩

/-- The four fields of the mixed-level type of bi-inverse data for `f`, before decoding: the two
inverses `g` and `h`, the left section law in the higher universe and the right section law in
the lower universe. -/
abbrev Fields :=
  Σ g : L.high.Tm (L.back A B), Σ h : L.high.Tm (L.back A B),
    Σ _ : L.high.Tm (L.high.sectionCode L.hμ A (L.high.composite L.low L.down L.up A B f g)),
      L.low.Tm (L.low.sectionCode L.hκ B (L.low.composite L.high L.up L.down B A h f))

/-- Terms of the mixed-level type of bi-inverse data for `f` correspond to its four fields, by
the three Σ-types. -/
def unpack : L.high.Tm (L.isEquivCode A B f) ≃ L.Fields A B f :=
  L.toKanLevelPair.unpack A B f

open SimplicialHoTT.Labelled (SliceHomotopy BiInverse)

/-- Bi-inverse data over `Γ` for a map `m : Γ.A ⟶ Γ.B`, rearranged: two maps `g h : Γ.B ⟶ Γ.A`
over `Γ` with homotopies over `Γ` from `g ∘ m` and from `m ∘ h` to the identities. -/
def biData (m : L.high.Map L.low A B) :
    (Σ g : L.low.Map L.high B A, Σ h : L.low.Map L.high B A,
      Σ _ : SliceHomotopy (L.high.pairMap A) (L.high.pairMap A) (m.val ≫ g.val) (𝟙 _),
        SliceHomotopy (L.low.pairMap B) (L.low.pairMap B) (h.val ≫ m.val) (𝟙 _)) ≃
      BiInverse (L.high.pairMap A) (L.low.pairMap B) m.val :=
  L.toKanLevelPair.biData A B m

/-- The four fields for `f` correspond to bi-inverse data over `Γ` for the map decoded from `f`:
decode both inverses as maps and both section laws as homotopies. -/
def readFields : L.Fields A B f ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  L.toKanLevelPair.readFields A B f

/-- Terms of the mixed-level type of bi-inverse data for `f` correspond to bi-inverse data over
`Γ` for the map decoded from `f`. This is an equivalence of witness types, with no truncation. -/
def readIsEquiv : L.high.Tm (L.isEquivCode A B f) ≃
    BiInverse (L.high.pairMap A) (L.low.pairMap B) (L.read A B f).val :=
  L.toKanLevelPair.readIsEquiv A B f

theorem isEquivCode_subst (σ : Δ ⟶ Γ) :
    L.isEquivCode (σ ≫ A) (σ ≫ B) (L.forward.reindex σ (p := (A, B)) f) =
      σ ≫ L.isEquivCode A B f :=
  L.toKanLevelPair.isEquivCode_subst A B f σ

end Levels
end SimplicialHoTT
