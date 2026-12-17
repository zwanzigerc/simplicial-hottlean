import HoTTLean.Model.Unstructured.UnstructuredUniverse
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Polynomial functors from the universal pair

HoTTLean's `StructuredUniverse` with its docstring (branch TYPES2026 at
a9344e9fde264bcf375a0c5ea0f0d370080f9db7, `HoTTLean/Model/Structured/StructuredUniverse.lean`,
lines 17–22, Apache 2.0) and the part of its polynomial API in that file that the Π and Σ adapters
need. The names `Ptp` and `PtpEquiv` follow upstream and are defined here through `HasPolynomials`
(as is `compDom` in `Composition.lean`), because upstream's `UvPoly`
(`HoTTLean/ForMathlib/CategoryTheory/Polynomial.lean`) requires `[Category.{u} C]`. They use the
universal property directly so that hom universes can be smaller than object universes. The
simplicial instance supplies its representatives by the simplicial dependent product, with no global
LCCC hypothesis on Kan complexes.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
universe v u

namespace Model

/-- A natural model with support for dependent types (and nothing more).
The data is a natural transformation with representable fibers,
stored as a choice of representative for each fiber. -/
structure StructuredUniverse {Ctx : Type u} [Category Ctx] (R : MorphismProperty Ctx)
    extends UnstructuredUniverse Ctx where
  morphismProperty : R tp

end Model

namespace Model.StructuredUniverse

variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx}
  (M : StructuredUniverse R)

structure UniversalPair (X : Ctx) where
  obj : Ctx
  a : obj ⟶ M.Ty
  b : M.ext a ⟶ X
  pack {Γ : Ctx} (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) : Γ ⟶ obj
  first {Γ : Ctx} (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) : pack A B ≫ a = A
  second {Γ : Ctx} (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    M.substWk (pack A B) a A (first A B) ≫ b = B
  unique {Γ : Ctx} (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) (f : Γ ⟶ obj) (e : f ≫ a = A)
    (h : M.substWk f a A e ≫ b = B) : f = pack A B

class HasPolynomials (R : MorphismProperty Ctx) where
  pair (U : StructuredUniverse R) (X : Ctx) : UniversalPair U X

variable [HasPolynomials R]
abbrev generic (X : Ctx) := HasPolynomials.pair M X

omit [HasPolynomials R] in
theorem wk_comp {Γ Δ Θ : Ctx} (s : Θ ⟶ Δ) (f : Δ ⟶ Γ)
    (A : Γ ⟶ M.Ty) (B : Δ ⟶ M.Ty) (D : Θ ⟶ M.Ty)
    (e : f ≫ A = B) (d : s ≫ B = D) (c : (s ≫ f) ≫ A = D) :
    M.substWk (s ≫ f) A _ c = M.substWk s B _ d ≫ M.substWk f A _ e := by
  apply (M.disp_pullback A).hom_ext <;> simp

omit [HasPolynomials R] in
theorem wk_id {Γ : Ctx} (A : Γ ⟶ M.Ty) :
    M.substWk (𝟙 Γ) A A (Category.id_comp _) = 𝟙 _ := by
  apply (M.disp_pullback A).hom_ext <;> simp

def polyMap {X Y : Ctx} (g : X ⟶ Y) : (M.generic X).obj ⟶ (M.generic Y).obj :=
  (M.generic Y).pack (M.generic X).a ((M.generic X).b ≫ g)

@[simp, reassoc]
lemma polyMap_a {X Y : Ctx} (g : X ⟶ Y) :
    M.polyMap g ≫ (M.generic Y).a = (M.generic X).a :=
  (M.generic Y).first _ _

lemma polyMap_b {X Y : Ctx} (g : X ⟶ Y) :
    M.substWk (M.polyMap g) (M.generic Y).a _ (M.polyMap_a g) ≫ (M.generic Y).b =
    (M.generic X).b ≫ g := (M.generic Y).second _ _

def Ptp : Ctx ⥤ Ctx where
  obj X := (M.generic X).obj
  map f := M.polyMap f
  map_id X := by
    symm
    apply (M.generic X).unique _ _ _ (Category.id_comp _)
    simp [wk_id]
  map_comp {X Y Z} f g := by
    symm
    apply (M.generic Z).unique _ _ _ (by simp)
    rw [M.wk_comp _ _ _ _ _ (M.polyMap_a g) (M.polyMap_a f), Category.assoc,
      polyMap_b, ← Category.assoc, polyMap_b, Category.assoc]

namespace PtpEquiv

variable {Γ : Ctx} {X : Ctx}

def fst (AB : Γ ⟶ M.Ptp.obj X) : Γ ⟶ M.Ty :=
  AB ≫ (M.generic X).a

def snd (AB : Γ ⟶ M.Ptp.obj X) (A := fst M AB) (eq : fst M AB = A := by rfl) :
    M.ext A ⟶ X :=
  M.substWk AB (M.generic X).a A eq ≫ (M.generic X).b

def mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) : Γ ⟶ M.Ptp.obj X :=
  (M.generic X).pack A B

@[simp]
lemma fst_mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    fst M (mk M A B) = A := (M.generic X).first A B

@[simp]
lemma snd_mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    snd M (mk M A B) _ (fst_mk ..) = B := (M.generic X).second A B

variable {Δ : Ctx} {σ : Δ ⟶ Γ} {AB : Γ ⟶ M.Ptp.obj X}

theorem fst_comp_left (σ : Δ ⟶ Γ) : fst M (σ ≫ AB) = σ ≫ fst M AB :=
  Category.assoc ..

@[simp]
theorem fst_comp_right {Y} (σ : X ⟶ Y) : fst M (AB ≫ M.Ptp.map σ) = fst M AB :=
  (Category.assoc ..).trans (congrArg (AB ≫ ·) (M.polyMap_a σ))

theorem snd_comp_right {Y} (σ : X ⟶ Y) {A} (eq : fst M AB = A) :
    snd M (AB ≫ M.Ptp.map σ) _ (by simpa) = snd M AB _ eq ≫ σ := by
  unfold snd
  erw [M.wk_comp _ _ _ _ _ (M.polyMap_a σ) eq, Category.assoc, polyMap_b, Category.assoc]
  rfl

theorem snd_comp_left {A} (eqA : fst M AB = A) {σA} (eqσ : σ ≫ A = σA) :
    snd M (σ ≫ AB) σA (by simp [fst_comp_left, eqA, eqσ]) =
    (M.substWk σ _ _ eqσ) ≫ snd M AB _ eqA := by
  unfold snd
  erw [M.wk_comp _ _ _ _ _ eqA eqσ, Category.assoc]

theorem mk_comp_left {Δ Γ : Ctx} (M : StructuredUniverse R) (σ : Δ ⟶ Γ)
    {X : Ctx} (A : Γ ⟶ M.Ty) (σA) (eq : σ ≫ A = σA) (B : (M.ext A) ⟶ X) :
    σ ≫ mk M A B = mk M σA ((M.substWk σ A _ eq) ≫ B) := by
  apply (M.generic X).unique _ _ _ ((fst_comp_left M σ).trans (by rw [fst_mk, eq]))
  exact (snd_comp_left M (fst_mk M A B) eq).trans (by rw [snd_mk])

theorem mk_comp_right {Γ : Ctx} (M : StructuredUniverse R)
    {X Y : Ctx} (σ : X ⟶ Y) (A : Γ ⟶ M.Ty) (B : (M.ext A) ⟶ X) :
    mk M A B ≫ M.Ptp.map σ = mk M A (B ≫ σ) := by
  apply (M.generic Y).unique _ _ _ ((fst_comp_right M σ).trans (fst_mk M A B))
  exact (snd_comp_right M σ (fst_mk M A B)).trans (by rw [snd_mk])

theorem ext {AB AB' : Γ ⟶ M.Ptp.obj X} (A := fst M AB) (eq : fst M AB = A := by rfl)
    (h1 : fst M AB = fst M AB') (h2 : snd M AB A eq = snd M AB' A (h1 ▸ eq)) :
    AB = AB' :=
  ((M.generic X).unique _ _ _ eq h2).trans
    ((M.generic X).unique A (snd M AB' A (h1.symm.trans eq)) _ (h1.symm.trans eq) rfl).symm

theorem eta (AB : Γ ⟶ M.Ptp.obj X) : mk M (fst M AB) (snd M AB) = AB :=
  ((M.generic X).unique _ _ _ rfl rfl).symm

end PtpEquiv

@[reassoc]
theorem PtpEquiv.mk_map {Γ : Ctx} {X Y : Ctx}
    (A : Γ ⟶ M.Ty) (x : (M.ext A) ⟶ X) (α : X ⟶ Y) :
    mk M A x ≫ M.Ptp.map α = mk M A (x ≫ α) := mk_comp_right M α A x

end Model.StructuredUniverse
