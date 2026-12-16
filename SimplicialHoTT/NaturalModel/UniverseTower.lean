import SimplicialHoTT.NaturalModel.Russell

/-!
# Unbounded towers of Russell universe embeddings

Every finite prefix uses HoTTLean's own `UHomSeq`. Take the shortest prefix
containing the requested levels to define an operation on the tower. The
agreement lemmas allow the same operation to be computed in any longer prefix.
-/

noncomputable section
open CategoryTheory

namespace Model.UnstructuredUniverse

/-- One natural model at each level, with a chosen embedding into its successor. -/
structure Tower (Ctx : Type*) [Category Ctx] [ChosenTerminal Ctx] where
  obj : ℕ → UnstructuredUniverse Ctx
  step : ∀ i, UHom (obj i) (obj (i + 1))

namespace Tower

variable {Ctx : Type*} [Category Ctx] [ChosenTerminal Ctx] (s : Tower Ctx)

/-- The levels from 0 through n, with n successor embeddings. -/
abbrev truncate (n : ℕ) : UHomSeq Ctx where
  length := n
  objs i _ := s.obj i
  homSucc' i _ := s.step i

@[simp] theorem truncate_length (n : ℕ) : (s.truncate n).length = n := rfl

@[simp] theorem truncate_obj {n i : ℕ} (h : i < n + 1) :
    (s.truncate n)[i]'h = s.obj i := rfl

@[simp] theorem truncate_step {n i : ℕ} (h : i < n) :
    (s.truncate n).homSucc i h = s.step i := rfl

/-- Strictly increasing levels give a Russell universe embedding. -/
def hom (i j : ℕ) (ij : i < j := by omega) : UHom (s.obj i) (s.obj j) :=
  (s.truncate j).hom i j ij (Nat.lt_succ_self _)

theorem truncate_hom {n i j : ℕ} (ij : i < j) (jn : j ≤ n) :
    (s.truncate n).hom i j ij (Nat.lt_succ_of_le jn) = s.hom i j ij := by
  unfold hom
  unfold UHomSeq.hom
  by_cases h : i + 1 = j
  · subst j
    simp
  · simp only [h, ↓reduceDIte]
    exact congrArg (s.step i).comp (truncate_hom (i := i + 1) (by omega) jn)
termination_by j - i

@[simp] theorem hom_succ (i : ℕ) : s.hom i (i + 1) = s.step i := by
  unfold hom UHomSeq.hom
  simp

theorem hom_comp_trans {i j k : ℕ} (ij : i < j) (jk : j < k) :
    (s.hom i j ij).comp (s.hom j k jk) = s.hom i k (ij.trans jk) := by
  rw [← s.truncate_hom ij jk.le]
  exact (s.truncate k).hom_comp_trans i j k ij jk (Nat.lt_succ_self _)

/-- The underlying cartesian hom also makes sense at equal levels. -/
def homOfLe (i j : ℕ) (ij : i ≤ j := by omega) : Hom (s.obj i) (s.obj j) :=
  (s.truncate j).homOfLe i j ij (Nat.lt_succ_self _)

theorem truncate_homOfLe {n i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    (s.truncate n).homOfLe i j ij (Nat.lt_succ_of_le jn) = s.homOfLe i j ij := by
  unfold homOfLe UHomSeq.homOfLe
  rcases ij.eq_or_lt with h | h
  · subst j
    simp
  · simp only [h.ne, ↓reduceDIte]
    exact congrArg UHom.toHom (s.truncate_hom h jn)

@[simp] theorem homOfLe_refl (i : ℕ) : s.homOfLe i i = Hom.id (s.obj i) := by
  simp [homOfLe, UHomSeq.homOfLe]

theorem homOfLe_of_lt {i j : ℕ} (ij : i < j) :
    s.homOfLe i j ij.le = (s.hom i j ij).toHom := by
  simp [homOfLe, UHomSeq.homOfLe, ij.ne, hom]

theorem homOfLe_comp_trans {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    (s.homOfLe i j ij).comp (s.homOfLe j k jk) = s.homOfLe i k (ij.trans jk) := by
  rcases ij.eq_or_lt with rfl | h
  · simp [Hom.comp, Hom.id]
  rcases jk.eq_or_lt with rfl | h'
  · simp [Hom.comp, Hom.id]
  rw [s.homOfLe_of_lt h, s.homOfLe_of_lt h', s.homOfLe_of_lt (h.trans h')]
  exact congrArg UHom.toHom (s.hom_comp_trans h h')

variable {Γ Δ : Ctx}

def code (i : ℕ) (A : Γ ⟶ (s.obj i).Ty) : Γ ⟶ (s.obj (i + 1)).Tm :=
  (s.truncate (i + 1)).code (Nat.lt_succ_self i) A

theorem truncate_code {n i : ℕ} (h : i < n) (A : Γ ⟶ (s.obj i).Ty) :
    (s.truncate n).code h A = s.code i A := rfl

@[simp] theorem code_tp (i : ℕ) (A : Γ ⟶ (s.obj i).Ty) :
    s.code i A ≫ (s.obj (i + 1)).tp = (s.step i).wkU Γ :=
  (s.truncate (i + 1)).code_tp (Nat.lt_succ_self i) A

@[reassoc] theorem comp_code (i : ℕ) (σ : Δ ⟶ Γ) (A : Γ ⟶ (s.obj i).Ty) :
    σ ≫ s.code i A = s.code i (σ ≫ A) :=
  (s.truncate (i + 1)).comp_code (Nat.lt_succ_self i) σ A

def el (i : ℕ) (a : Γ ⟶ (s.obj (i + 1)).Tm) (ha : a ≫ (s.obj (i + 1)).tp = (s.step i).wkU Γ) :
    Γ ⟶ (s.obj i).Ty :=
  (s.truncate (i + 1)).el (Nat.lt_succ_self i) a ha

theorem truncate_el {n i : ℕ} (h : i < n)
    (a : Γ ⟶ (s.obj (i + 1)).Tm) (ha : a ≫ (s.obj (i + 1)).tp = (s.step i).wkU Γ) :
    (s.truncate n).el h a ha = s.el i a ha := rfl

@[reassoc] theorem comp_el (i : ℕ) (σ : Δ ⟶ Γ)
    (a : Γ ⟶ (s.obj (i + 1)).Tm) (ha : a ≫ (s.obj (i + 1)).tp = (s.step i).wkU Γ) :
    σ ≫ s.el i a ha = s.el i (σ ≫ a) (by simp [ha]) :=
  (s.truncate (i + 1)).comp_el (Nat.lt_succ_self i) σ a ha

@[simp] theorem el_code (i : ℕ) (A : Γ ⟶ (s.obj i).Ty) :
    s.el i (s.code i A) (s.code_tp i A) = A :=
  (s.truncate (i + 1)).el_code (Nat.lt_succ_self i) A

@[simp] theorem code_el (i : ℕ)
    (a : Γ ⟶ (s.obj (i + 1)).Tm) (ha : a ≫ (s.obj (i + 1)).tp = (s.step i).wkU Γ) :
    s.code i (s.el i a ha) = a :=
  (s.truncate (i + 1)).code_el (Nat.lt_succ_self i) a ha

end Tower
end Model.UnstructuredUniverse
