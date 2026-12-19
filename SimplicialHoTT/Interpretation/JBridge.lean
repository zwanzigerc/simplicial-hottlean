/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT.Interpretation.SimplicialInterpretation

/-!
# The tower eliminator on the path of two lower codes

Let `M` be the operations `Levels.operations` of the two lowest levels of the simplicial tower,
whose path induction on codes uses the identity eliminator of the upper universe with a lower
motive. A map `z : T ⟶ M.pathCtx` to the Kan complex of simplicial paths between lower codes
gives the two endpoints of the path as upper terms `left z` and `right z` of type `U₀`, the lower
universe, and an upper term `z ≫ pathTerm` of their identity type (`path_tp`). The motive context
of J, the extension of `T` by a code `y : U₀` and a path `q : Id(left z, y)`, maps back to the Kan
complex of paths by `decode`.

This module shows that path induction on codes at `z` (`run`), with a lower motive `d` over the
Kan complex of paths, is the identity eliminator `idRec` of the tower with the motive `d` read
through `decode` (`rec_eq`). Hence `run` interprets HoTTLean's `idRec 1 0` whenever `left z`,
`right z`, `z ≫ pathTerm`, `decode z ≫ d` and the reflexivity branch interpret the endpoints, the
path, the motive and the branch (`mem`).

## Main definitions

* `pathTerm`: a simplicial path of lower codes as a term of the upper identity type.
* `decode`: the motive context of J read as a path of lower codes.
* `run`: path induction on lower codes at a given path.
* `motiveCtx`: the motive context of J as a contextual object of HoTTLean's interpreter.

## Main results

* `rec_eq`: `run` is the identity eliminator of the tower.
* `mem`: `run` interprets HoTTLean's `idRec 1 0 a C r b p` whenever `left z`, `right z`,
  `z ≫ pathTerm`, `decode z ≫ d` (over `motiveCtx z`) and the branch interpret `a`, `b`, `p`, `C`
  and `r`.
-/

noncomputable section
open CategoryTheory Limits Model.UnstructuredUniverse SimplicialHoTT.ClanPresentation SynthLean
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.FrontJ
universe v

variable (K : Cutoffs.{v}) (D : ∀ i, Classifier (K.κ i))
local notation "S" => K.seq D
local notation "E" => K.embedding D
local notation "M" => Levels.operations (K.lowerPair D) (K.embedding D)
local notation "V" => Classifier.model (D 1)
local notation "R" => Classifier.russellPaths (D 0) (D 1) (K.embedding D) (K.inaccessible 1)
local notation "P" => Classifier.idIntro (D 1) (K.inaccessible 1)

/-- Code an actual simplicial path as a term of the upper identity type. -/
def pathTerm : (M).pathCtx ⟶ (V).Tm := ObjectProperty.homMk (R).t

/-- The lower universe `U₀`, weakened to an upper type in the context `T`. -/
abbrev lower (T : Kan.{v}) := (E).wkU T

section
variable {T : Kan.{v}} (z : T ⟶ ((K.lowerPair D).operations (K.embedding D)).pathCtx)

/-- The source code of the path `z`, as an upper term of type `U₀`. -/
abbrev left := (z ≫ (M).src) ≫ (E).asTm
/-- The target code of the path `z`, as an upper term of type `U₀`. -/
abbrev right := (z ≫ (M).tgt) ≫ (E).asTm

theorem left_tp : left K D z ≫ (V).tp = lower K D T :=
  (D 0).asTerm_tp (D 1) (E) _

theorem right_tp : right K D z ≫ (V).tp = lower K D T :=
  (D 0).asTerm_tp (D 1) (E) _

/-- The upper identity family `y ↦ Id(left z, y)` over the extension of `T` by a code
`y : U₀`. -/
abbrev paths := (P).weakenId _ (left_tp K D z)

/-- Read the path variable in the context extended by a second code and a path. -/
def decode : (V).ext (paths K D z) ⟶ (M).pathCtx :=
  ObjectProperty.homMk ((R).decode (z.hom ≫ UniverseJ.p₀ (D 0).base))

theorem decode_pathTerm :
    decode K D z ≫ pathTerm K D = (V).var (paths K D z) :=
  ObjectProperty.hom_ext _ ((R).decode_t _)

theorem decode_src :
    decode K D z ≫ (M).src = (V).disp (paths K D z) ≫ (V).disp (lower K D T) ≫ z ≫ (M).src := by
  apply ObjectProperty.hom_ext
  have eq := congrArg (· ≫ prod.fst) ((R).decode_pair (z.hom ≫ UniverseJ.p₀ (D 0).base))
  simp only [Category.assoc, prod.lift_fst, UniverseJ.RussellPaths.params] at eq
  exact eq

theorem decode_tgt :
    decode K D z ≫ (M).tgt ≫ (E).asTm = (V).disp (paths K D z) ≫ (V).var (lower K D T) := by
  apply ObjectProperty.hom_ext
  have eq := congrArg (· ≫ prod.snd ≫ (R).a) ((R).decode_pair (z.hom ≫ UniverseJ.p₀ (D 0).base))
  simp only [Category.assoc, prod.lift_snd_assoc, UniverseJ.RussellPaths.params,
    UniverseJ.RussellPaths.other_a] at eq
  exact eq

variable (d : ((K.lowerPair D).operations (K.embedding D)).pathCtx ⟶ (K.lowerPair D).low.model.Ty)
    (c : T ⟶ (K.lowerPair D).low.model.Tm)

/-- Path induction on lower codes at the path `z`, with the lower motive `d` over the Kan complex
of paths and the reflexivity branch `c`: the recursor of `Levels.operations`, a lower term over `T`
of type `z ≫ d`. By `rec_eq` it is the identity eliminator of the tower. -/
def run (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d) : T ⟶ (M).U.Tm :=
  ObjectProperty.homMk ((M).recursor.run d.hom z.hom c.hom (congrArg (fun f => f.hom) hc))

theorem path_tp : (z ≫ pathTerm K D) ≫ (V).tp =
    (P).Id _ _ (left_tp K D z) (right_tp K D z) :=
  ObjectProperty.hom_ext _ ((R).path_tp z.hom)

theorem decode_refl :
    (P).reflInst _ (left_tp K D z) ≫ decode K D z = z ≫ (M).src ≫ (M).diag := by
  apply ObjectProperty.hom_ext
  refine (congrArg (· ≫ (decode K D z).hom) ((D 1).closed.hom_reflInst _
    _ (left_tp K D z))).trans ?_
  exact ((R).decode_refl _).trans (Category.assoc ..)

theorem branch_tp (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d) :
    c ≫ (M).U.tp = (P).reflInst _ (left_tp K D z) ≫ decode K D z ≫ d := by
  rw [← Category.assoc, decode_refl, Category.assoc, Category.assoc, hc]

/-- Restricting the ambient recursor to Kan contexts gives exactly the tower's J. -/
theorem rec_eq (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d) :
    run K D z d c hc = ((D 1).idElim (D 0) (K.inaccessible 1)).idRec
      _ (left_tp K D z) _ rfl (decode K D z ≫ d) c (branch_tp K D z d c hc)
      _ (right_tp K D z) _ (path_tp K D z) := by
  apply ObjectProperty.hom_ext
  exact ((D 1).closed.hom_idRec (D 0).closed _ ((D 1).ambientElim (D 0) (K.inaccessible 1))
    _ (left_tp K D z) (decode K D z ≫ d) c (branch_tp K D z d c hc)
    _ (right_tp K D z) _ (path_tp K D z)).symm

end

/-- The motive context of J at the path `z`, as a contextual object of HoTTLean's interpreter: `Γ`
extended by a code `y : U₀` and a path `q : Id(left z, y)`. -/
abbrev motiveCtx {Γ : (S).CObj} (z : Γ.1 ⟶ (M).pathCtx) :=
  (FamilySyntax.extend (S) (K.length_ok D) Γ).snoc (l := 1) (by change 1 < 4; decide) (paths K D z)

/-- The interpreter evaluates J with any lower motive classified on the path context. -/
theorem mem {χ : Type*} (I : Model.UnstructuredUniverse.Interpretation χ (S)) {Γ : (S).CObj}
    {a b p C r : Expr χ} (z : Γ.1 ⟶ (M).pathCtx) (d : (M).Ty (M).pathCtx)
    (c : Γ.1 ⟶ (M).U.Tm) (hc : c ≫ (M).U.tp = z ≫ (M).src ≫ (M).diag ≫ d)
    (ha : left K D z ∈ I.ofTerm Γ 1 a (by change 1 < 4; decide))
    (hb : right K D z ∈ I.ofTerm Γ 1 b (by change 1 < 4; decide))
    (hp : z ≫ pathTerm K D ∈ I.ofTerm Γ 1 p (by change 1 < 4; decide))
    (hC : decode K D z ≫ d ∈ I.ofType (motiveCtx K D (Γ := Γ) z) 0 C (by change 0 < 4; decide))
    (hr : c ∈ I.ofTerm Γ 0 r (by change 0 < 4; decide)) :
    run K D z d c hc ∈ I.ofTerm Γ 0 (.idRec 1 0 a C r b p) (by change 0 < 4; decide) := by
  exact I.mem_ofTerm_idRec.mpr ⟨by change 1 < 4; decide, _, ha, _, left_tp K D z, _, rfl,
    _, hC, _, hr, branch_tp K D z d c hc, _, hb, right_tp K D z, _, hp, path_tp K D z,
    rec_eq K D z d c hc⟩

end SimplicialHoTT.FrontJ
