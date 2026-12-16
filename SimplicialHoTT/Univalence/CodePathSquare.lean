import SimplicialHoTT.Univalence.UniverseJ

/-!
# Paths in a fibre of the universal family

If a Kan complex U is the fibre over u, its ordinary path object is the
pullback of the universal vertical paths along U × U. Work in simplicial
sets so the lifting argument may use arbitrary cylinders.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
namespace SimplicialHoTT.UniverseJ
open Vertical
universe v

variable {U E B : SSet.{v}} {t : U ⟶ E} {p : E ⟶ B} {u : ⊤_ SSet ⟶ B}
  (h : IsPullback t (terminal.from U) p u)
include h

/-- The pair of codes as two elements of the upper universe's display. -/
def pairInFibre : U ⨯ U ⟶ pullback p p :=
  pullback.lift (prod.fst ≫ t) (prod.snd ≫ t) (by
    rw [Category.assoc, Category.assoc, h.w, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ u) (terminalIsTerminal.hom_ext _ _))

def pathInFibre : P U ⟶ paths p :=
  pack p (A := terminal.from (P U) ≫ u) (eval U ≫ t) (by
    rw [Category.assoc, h.w, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ u) (terminalIsTerminal.hom_ext _ _))

lemma run_pathInFibre {T : SSet.{v}} (x : T ⟶ P U) :
    run p (x ≫ pathInFibre h) = x ▷ Δ[1] ≫ eval U ≫ t := by
  rw [run, comp_whiskerRight_assoc]
  exact congrArg (x ▷ Δ[1] ≫ ·) (run_pack p _ _)

theorem pathInFibre_square :
    IsPullback (pathInFibre h) (prod.lift (p₀ U) (p₁ U)) (endpoints p) (pairInFibre h) := by
  apply IsPullback.mk'
  · apply pullback.hom_ext
    · simp only [Category.assoc, endpoints_fst, pathInFibre, pack, Labelled.RelativePath.mk_source,
        ← Category.assoc ι₀, zero_eval, pairInFibre, pullback.lift_fst, prod.lift_fst_assoc]
    · simp only [Category.assoc, endpoints_snd, pathInFibre, pack, Labelled.RelativePath.mk_target,
        pairInFibre, pullback.lift_snd, prod.lift_snd_assoc]
      rfl
  · intro T x y he _
    apply path_ext
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, ← run_pathInFibre h, ← run_pathInFibre h, he]
    · exact terminalIsTerminal.hom_ext _ _
  · intro T a b eq
    have ha : run p a ≫ p = terminal.from _ ≫ u := by
      rw [run_over, ← Category.assoc a, eq, Category.assoc b, pairInFibre,
        pullback.lift_fst_assoc, Category.assoc, h.w]
      simp only [← Category.assoc]
      exact congrArg (· ≫ u) (terminalIsTerminal.hom_ext _ _)
    let H := h.lift (run p a) _ ha
    have ht : H ≫ t = run p a := h.lift_fst ..
    have h₀ : ι₀ ≫ H = b ≫ prod.fst := by
      apply h.hom_ext
      · rw [Category.assoc, ht, run_zero, ← Category.assoc, eq, Category.assoc,
          pairInFibre, pullback.lift_fst, Category.assoc]
      · exact terminalIsTerminal.hom_ext _ _
    have h₁ : ι₁ ≫ H = b ≫ prod.snd := by
      apply h.hom_ext
      · rw [Category.assoc, ht, run_one, ← Category.assoc, eq, Category.assoc,
          pairInFibre, pullback.lift_snd, Category.assoc]
      · exact terminalIsTerminal.hom_ext _ _
    refine ⟨path U H, ?_, ?_⟩
    · apply Labelled.RelativePath.ext
      · rw [Category.assoc, pathInFibre, pack, Labelled.RelativePath.mk_source,
          ← Category.assoc ι₀, zero_eval, ← Category.assoc, path_p₀, Category.assoc,
          ht, run_zero, endpoints_fst]
      · change run p (path U H ≫ pathInFibre h) = run p a
        rw [run_pathInFibre, ← Category.assoc, path_eval, ht]
    · apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, path_p₀, h₀]
      · rw [Category.assoc, prod.lift_snd, path_p₁, h₁]

end SimplicialHoTT.UniverseJ
