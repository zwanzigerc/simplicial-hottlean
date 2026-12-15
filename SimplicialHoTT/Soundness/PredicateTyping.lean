import SimplicialHoTT.Soundness.LowerSyntax

/-!
# Derivations of the two section laws and the equivalence predicate

The source and target can have distinct levels. The final section law
stays at the target level under the additional binder for the first law.
-/

open SynthLean

namespace SimplicialHoTT
variable {χ : Type*} {E : Axioms χ} {Γ : Ctx χ}
    {A B C a f g h : Expr χ} {i j k : Nat}

namespace MixedPredicate

theorem arrow_wf (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B) :
    E ∣ Γ ⊢[max i j] arrow i j A B :=
  .pi' hA (hB.subst (.wk hA))

theorem shift_arrow (i j : Nat) (A B : Expr χ) :
    shift (arrow i j A B) = arrow i j (shift A) (shift B) := by
  unfold arrow shift
  autosubst

theorem arrow_shift (hC : E ∣ Γ ⊢[k] C)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B) :
    E ∣ (C, k) :: Γ ⊢[max i j] shift f : arrow i j (shift A) (shift B) := by
  rw [← shift_arrow]
  exact hf.subst (.wk hC)

theorem app_arrow (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B) (ha : E ∣ Γ ⊢[i] a : A) :
    E ∣ Γ ⊢[j] .app i j (shift B) f a : B := by
  have ht := WfTm.app' hA (hB.subst (.wk hA)) hf ha
  rw [Expr.subst_subst, Expr.toSb, Expr.snoc_comp_wk, Expr.subst_bvar] at ht
  exact ht

theorem sectionLaw_wf (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B)
    (hg : E ∣ Γ ⊢[max j i] g : arrow j i B A) :
    E ∣ Γ ⊢[i] sectionLaw i j A B f g := by
  have x := WfTm.bvar (hA.wf_ctx.snoc hA) (.zero ..)
  have hA' := hA.subst (.wk hA)
  have hB' := hB.subst (.wk hA)
  have fx := app_arrow hA' hB' (arrow_shift hA hf) x
  have gfx := app_arrow hB' hA' (arrow_shift hA hg) fx
  have hx := WfTp.pi' hA (WfTp.Id' hA' gfx x)
  rw [Nat.max_self] at hx
  exact hx

theorem laws_wf (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B)
    (hg : E ∣ Γ ⊢[max j i] g : arrow j i B A)
    (hh : E ∣ Γ ⊢[max j i] h : arrow j i B A) :
    E ∣ Γ ⊢[max i j] laws i j A B f g h :=
  let left := sectionLaw_wf hA hB hf hg
  let right := sectionLaw_wf hB hA hh hf
  .sigma' left (right.subst (.wk left))

theorem arrow_var (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B) :
    E ∣ (arrow i j A B, max i j) :: Γ ⊢[max i j] .bvar 0 :
      arrow i j (shift A) (shift B) := by
  rw [← shift_arrow]
  exact .bvar (hA.wf_ctx.snoc (arrow_wf hA hB)) (.zero ..)

theorem secondInverse_wf (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B)
    (hg : E ∣ Γ ⊢[max j i] g : arrow j i B A) :
    E ∣ Γ ⊢[max (max j i) (max i j)] secondInverse i j A B f g :=
  let inv := arrow_wf hB hA
  .sigma' inv (laws_wf (hA.subst (.wk inv)) (hB.subst (.wk inv))
    (arrow_shift inv hf) (arrow_shift inv hg) (arrow_var hB hA))

theorem isEquiv_wf (hA : E ∣ Γ ⊢[i] A) (hB : E ∣ Γ ⊢[j] B)
    (hf : E ∣ Γ ⊢[max i j] f : arrow i j A B) :
    E ∣ Γ ⊢[max i j] isEquiv i j A B f := by
  have inv := arrow_wf hB hA
  have d := WfTp.sigma' inv (secondInverse_wf (hA.subst (.wk inv)) (hB.subst (.wk inv))
    (arrow_shift inv hf) (arrow_var hB hA))
  simpa only [isEquiv, shift, Nat.max_comm j i, Nat.max_self] using d

theorem wf (hA : E ∣ Γ ⊢[1] A) (hB : E ∣ Γ ⊢[0] B)
    (hf : E ∣ Γ ⊢[1] f : arrow 1 0 A B) :
    E ∣ Γ ⊢[1] predicate A B f :=
  isEquiv_wf hA hB hf

end MixedPredicate

namespace LowerEquiv
open MixedPredicate

theorem wf (hA : E ∣ Γ ⊢[0] A) (hB : E ∣ Γ ⊢[0] B) :
    E ∣ Γ ⊢[0] equiv A B :=
  let fn := arrow_wf hA hB
  .sigma' fn (isEquiv_wf (hA.subst (.wk fn)) (hB.subst (.wk fn)) (arrow_var hA hB))

end LowerEquiv

#print axioms MixedPredicate.isEquiv_wf
#print axioms MixedPredicate.wf
#print axioms LowerEquiv.wf
end SimplicialHoTT
