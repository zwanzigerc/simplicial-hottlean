import SimplicialHoTT.Geometry.WitnessExtension
import SimplicialHoTT.Geometry.PairFibration
import SimplicialHoTT.Geometry.UniverseKan

/-!
# Univalence for the labelled simplicial universe

Project a bi-invertible map to its target code. For a lifting problem
against a monomorphism, extend the equivalence over the given target,
realign the new source, then extend the specified inverse data.
Reflexivity is a section of the resulting trivial fibration.
-/

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Labelled
open scoped SSet.modelCategoryQuillen

namespace SimplicialHoTT
universe v

namespace WitnessObject
variable {κ : Cardinal.{v}} (W : WitnessObject (Labelled.universal κ).proj)

theorem target_trivial (hκ : κ.IsInaccessible) :
    trivialFibrations SSet (W.pair ≫ prod.snd) := by
  rw [SSet.modelCategoryQuillen.trivialFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {e b} sq => ?_⟩
  let F := Labelled.universal κ
  have hf : KanBelow κ F.proj := ⟨kan_projection _ _, small_projection _ _⟩
  let a := e ≫ W.pair ≫ prod.fst
  have he : e ≫ W.pair = prod.lift a (i ≫ b) := by
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
    · rfl
    · exact sq.w
  let Y := F.reindex b
  let T := Y.reindex i
  have hY := F.isPullback b
  have hy := Y.isPullback i
  have hT := hy.paste_horiz hY
  have hS := F.isPullback a
  have hs := KanBelow.baseChange hS hf
  have hq := KanBelow.baseChange hY hf
  have := hs.1
  have := hq.1
  have := (KanBelow.baseChange hy hq).1
  obtain ⟨l,d,hd⟩ : ∃ l d, W.decode hS hT ⟨e,he⟩ = ⟨l,d⟩ := by
    exact ⟨_, _, Sigma.eta _ |>.symm⟩
  have wl := d.weakEquivalence
  obtain ⟨G, x, f, hl, hp, wf⟩ :=
    equivalenceExtension hκ hy hq l wl (by rw [d.over]; exact hs)
  have hx := hl.paste_vert hy
  rw [d.over] at hx
  obtain ⟨c,u,hX,ea,ex⟩ :=
    Labelled.realign (Cardinal.mk_ord_toType κ) hx hp.1 hp.2 hS
  have := hp.1
  have := hx.mono_fst_of_mono
  have := hy.mono_fst_of_mono
  obtain ⟨w, hw, hw'⟩ :=
    W.extend hx hy hX hY hS hT ea rfl ex rfl e he d hd rfl hl
  exact ⟨⟨⟨w, hw, by rw [← Category.assoc, hw', prod.lift_snd]⟩⟩⟩

theorem refl_weak (hκ : κ.IsInaccessible) : WeakEquivalence W.refl := by
  have := ((mem_trivialFibrations_iff _).mp (W.target_trivial hκ)).2
  have s : W.refl ≫ W.pair ≫ prod.snd = 𝟙 _ := by
    rw [← Category.assoc, W.refl_pair, prod.lift_snd]
  exact weakEquivalence_of_postcomp_of_fac s

end WitnessObject

namespace Direct

def witnesses {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) :
    WitnessSemantics (Labelled.universal κ).proj where
  toWitnessObject := WitnessObject.ofDisplay _
  fibration := by
    have := Labelled.kan_projection κ κ.ord.ToType
    exact WitnessObject.pair_fibration _
  weak := (WitnessObject.ofDisplay _).refl_weak hκ

#print axioms witnesses
end Direct
end SimplicialHoTT
