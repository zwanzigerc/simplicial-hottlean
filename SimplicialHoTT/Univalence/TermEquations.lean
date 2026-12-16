import SimplicialHoTT.Univalence.EquivContract

/-! # Application and abstraction in the source expressions -/

noncomputable section
open CategoryTheory SimplicialHoTT.ClanPresentation HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
namespace SimplicialHoTT.Operations
universe v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M : Operations.{v}) {Γ : Kan.{v}} (A B : M.Ty Γ)
  (f : M.Tm (M.arr A B)) (g : M.Tm (M.arr B A))

abbrev variableTerm : M.Tm (M.U.disp A ≫ A) := ⟨M.U.var A, M.U.var_tp A⟩

lemma generic_apply :
    M.applyTo _ _ (M.along A B f (M.U.disp A)) (M.variableTerm A) =
      M.bodies A (M.U.disp A ≫ B) f := by
  let a := M.variableTerm A
  let s := (M.U.sec _ a.val a.property).hom
  let σ := M.U.disp A
  have hs : s ≫ M.wk A σ = 𝟙 (M.X A) := by
    apply (M.square A).hom_ext
    · rw [Category.assoc, M.wk_x, Category.id_comp]
      exact congrArg (fun t => t.hom) (M.U.sec_var _ a.val a.property)
    · rw [Category.assoc, M.wk_p, ← Category.assoc,
        show s ≫ M.p (σ ≫ A) = 𝟙 _ from
          congrArg (fun t => t.hom) (M.U.sec_disp _ a.val a.property),
        Category.id_comp]
  apply Subtype.ext
  apply ObjectProperty.hom_ext
  rw [M.applyTo_eq, ← M.readMap_x, ← M.wk_x B (M.U.disp A),
    ← Category.assoc _ (M.wk B _), M.readMap_subst A B σ f (M.along A B f σ) rfl]
  change s ≫ _ ≫ _ = _
  rw [Category.assoc (M.wk A _), ← Category.assoc s, hs, Category.id_comp]

/-- Both applications in g (f a) use the actual Pi elimination operation. -/
theorem sectionValue_apply :
    M.sectionValue A (M.composite A B f g) =
      (M.applyTo _ _ (M.along B A g (M.U.disp A))
        (M.applyTo _ _ (M.along A B f (M.U.disp A)) (M.variableTerm A))).val := by
  rw [M.generic_apply]
  exact ObjectProperty.hom_ext _ (M.composite_apply A B f g)


/-- Abstraction of the result of the first recursor. -/
theorem transportTerm_lam :
    M.transportTerm.val =
    M.pi.lam (M.U.disp M.src ≫ M.tgt)
      (ObjectProperty.homMk (UniverseJ.transported M.D.ambient M.recursor))
      (ObjectProperty.hom_ext _ (UniverseJ.transported_tp M.D.ambient M.recursor)) := by
  let t : M.Tm (M.U.disp M.src ≫ M.tgt) :=
    ⟨ObjectProperty.homMk (UniverseJ.transported M.D.ambient M.recursor),
      ObjectProperty.hom_ext _ (UniverseJ.transported_tp M.D.ambient M.recursor)⟩
  have H : M.bodies M.src _ M.transportTerm = t := by
    apply Subtype.ext
    apply ObjectProperty.hom_ext
    rw [← M.readMap_x, M.read_transport]
    exact UniverseJ.codeTransport_fst M.D.ambient M.recursor
  exact congrArg Subtype.val (((M.bodies M.src _).symm_apply_apply M.transportTerm).symm.trans
    (congrArg (M.bodies M.src _).symm H))

theorem toEquiv_components :
    M.split M.src M.tgt M.toEquivTerm = ⟨M.transportTerm, M.transportProof⟩ :=
  Equiv.apply_symm_apply ..

#print axioms sectionValue_apply
#print axioms transportTerm_lam
#print axioms toEquiv_components

end SimplicialHoTT.Operations
