/- Reading edition
Shows rational conjugating matrices give partner membership, subspaces with bounded
integer generators are finite, minimal special sets of bounded height are finite, and
special points lie in partner sets.
-/

import P.PureShimura.B.BoundedDuplicationPartnerBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)}

theorem rat_conj_mem_partner {n : ℕ} (L : LieLattice2 n) (P) (α : SquareMatrix n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ imagePointsOfMorphisms L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, PureShimura2.L.mem_realSpan_top⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem finite_bounded_generated_subspaces (n N : ℕ) : {U : RationalSubspace n | Small2 U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (matrixCentralizer (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem finite_minimal_special_of_bounded (v : Environment) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) (h : BoundedLeafRepresentative D.L D.y₀ Γ) (c : SeparatingForms D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.IsDefinedOverDegree s d J ∧ IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((finite_bounded_generated_subspaces D.n ((d + 1) ^ e)).image fun U => orbitSet Γ (domain2 D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (orbitSet Γ) (admissible_compatible_and_domain_eq ⟨arithmeticAction_mem_of_terms v.lv ((grading_rep v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun specialSets_eq_orbitSet _) _).symm.trans (k.unique b))⟩
theorem exists_degree_one_witness (v : Environment) (formChar : HasFrameModularForms) (g : Γ ≤ D.level2 1) (c : SeparatingForms D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.IsDefinedOverDegree s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := exists_separating_family_of_codes v formChar g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem special_point_mem_partner {y} (h : D.IsSpecialPoint y) {m : ℕ} (L' : LieLattice2 m) (P) : y ∈ graphSpecialPoints D.L L' P := by
  refine ⟨(⊤ : RationalSubspace m).prod (D.partner y), fun a u b w => ⟨trivial, (L.admissible_minimal_subspace h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.bracket_mem_of_generators (W := ⊥) (fun a i z j => reduce_bot2.le (L.cast_mem_realSpan (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.admissible_minimal_subspace h.1).2.2 _ (L.cast_mem_realSpan u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.realSpan_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.mem_realSpan_top) ((L.realSpan_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.admissible_minimal_subspace h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem special_dim_zero_subset_partner (v : Environment) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) {S} (s : IsSpecialSet D.L D.y₀ Γ S) {m : ℕ} (L' : LieLattice2 m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ graphSpecialPoints D.L L' P) ∧ IsZariskiDenseIn D.L D.y₀ Γ (graphSpecialPoints D.L L' P) S := by
  have h := grading_rep v ar
  unfold IsZariskiDenseIn dim chains2 Subvariety2
  rw [h.e]
  refine ⟨fun d y u => special_point_mem_partner (((v.hSpecialDensity D).2.1 y (Siegel4.FiniteIndexZilberPink.subset_of_closed3 ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.height_le_dim_of_special v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.exists_admissible_of_special v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, hfProp⟩ := (Siegel4.FiniteIndexZilberPink.closed_iff2.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.hSpecialDensity D).2.2 U y a) fun x t => hfProp x (l ⟨special_point_mem_partner t.2 L' P, subset_arithmetic_saturation _ _ t.1⟩)))

end PureShimura2.FiniteCoords
