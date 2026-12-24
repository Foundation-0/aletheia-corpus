/- Reading edition
Combines a bounded domain realization, period domain compatibility, polynomial
perturbation bounds and energy valuation bounds to establish the minimal Lie domain
properties.
-/

import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module

theorem minimalLieDomain_of_inputs (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) : F.MinimalLieDomainProperties := by
  intro D
  have A : ∀ U y, D.TorsionMatrixCompatibility U y → ∃ U₀ ≤ U, D.IsMinimalLie U₀ y ∧ D.subspaceSlice U₀ y = D.subspaceSlice U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ project2 U ⊓ D.pp y ≤ project2 V ∧ ∀ U', D.Sub U' → project2 U ⊓ D.pp y ≤ project2 U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ project2 U ⊓ D.pp y ≤ project2 U'}, sInf_isSub fun _ => And.left, fun x a => mem_realSpan_sInf_iff.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.TorsionMatrixCompatibility V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, realSpan_le_realSpan_iff.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, hBCondition, hTransferIff⟩ := exists_rep_mem_iff_invariant hc co h.1 a.1
    exact (hTransferIff _ (realSpan_isSub h1) (ad_mulVec_mem_of_generators h5.2.2)).2 (h2 ⟨(hTransferIff _ (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2)).1 a.2, hBCondition⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.TorsionMatrixCompatibility U' y' → D.subspaceSlice U y ⊆ D.subspaceSlice U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := compatible_inf t.1 ((energyBounds D U' y' h).1 y m).1
    have k := ((energyBounds D U y t.1).2.1 _ N fun x a => ⟨a.1, realSpan_inf.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 inf_le_left)) (by
      rw [finrank_inf_pp_eq_two_mul t.1, finrank_inf_pp_eq_two_mul N]; omega)).ge.trans (inf_le_left.trans (realSpan_le_realSpan_iff.2 inf_le_right)))
  have d : D.shiftDerivation U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((energyBounds D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (overflow_le_bucket_capacity D U y t.1).2.2.1
    have v := ad_mulVec_mem_of_generators t.1.2.2 w a.1
    have e := mem_realSpan_centralizer_iff.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, ad_mul_vec_antisymm, ad_sq_on_pp_eq_neg t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ project2 (D.shiftDerivation U)) e).mpr
      (bracket_mem_of_generators (fun x a z b => by exact cast_mem_realSpan (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end PureShimura2.L
