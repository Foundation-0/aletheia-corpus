/- Reading edition
Proves nonarchimedean bounds for sums, constructs integral matrices with controlled
determinants clearing several denominators, bounds paired sums by half their total, and
assembles the index estimate.
-/

import P.SurfaceInequalities.W.WronskianHeightEstimateInterfaces
import P.SurfaceInequalities.L.LocalStatementFromQuantitativeInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields Val Loc
open scoped NNReal Classical

namespace Reduction28

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem nonarch_sum_le_of_bounds {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem exists_bounded_matrix_contracting_vector (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := exists_bounded_matrix_contracting_vector v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, hKernel19⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := exists_bounded_matrix_contracting_vector v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => nonarch_sum_le_of_bounds v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => nonarch_sum_le_of_bounds v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact nonarch_sum_le_of_bounds v (d1 i) (hKernel19 a ha)

theorem paired_sum_le_half {L : Type} [Field L] (S : NodalConfiguration L) (hS : S.IsStableDegreeData) (f : S.ComponentPlace → ℝ)
    (hf : ∀ β ∈ S.nodeSupport2, 0 < f β ∧ f (S.other4 β) = f β) (E : Finset S.ComponentPlace) (hE : E ⊆ S.positiveDegreeBranches) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.nodeSupport2, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.nodeSupport2 ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.other4) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.other4, f β ≤ ∑ β ∈ S.nodeSupport2, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.swap_mem_branches_iff.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.swap_injective2 h,
    Finset.sum_congr rfl (f := fun β => f (S.other4 β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem index_of_quantitative_inputs (T : AuxiliaryInputs) (hb : IntegralSectionProperties) (hm : ExistsBranchEvaluationLift) (hs : IsShortOffDiagonal) (hp : Span) : ApproximateDeterminantBound := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.nodeSupport2 := (Finset.mem_filter.mp (hE.filtration11.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ gaussSupNormUnitBall C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.nodeSupport2) : 0 < M.branchLength β ∧ M.branchLength (S.other4 β) = M.branchLength β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.ComponentPlace => hM.group (S.other4 β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [GaussianRayAgreement.branchLength, hc, e] at this
    simp [size2] at this
  obtain ⟨γ, g1, g2, hKernel19⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ gaussSupNormUnitBall C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.valuation_algebra_map_le_one12 (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have hDetNeZero : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have hMuNeZero : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp hDetNeZero)
  · have h1 : size2 (b.1 γ.det) ≤ ∑ β ∈ E, M.branchLength β := by
      refine (neg_log_le_of_le (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [dim_prod2 _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [GaussianRayAgreement.branchLength, hc]
    have h2 := paired_sum_le_half S hE.base23 M.branchLength hlen E hE.filtration11.1
    have h3 : 0 < size2 (b.1 μ) := (negLog_pos_iff hMuNeZero).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, neg_log_mul (pow_ne_zero _ (pow_ne_zero _ hMuNeZero)) hDetNeZero, neg_log_pow, neg_log_pow,
      (T.point_bound_inputs.extension10 L Ω F t hB hg C).2.1 b S M hM hE.base23, GaussianRayAgreement.total_layout_size_le, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using hKernel19 β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end Reduction28

theorem index (T : AuxiliaryInputs) : ApproximateDeterminantBound :=
  have hBaseT := base_fill_property T
  have ideal := local_branch_auxiliary T
  have hIdealProp := filled_cover_property T hBaseT ideal (graph_subgroup_property T ideal) (model_point_cover T)
  have hAuxT := boolean_vertex_interpolation T
  have hStepT := single_vertex_section_exists T
  have hCombT := skeleton_assembly T hAuxT hStepT (structure_from_generators T hAuxT hStepT)
  have hIdealBound := valuation_order_bound T hBaseT ideal (division_step_of_scale_chain T ideal) (fiber_divisor_identity T hBaseT ideal)
  have pick := bounded_section_of_aux T hBaseT hIdealProp (prescribed_order_section T linear_change_of_variables hBaseT ideal hIdealProp hCombT)
  Reduction28.index_of_quantitative_inputs T hBaseT (fill_implies_step T ideal) (family_reduction T (skeleton_property T) (reduction_step_bound T (transfer_along_embedding T.loc.skel)))
    (span_of_inputs T hBaseT ideal pick (local_span_of_inputs T hBaseT ideal hIdealBound) (homogeneous_eval_bound T hBaseT ideal))

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
