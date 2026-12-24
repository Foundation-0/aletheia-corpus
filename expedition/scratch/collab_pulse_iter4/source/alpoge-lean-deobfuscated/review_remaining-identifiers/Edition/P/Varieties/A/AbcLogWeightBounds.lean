/- Reading edition
Shows that the abc input yields growth bounds for logarithmic weights truncated below, and
derives a consequent log weight estimate.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.W.WeightedL2HolomorphicExtension
set_option autoImplicit false

open Metric Filter Topology ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

theorem WeightedL2Existence.log_max_weight_admissible (z : ExplicitEstimateStatements) {n : ℕ} (m : ℕ) {Z : PeriodRepresentation n} {W : ComplexVec n × ℂ → ℝ} (h : IsAdmissibleExtension Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.isViscosityPshOnBranches fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := WeightedL2Existence.continuousOn_mul_log_max (h.2.2.1 U t s) m hε
  have wt : IsExpBounded2 U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.baseConsequence n U _ s.1 wt).2 ⟨wt, fun y v hvMem => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.baseConsequence n U _ s.1 p.1).1 p.2).2 y v hvMem) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem log_weight_bound_of_abc : ExplicitEstimateStatements → WeightedL2Solvability → NormalFamilyCompactness → WeightedSectionExistence := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.exists_local_sheets_of_covering n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.scaledEvalPower a₀ q.1) := mem_ball_self (WeightedL2Existence.disc_weight_pow_pos a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, hrPos, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (WeightedL2Existence.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, hgMem, g1, g2⟩ := WeightedL2Existence.exists_smooth_bump_function2 q.1 hrPos
  have hRThirdPos : 0 < r / 3 := by linarith
  refine ⟨a, WeightedL2Existence.exists_weighted_L2_holomorphic_section (IsAdmissible17 := Z.IsLocalSection) (DerivationTagIntegrality := Z.isHolomorphicOnBranches) (P := Z.periodPoints2) (γ := Z.scaledEvalPower a)
    (L := fun ξ => Real.log (1 + normSq2 (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + normSq2 ξ))
    (D := fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, WeightedL2Existence.disc_weight_pow_pos a (s.2.2 ξ k).2⟩, fun ε hε => WeightedL2Existence.continuousOn_mul_log_max (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (WeightedL2Existence.continuous_disc_weight_pow Z.additional_joint_input_proof a) (WeightedL2Existence.continuous_log_one_add_dist_sq q.1) WeightedL2Existence.continuous_log_one_add_norm_sq (WeightedL2Existence.continuous_wirtinger_norm_sq_sum hgMem.1 restrictToVar) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (hgMem.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 hRThirdPos) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos hRThirdPos 2)))
    (fun ξ => ?_) ?_ (WeightedL2Existence.shift q.1) (fun ε hε l hl => hC _ l g (WeightedL2Existence.log_max_weight_admissible z m h hε) hl hgMem) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [normSq2, wirtingerDbar, (g2 ξ k).2])
    · exact Or.inr (WeightedL2Existence.eventually_low_gap_top hRThirdPos k)
  · simp [normSq2]

end ProjectiveVarieties2
