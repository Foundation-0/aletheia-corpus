/- Reading edition
Establishes positivity and restriction lemmas for period weights and holomorphic sections,
then combines them with the conjecture inputs to deduce the target period bound.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.W.WeightedIntegralBlowupBounds

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2
namespace PeriodSectionProof
variable {n : ℕ}

theorem one_le_one_add_normSq2 (ξ : ComplexVec n) : 1 ≤ 1 + normSq2 ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem pos_of_mem_periodPoints (Z : PeriodRepresentation n) (a : ℕ) {q : ComplexVec n × ℂ} (h : q ∈ Z.periodPoints2) : 0 < Z.scaledEvalPower a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [one_le_one_add_normSq2 q.1]) _)) _
theorem sub2 {Z : PeriodRepresentation n} {U U' : Set (ComplexVec n)} {t : ComplexVec n → ℂ} (h : Z.IsLocalSection U t) (o : IsOpen U') (s : U' ⊆ U) : Z.IsLocalSection U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem differentiable_eval5 (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : ComplexVec n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem holomorphic {Z : PeriodRepresentation n} {h : ComplexVec n × ℂ → ℂ} (a : Z.isHolomorphicOnBranches h) (k : ℕ) : Z.isHolomorphicOnBranches fun p => eval p.1 Z.additional_joint_input_proof ^ k * h p :=
  fun U t s => ((differentiable_eval5 Z.additional_joint_input_proof).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem exists_pow_mul_eq_section (z : ExplicitEstimateStatements) (Z : PeriodRepresentation n) (a : ℕ) : ∃ e : ℕ, ∀ (h : ComplexVec n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.isHolomorphicOnBranches h →
    Z.hasUniformWeightedMassBound a (fun p => A + j * Real.log (1 + normSq2 p.1)) h → ∃ S, ∀ p ∈ Z.periodPoints2, evalAt4 S p = eval p.1 Z.additional_joint_input_proof ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.additional_joint_input_proof ^ 0)) rfl
  obtain ⟨e, g⟩ := z.paired_pointwise_condition n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (holomorphic b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (one_le_one_add_normSq2 p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.additional_joint_input_proof ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.additional_joint_input_proof ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end PeriodSectionProof
open PeriodSectionProof

theorem period_bound_of_inputs : ExplicitEstimateStatements → WeightedSectionExistence → VanishingSectionDivision := fun z sg n c Z W π B ad lp hArg => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, heSpec⟩ := exists_pow_mul_eq_section z Z a
  obtain ⟨B', d, hBdSpec, hd⟩ := card_weightLevel_sqrt_growth Z.additional_joint_input_proof
  have hBoundQ := fun q (m : q ∈ Z.periodPoints2) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (one_le_one_add_normSq2 q.1) hBdSpec (hd q.1) (hArg q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at hBoundQ K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at hBoundQ
  generalize c * (2 * n + 1) = b at hBoundQ
  obtain ⟨S, hS⟩ := heSpec _ (Real.log K) (k + l) (holomorphic hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (lossWeight (pos_of_mem_periodPoints Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (one_le_one_add_normSq2 ξ)) K0 (hBoundQ _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.exists_local_sheets_of_covering n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have hRadiusPos := pos_of_mem_periodPoints Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self hRadiusPos) w
    have cn : Continuous fun ξ : ComplexVec n => normSq2 ξ := by unfold normSq2; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.scaledEvalPower a ξ) y :=
      ((differentiable_eval5 Z.additional_joint_input_proof).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [one_le_one_add_normSq2 y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y hRadiusPos)
    have hLogCont : ContinuousAt (fun ξ : ComplexVec n => (l : ℝ) * Real.log (1 + normSq2 ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (one_le_one_add_normSq2 y)).ne').const_mul _
    have hProdCont : ContinuousAt (fun ξ => Z.scaledEvalPower a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have hGapPos : 0 < Z.scaledEvalPower a y := pos_of_mem_periodPoints (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have hGapProdPos : 0 < Z.scaledEvalPower a y * ‖h (y, t y)‖ ^ 2 := mul_pos hGapPos (pow_pos (norm_pos_iff.2 ne) 2)
      refine lintegral_exp_log_not_bounded (B := B₁) (W := fun ξ => W (ξ, t ξ)) hRadiusPos hProdCont hLogCont hGapProdPos hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (sub2 s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := heSpec (fun p => eval p.1 Z.additional_joint_input_proof ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (holomorphic hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => lintegral_le_of_superlevel_bounds (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (sub2 s o Set.inter_subset_left))
        refine lossWeight (pos_of_mem_periodPoints Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (one_le_one_add_normSq2 ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (hBoundQ _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end ProjectiveVarieties2
