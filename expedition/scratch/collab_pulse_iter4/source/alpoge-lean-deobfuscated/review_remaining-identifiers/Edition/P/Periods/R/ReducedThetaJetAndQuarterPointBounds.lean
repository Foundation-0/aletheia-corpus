/- Reading edition
Bounds theta jets on reduced domains and establishes exponential decay of theta values in
a specified quarter-period class.
-/

import P.Periods.W.WeightedThetaKernelEstimates
import P.Periods.R.ReducedPeriodMatrixQuadraticBounds

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem jet_norm_le_of_reduced : JetValueBound := by
  intro g R Ω hR h a j
  have hOneLeR : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := summable_exp_neg_mul_l1_shift (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (characteristicShift a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, characteristicShift a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [characteristicShift]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, norm_term_eq2]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (characteristicShift a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le hOneLeR (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ => show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g := mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ hOneLeR (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem IsSiegelReduced3.theta_norm_le_of_quarter_class (h : IsSiegelReduced3 Ω) {a : V (Fin g)} (ha : CongruentModLattice 2 a (scaledShiftPoint 4 (1, 0))) :
    ‖thetaChar Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * imaginaryTrace2 Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.four_point_height_bound.monomial_growth_bound (exp_bound_option_coord none) a fun l => h.trace_div_le_quadratic fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [scaledShiftPoint, localShiftPoint, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← jets_eq_weightedTheta, jets_none_eq_theta h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end PeriodLatticeRealization
