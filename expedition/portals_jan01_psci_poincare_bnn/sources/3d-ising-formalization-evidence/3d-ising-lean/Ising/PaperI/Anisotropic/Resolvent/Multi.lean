import Ising.Shared.Anisotropic.Domain.SlopeDefinitions
import Ising.Shared.Anisotropic.Domain.DomainLog

/-!
# From complex lines to multi-indices: the power series of `Λ` on a polydisc

Combined manuscript, proof of Lemma `aniso:rationality`: "the stabilized longitudinal slope
coincides exactly with the corresponding coefficient of `Λ_{L,M}`". The analytic argument is
run on complex lines through the origin (`CombRZSlope`), where it identifies, for every `p` in
the polydisc and every degree `d`, the `d`-th Taylor coefficient of `t ↦ Λ(t p)` with
`Σ_{|n| = d} s_n p^n`, `s_n` the stabilised slope. This file upgrades that to a statement about
every multi-index: the series `Σ_n s_n p^n` over all monomials converges absolutely near the
origin and its sum is `Λ(p)`; so `s_n` is the coefficient of the monomial `x^n` in the power
series expansion of `Λ`.

* `combRZ_summable_slope`: for `|p_i| ≤ 1/10` the series `Σ_n |s_n p^n|` converges. Route:
  `s_n = c_n(n₀ + 1) - c_n(n₀)` with `c_n(L)` the coefficient of `htLog (box ![L, W, W'])`
  (`coeff_log_stripRatio`); by the library's zero-free polydisc (`combD_halfPoly_ne_zero`,
  `combD_logSeries_hasSum` with `R = (14/125)²`, `θ = (25/28)²`, and `combD_htLog_eq_expand`)
  one has `|c_n(L) p^n| ≤ |bonds (box ![L, W, W'])| (25/28)^{|n|}`, the number of bonds is at
  most `3 L W W'`, and `Σ_n (|n| + 2) (25/28)^{|n|} < ∞`.
* `combRZ_hasSum_of_lineCoeff`: if `g` is holomorphic along the line of `p` (`|p_i| ≤ 1/10`)
  with Taylor coefficients `Σ_{|n| = d} s_n p^n`, then `g (t p) = Σ_n s_n (t p)^n` for
  `|t| < 1` (Taylor series in `t`, `Complex.hasSum_taylorSeries_on_ball`, regrouped by total
  degree using the absolute convergence).
-/

set_option autoImplicit false

namespace Ising3D

/-- For `0 ≤ r < 1` and every `k`: `(k + 1) r^{2k} ≤ r^k / (1 - r)`, since
`(k + 1) r^k ≤ Σ_{j ≤ k} r^j ≤ (1 - r)⁻¹`. -/
theorem combRZ_mu_succ_mul_pow_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ((k : ℝ) + 1) * (r ^ 2) ^ k ≤ r ^ k / (1 - r) := by
  have hgeom : ∑ j ∈ Finset.range (k + 1), r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ ↦ pow_nonneg hr0 j
  have hlow : ((k : ℝ) + 1) * r ^ k ≤ ∑ j ∈ Finset.range (k + 1), r ^ j := by
    have hc : ∑ _j ∈ Finset.range (k + 1), r ^ k = ((k : ℝ) + 1) * r ^ k := by
      simp
    rw [← hc]
    refine Finset.sum_le_sum fun j hj ↦ pow_le_pow_of_le_one hr0 hr1.le ?_
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsq : ((k : ℝ) + 1) * (r ^ 2) ^ k = ((k : ℝ) + 1) * r ^ k * r ^ k := by ring
  rw [hsq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hlow.trans hgeom) (pow_nonneg hr0 k)

/-- The term of index `2 m` of the slope series at a point `|p_i| ≤ 1/10` is bounded by
`12 W W' (|m| + 1) θ^{|m|}` with `θ = (25/28)²`: write the slope as the difference of the
coefficients of `htLog` for the lengths `2 m₀ + 1` and `2 m₀`, bound each term of
`log Z^{HT}` by `|bonds| θ^{|m|}` on the zero-free polydisc, and count at most `3 L W W'`
bonds. -/
theorem combRZ_mu_norm_term_two_smul_le (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ i, ‖p i‖ ≤ 1 / 10) (m : Fin 3 →₀ ℕ) :
    ‖((MvPowerSeries.coeff (2 • m) ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) : ℚ) :
        ℂ) * ∏ i, p i ^ (2 • m) i‖ ≤
      12 * W * W' * (((m.degree : ℝ) + 1) * ((25 / 28) ^ 2) ^ m.degree) := by
  have hq : ∀ d, ‖p d ^ 2‖ ≤ (25 / 28) ^ 2 * (14 / 125) ^ 2 := by
    intro d
    rw [norm_pow]
    have h := hp d
    have h0 := norm_nonneg (p d)
    nlinarith
  have hL : ∀ L : ℕ, ‖((MvPowerSeries.coeff (2 • m) (htLog (box ![L, W, W'])) : ℚ) : ℂ) *
      ∏ i, p i ^ (2 • m) i‖ ≤ 3 * (L * W * W') * ((25 / 28) ^ 2) ^ m.degree := by
    intro L
    rw [combD_htLog_term_two_smul]
    have hb := (combD_logSeries_hasSum (bonds (box ![L, W, W'])) ((14 / 125) ^ 2)
      ((25 / 28) ^ 2) (by norm_num) (by norm_num) (by norm_num)
      (combD_halfPoly_ne_zero _) (fun d ↦ p d ^ 2) hq).1 m
    have hc : ((bonds (box ![L, W, W'])).card : ℝ) ≤ 3 * (L * W * W') := by
      have h := card_bonds_box_le_three_mul ![L, W, W']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      exact_mod_cast h
    exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [coeff_log_stripRatio, Rat.cast_sub, sub_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (hL _) (hL _)).trans ?_)
  have h0 : (2 • m) 0 = 2 * m 0 := by simp
  have hm0 : (m 0 : ℝ) ≤ m.degree := by
    rw [Finsupp.degree_eq_sum]
    exact_mod_cast Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ 0)
  rw [h0]
  push_cast
  have hθ : 0 ≤ ((25 / 28 : ℝ) ^ 2) ^ m.degree := by positivity
  have hW : 0 ≤ (W : ℝ) * W' := by positivity
  nlinarith [mul_nonneg (mul_nonneg hW hθ) (sub_nonneg.2 hm0), mul_nonneg hW hθ]

/-- Homogeneity of the degree-`d` component: `homEval F (t p) d = t^d homEval F p d`. -/
theorem combRZ_mu_homEval_smul (F : MvPowerSeries (Fin 3) ℚ) (p : Fin 3 → ℂ) (t : ℂ)
    (d : ℕ) : combRZ_homEval F (t • p) d = t ^ d * combRZ_homEval F p d := by
  rw [combRZ_homEval, combRZ_homEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hn
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hn.1]
  ring

/-- **Absolute convergence of the slope series.** For `|p_i| ≤ 1/10` the series
`Σ_n s_n p^n` over all monomials, with `s_n` the coefficient of `log stripRatio` (the
stabilised slope), converges absolutely. -/
theorem combRZ_summable_slope (W W' : ℕ) (p : Fin 3 → ℂ) (hp : ∀ i, ‖p i‖ ≤ 1 / 10) :
    Summable fun n : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) : ℚ) : ℂ) *
        ∏ i, p i ^ n i‖ := by
  have hzero : ∀ n ∉ Set.range fun m : Fin 3 →₀ ℕ ↦ 2 • m,
      ‖((MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) : ℚ) : ℂ) *
        ∏ i, p i ^ n i‖ = 0 := by
    intro n hn
    rw [coeff_log_stripRatio, combD_coeff_htLog_eq_zero _ n hn,
      combD_coeff_htLog_eq_zero _ n hn, sub_zero, Rat.cast_zero, zero_mul, norm_zero]
  rw [← combD_two_smul_injective.summable_iff hzero]
  have hs : Summable fun m : Fin 3 →₀ ℕ ↦
      12 * W * W' * ((25 / 28 : ℝ) ^ m.degree / (1 - 25 / 28)) :=
    ((summable_pow_degree (25 / 28) (by norm_num) (by norm_num)).div_const _).mul_left _
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  refine (combRZ_mu_norm_term_two_smul_le W W' p hp m).trans ?_
  exact mul_le_mul_of_nonneg_left
    (combRZ_mu_succ_mul_pow_le _ (by norm_num) (by norm_num) _) (by positivity)

/-- **From lines to multi-indices.** Let `|p_i| ≤ 1/10`, let `t ↦ g (t p)` be holomorphic on
the unit disc, and suppose its `d`-th Taylor coefficient at `0` is `Σ_{|n| = d} s_n p^n` for
every `d`, with `s_n` the coefficient of `log stripRatio`. Then for `|t| < 1` the series
`Σ_n s_n (t p)^n` over all monomials converges to `g (t p)`. -/
theorem combRZ_hasSum_of_lineCoeff (W W' : ℕ) (g : (Fin 3 → ℂ) → ℂ) (p : Fin 3 → ℂ)
    (hp : ∀ i, ‖p i‖ ≤ 1 / 10)
    (hg : DifferentiableOn ℂ (fun t : ℂ ↦ g (t • p)) (Metric.ball 0 1))
    (hline : ∀ d, combRZ_lineCoeff g p d =
      combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d)
    (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : Fin 3 →₀ ℕ ↦
      ((MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) : ℚ) : ℂ) *
        ∏ i, (t • p) i ^ n i) (g (t • p)) := by
  set F : MvPowerSeries (Fin 3) ℚ := (PowerSeries.log ℚ).subst (stripRatio W W' - 1) with hF
  set a : (Fin 3 →₀ ℕ) → ℂ := fun n ↦
    ((MvPowerSeries.coeff n F : ℚ) : ℂ) * ∏ i, (t • p) i ^ n i with ha
  have htp : ∀ i, ‖(t • p) i‖ ≤ 1 / 10 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖t‖ * ‖p i‖ ≤ 1 * (1 / 10) := mul_le_mul ht.le (hp i) (norm_nonneg _) zero_le_one
      _ = 1 / 10 := one_mul _
  have hs : Summable a := (combRZ_summable_slope W W' (t • p) htp).of_norm
  have hdeg : HasSum (fun d : ℕ ↦ combRZ_homEval F (t • p) d) (∑' n, a n) := by
    refine (hs.hasSum.tsum_fiberwise Finsupp.degree).congr_fun fun d ↦ ?_
    have hset : Finsupp.degree ⁻¹' {d} =
        (((Finset.univ : Finset (Fin 3)).finsuppAntidiag d : Finset (Fin 3 →₀ ℕ)) :
          Set (Fin 3 →₀ ℕ)) := by
      ext e
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hset, Finset.tsum_subtype']
    rfl
  have htaylor := Complex.hasSum_taylorSeries_on_ball hg (z := t) (by simpa using ht)
  have hterm : ∀ d : ℕ, ((d.factorial : ℂ))⁻¹ • (t - 0) ^ d •
      iteratedDeriv d (fun s : ℂ ↦ g (s • p)) 0 = combRZ_homEval F (t • p) d := by
    intro d
    rw [combRZ_mu_homEval_smul, ← hline d, combRZ_lineCoeff, sub_zero, smul_eq_mul,
      smul_eq_mul]
    ring
  simp_rw [hterm] at htaylor
  rw [htaylor.unique hdeg]
  exact hs.hasSum

end Ising3D
