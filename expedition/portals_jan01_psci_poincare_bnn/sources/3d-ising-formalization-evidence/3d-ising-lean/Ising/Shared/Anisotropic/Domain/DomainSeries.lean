import Ising.Shared.Anisotropic.Domain.DomainLog
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Foundations.BondsDensity

/-!
# Coefficient bounds on the common domain and holomorphy of convergent triple series

Combined manuscript, Lemma `aniso:analytic` and Theorem `aniso:main` (analytic clause).

* Zero-freeness of the even-subgraph polynomials on `|q_d| ≤ R = (14/125)²` gives
  `|[q^m] log Z_Λ| R^{|m|} ≤ |bonds Λ|` and, in the thermodynamic limit,
  `|[q^m] f| R^{|m|} ≤ 3` (`combD_abs_coeff_htFreeEnergy_le`). Since
  `121/10000 = (3025/3136) R`, the terms of `f` on the closed polydisc `|t_a| ≤ 121/10000` are
  bounded by `3 (3025/3136)^{|m|}` (`combD_norm_htFreeEnergy_term_le`).
* An absolutely convergent triple power series is holomorphic on its open polydisc: grouping
  the terms by total degree gives a `HasFPowerSeriesOnBall` expansion at the origin
  (`combD_hasFPowerSeriesOnBall`, `combD_analyticOnNhd_of_summable`).
-/

open Filter Topology

namespace Ising3D

/-! ### Coefficient bounds -/

/-- `|[q^m] log Z_Λ| · R^{|m|} ≤ |bonds Λ|` for `R = (14/125)²`. -/
theorem combD_abs_coeff_logSeries_le (Λ : Finset Site) (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m (logSeries (bonds Λ)) : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ m.degree ≤
      (bonds Λ).card := by
  have h := abs_coeff_logSeries_mul_le (bonds Λ) (fun _ ↦ (14 / 125) ^ 2) (fun _ ↦ by norm_num)
    (combD_halfPoly_ne_zero Λ) m
  rwa [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at h

/-- **Coefficient bound for the reduced pressure.** `|[q^m] f| · R^{|m|} ≤ 3` for
`R = (14/125)²`. -/
theorem combD_abs_coeff_htFreeEnergy_le (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ m.degree ≤ 3 := by
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦
      |((MvPowerSeries.coeff m (logSeries (bonds (box L))) : ℚ) : ℝ) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ)| * ((14 / 125) ^ 2) ^ m.degree) atTop
      (𝓝 (|((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ m.degree)) := by
    have h := (Rat.continuous_coe_real.tendsto _).comp (tendsto_coeff_logSeries_box_div m)
    refine ((continuous_abs.tendsto _).comp (h.congr fun L ↦ ?_)).mul_const _
    simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
  have hN : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    simp only at h0 h1 h2
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h0 h1) h2
  rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_le_iff₀ hN]
  calc _ ≤ ((bonds (box L)).card : ℝ) := combD_abs_coeff_logSeries_le _ m
    _ ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by exact_mod_cast card_bonds_box_le_three_mul L

/-- `∏_d |t_d|^{m_d} ≤ (θ R)^{|m|}` when every `|t_d| ≤ θ R`. -/
theorem combD_prod_norm_pow_le (t : Fin 3 → ℂ) (s : ℝ) (ht : ∀ d, ‖t d‖ ≤ s)
    (m : Fin 3 →₀ ℕ) : ∏ i, ‖t i‖ ^ m i ≤ s ^ m.degree := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (ht i) _

/-- **Termwise bound on the closed polydisc `|t_a| ≤ 121/10000`.** -/
theorem combD_norm_htFreeEnergy_term_le (t : Fin 3 → ℂ) (ht : ∀ d, ‖t d‖ ≤ 121 / 10000)
    (m : Fin 3 →₀ ℕ) :
    ‖((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, t i ^ m i‖ ≤
      3 * (3025 / 3136) ^ m.degree := by
  have hc := combD_abs_coeff_htFreeEnergy_le m
  have hprod := combD_prod_norm_pow_le t ((14 / 125) ^ 2 * (3025 / 3136))
    (fun d ↦ (ht d).trans (by norm_num)) m
  rw [mul_pow] at hprod
  rw [norm_mul, Complex.norm_ratCast, norm_prod]
  simp only [norm_pow]
  calc |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ∏ i, ‖t i‖ ^ m i
      ≤ |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| *
          (((14 / 125) ^ 2) ^ m.degree * (3025 / 3136) ^ m.degree) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (|((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ((14 / 125) ^ 2) ^ m.degree) *
          (3025 / 3136) ^ m.degree := by ring
    _ ≤ 3 * (3025 / 3136) ^ m.degree := mul_le_mul_of_nonneg_right hc (by positivity)

/-- **Absolute convergence on the closed polydisc `|t_a| ≤ 121/10000`.** -/
theorem combD_summable_norm_htFreeEnergy (t : Fin 3 → ℂ) (ht : ∀ d, ‖t d‖ ≤ 121 / 10000) :
    Summable fun m : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, t i ^ m i‖ :=
  ((summable_pow_degree (3025 / 3136) (by norm_num) (by norm_num)).mul_left 3).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (combD_norm_htFreeEnergy_term_le t ht)

/-! ### Holomorphy of convergent triple power series -/

/-- The coordinate read by slot `i` of the multilinear monomial of exponent `e`: coordinate `0`
for `i < e₀`, coordinate `1` for `e₀ ≤ i < e₀ + e₁`, coordinate `2` otherwise. -/
def combD_slot (e : Fin 3 →₀ ℕ) (i : ℕ) : Fin 3 :=
  if i < e 0 then 0 else if i < e 0 + e 1 then 1 else 2

/-- The multilinear monomial `(v₁, …, vₙ) ↦ ∏_i (vᵢ)(slot i)` of exponent `e`. -/
noncomputable def combD_monoML (n : ℕ) (e : Fin 3 →₀ ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Fin 3 → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun i ↦ ContinuousLinearMap.proj (combD_slot e i)

/-- Values of the multilinear monomial. -/
theorem combD_monoML_apply (n : ℕ) (e : Fin 3 →₀ ℕ) (v : Fin n → Fin 3 → ℂ) :
    combD_monoML n e v = ∏ i : Fin n, v i (combD_slot e i) := by
  simp only [combD_monoML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]

/-- On the diagonal the multilinear monomial of exponent `e` and degree `|e|` is `y^e`. -/
theorem combD_monoML_diag (n : ℕ) (e : Fin 3 →₀ ℕ) (hn : e.degree = n) (y : Fin 3 → ℂ) :
    combD_monoML n e (fun _ ↦ y) = ∏ d, y d ^ e d := by
  subst hn
  rw [combD_monoML_apply, Fin.prod_univ_eq_prod_range (fun i ↦ y (combD_slot e i)) e.degree]
  have hdeg : e.degree = e 0 + e 1 + e 2 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  rw [hdeg, Finset.prod_range_add, Finset.prod_range_add, Fin.prod_univ_three]
  have h0 : ∏ i ∈ Finset.range (e 0), y (combD_slot e i) = y 0 ^ e 0 := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ y 0) fun i hi ↦ by
      have ha : i < e 0 := Finset.mem_range.1 hi
      simp only [combD_slot, ha, ↓reduceIte], Finset.prod_const, Finset.card_range]
  have h1 : ∏ j ∈ Finset.range (e 1), y (combD_slot e (e 0 + j)) = y 1 ^ e 1 := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ y 1) fun j hj ↦ by
      have := Finset.mem_range.1 hj
      have ha : ¬ e 0 + j < e 0 := by omega
      have hb : e 0 + j < e 0 + e 1 := by omega
      simp only [combD_slot, ha, hb, ↓reduceIte], Finset.prod_const, Finset.card_range]
  have h2 : ∏ j ∈ Finset.range (e 2), y (combD_slot e (e 0 + e 1 + j)) = y 2 ^ e 2 := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ y 2) fun j hj ↦ by
      have ha : ¬ e 0 + e 1 + j < e 0 := by omega
      have hb : ¬ e 0 + e 1 + j < e 0 + e 1 := by omega
      simp only [combD_slot, ha, hb, ↓reduceIte], Finset.prod_const, Finset.card_range]
  rw [h0, h1, h2]

/-- The multilinear monomial has norm at most `1`. -/
theorem combD_norm_monoML_le (n : ℕ) (e : Fin 3 →₀ ℕ) : ‖combD_monoML n e‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [combD_monoML_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_le_pi_norm (v i) _

/-- The formal multilinear series of a triple power series: its degree-`n` part is
`Σ_{|e| = n} c_e y^e`. -/
noncomputable def combD_fms (c : (Fin 3 →₀ ℕ) → ℂ) :
    FormalMultilinearSeries ℂ (Fin 3 → ℂ) ℂ :=
  fun n ↦ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, c e • combD_monoML n e

/-- The degree-`n` part on the diagonal. -/
theorem combD_fms_diag (c : (Fin 3 →₀ ℕ) → ℂ) (n : ℕ) (y : Fin 3 → ℂ) :
    combD_fms c n (fun _ ↦ y) =
      ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, c e * ∏ d, y d ^ e d := by
  simp only [combD_fms]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h : e.degree = n := by
    rw [Finset.mem_finsuppAntidiag] at he
    rw [Finsupp.degree_eq_sum]
    exact he.1
  rw [smul_apply, smul_eq_mul, combD_monoML_diag n e h]

/-- The norm of the degree-`n` part. -/
theorem combD_norm_fms_le (c : (Fin 3 →₀ ℕ) → ℂ) (n : ℕ) :
    ‖combD_fms c n‖ ≤ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, ‖c e‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (combD_norm_monoML_le _ _)

/-- The fibre of the total degree over `n` is the antidiagonal. -/
theorem combD_degree_fiber (n : ℕ) :
    Finsupp.degree ⁻¹' {n} =
      (((Finset.univ : Finset (Fin 3)).finsuppAntidiag n : Finset (Fin 3 →₀ ℕ)) :
        Set (Fin 3 →₀ ℕ)) := by
  ext e
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- **Power series expansion.** A triple power series converging absolutely on the open
polydisc of radius `r` has the expansion `combD_fms c` at the origin on that polydisc. -/
theorem combD_hasFPowerSeriesOnBall (c : (Fin 3 →₀ ℕ) → ℂ) (r : ℝ) (hr : 0 < r)
    (hs : ∀ t : Fin 3 → ℂ, (∀ a, ‖t a‖ < r) → Summable fun m ↦ ‖c m * ∏ i, t i ^ m i‖) :
    HasFPowerSeriesOnBall (fun t : Fin 3 → ℂ ↦ ∑' m, c m * ∏ i, t i ^ m i) (combD_fms c) 0
      (ENNReal.ofReal r) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs' ↦ ?_
    have hsr : (s : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hs'
      exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hs'
    have hsum := hs (fun _ ↦ (s : ℂ)) fun _ ↦ by simpa using hsr
    refine (combD_fms c).le_radius_of_bound (∑' m, ‖c m * ∏ i, ((s : ℝ) : ℂ) ^ m i‖)
      fun n ↦ ?_
    calc ‖combD_fms c n‖ * (s : ℝ) ^ n
        ≤ (∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n, ‖c e‖) * (s : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (combD_norm_fms_le c n) (pow_nonneg s.2 _)
      _ = ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
            ‖c e * ∏ i, ((s : ℝ) : ℂ) ^ e i‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have h : ∑ i, e i = n := (Finset.mem_finsuppAntidiag.1 he).1
          rw [norm_mul, norm_prod]
          simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
          rw [Finset.prod_pow_eq_pow_sum, h]
      _ ≤ _ := hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  r_pos := ENNReal.ofReal_pos.2 hr
  hasSum := by
    intro y hy
    rw [Metric.eball_ofReal, mem_ball_zero_iff, pi_norm_lt_iff hr] at hy
    have hsy := hs y hy
    rw [zero_add]
    set f : (Fin 3 →₀ ℕ) → ℂ := fun e ↦ c e * ∏ i, y i ^ e i with hf
    have hreg := hsy.of_norm.hasSum.tsum_fiberwise Finsupp.degree
    refine hreg.congr_fun fun n ↦ ?_
    rw [tsum_congr_set_coe f (combD_degree_fiber n), Finset.tsum_subtype', combD_fms_diag]

/-- **Holomorphy.** The sum of a triple power series converging absolutely on the open
polydisc of radius `r` is analytic there. -/
theorem combD_analyticOnNhd_of_summable (c : (Fin 3 →₀ ℕ) → ℂ) (r : ℝ)
    (hs : ∀ t : Fin 3 → ℂ, (∀ a, ‖t a‖ < r) → Summable fun m ↦ ‖c m * ∏ i, t i ^ m i‖) :
    AnalyticOnNhd ℂ (fun t : Fin 3 → ℂ ↦ ∑' m, c m * ∏ i, t i ^ m i) {t | ∀ a, ‖t a‖ < r} := by
  intro t ht
  have hr : 0 < r := (norm_nonneg _).trans_lt (ht 0)
  refine (combD_hasFPowerSeriesOnBall c r hr hs).analyticAt_of_mem ?_
  rw [Metric.eball_ofReal, mem_ball_zero_iff, pi_norm_lt_iff hr]
  exact ht

end Ising3D
