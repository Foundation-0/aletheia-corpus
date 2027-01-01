import Ising.PaperII.MagneticField.AnalyticDomain.Torus

/-!
# Locally uniform convergence and the size of `h_{m-1,k}` (stage ExAK, J66 (c), (d))

Paper: `cubic_ising_onsager.tex`, Theorem `field:local-auto` (tex l.791-793) and its proof
(l.4012): "Together with stabilization, Cauchy's coefficient estimates imply locally uniform
convergence in the claimed domain. Taking the `q` coefficient on `|q| = 1` gives
`|h_{m-1,k}| ≤ m 512^m log(23/14) < 2^{10m}`."

* `exAK_lim_tendstoUniformlyOn`: `L⁻³ log P_L → Φ` uniformly on every closed polydisc
  `|v| ≤ r₀ < 1/512`, `|q| ≤ r₁ < 2` (along `L = n + 3`);
* `exAK_tendstoLocallyUniformlyOn`: the convergence is locally uniform on `exAK_D`;
* `exAK_continuousOn_Phia`: the sum `Φ` is continuous on `exAK_D`;
* `exAK_abs_h_le`, `exAK_h_bd_lt`: `|h_{i,k}| ≤ (i+1) 512^{i+1} log(23/14) < 2^{10(i+1)}`.

Proof of the convergence. On `exAK_D` both `L⁻³ log P_L` and `Φ` are sums of their Taylor
series (`exAK_tr_hasSum_uC`, `exAK_hasSum_Phia`); the coefficients agree for `m < L`
(stabilisation) and both are bounded by `log(23/14) 512^m 2^{-k}` (Cauchy). Hence on the closed
polydisc the difference is at most `Σ_{m,k} |u_L(m,k) - φ(m,k)| r₀^m r₁^k`, which tends to `0`
by dominated convergence for series (the summands vanish for `L > m` and are dominated by the
double geometric series `2 log(23/14) (512 r₀)^m (r₁/2)^k`).
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology

/-- **Uniform convergence on closed polydiscs** (tex l.4012): for `0 ≤ r₀ < 1/512` and
`0 ≤ r₁ < 2`, the normalised logarithms `L⁻³ log P_L` (`L = n + 3`) converge to `Φ` uniformly
on `|v| ≤ r₀`, `|q| ≤ r₁`. -/
theorem exAK_lim_tendstoUniformlyOn {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (hr₀ : r₀ < 1 / 512)
    (h1 : 0 ≤ r₁) (hr₁ : r₁ < 2) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) ↦ exAK_logPa (n + 3) p / ((n + 3 : ℕ) : ℂ) ^ 3)
      exAK_Phia atTop {p : ℂ × ℂ | ‖p.1‖ ≤ r₀ ∧ ‖p.2‖ ≤ r₁} := by
  have hlog : 0 ≤ Real.log (23 / 14) := Real.log_nonneg (by norm_num)
  set bound : ℕ × ℕ → ℝ := fun e ↦
    2 * Real.log (23 / 14) * ((512 * r₀) ^ e.1 * (r₁ / 2) ^ e.2) with hbound_def
  have hbound : Summable bound :=
    exAK_tr_summable_geom (by positivity) (by linarith) (by positivity) (by linarith) _
  set d : ℕ → ℕ × ℕ → ℝ := fun n e ↦
    ‖exAK_tr_uC (n + 3) e - exAK_phiC e‖ * (r₀ ^ e.1 * r₁ ^ e.2) with hd_def
  have hd_nonneg : ∀ n e, 0 ≤ d n e := fun n e ↦ by positivity
  have hd_le : ∀ n e, d n e ≤ bound e := by
    intro n e
    have hu := exAK_tr_norm_uC_le (L := n + 3) (by omega) e
    have hφ := exAK_tr_norm_phiC_le e
    have hc : ‖exAK_tr_uC (n + 3) e - exAK_phiC e‖ * ((1 / 512) ^ e.1 * 2 ^ e.2) ≤
        2 * Real.log (23 / 14) := by
      have hpos : (0 : ℝ) ≤ (1 / 512) ^ e.1 * 2 ^ e.2 := by positivity
      calc ‖exAK_tr_uC (n + 3) e - exAK_phiC e‖ * ((1 / 512) ^ e.1 * 2 ^ e.2)
          ≤ (‖exAK_tr_uC (n + 3) e‖ + ‖exAK_phiC e‖) * ((1 / 512) ^ e.1 * 2 ^ e.2) :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) hpos
        _ ≤ 2 * Real.log (23 / 14) := by linarith
    have h := exAK_tr_term_le hc (r₀ : ℂ) (r₁ : ℂ)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg h1, mul_assoc] at h
    exact h
  have hd_tend : ∀ e : ℕ × ℕ, Tendsto (fun n ↦ d n e) atTop (𝓝 0) := by
    intro e
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop e.1] with n hn
    rw [hd_def]
    simp only
    rw [exAK_tr_uC_eq (L := n + 3) (by omega) (by omega), sub_self, norm_zero, zero_mul]
  have hT : Tendsto (fun n ↦ ∑' e, d n e) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ ↦ (0 : ℝ)) hbound
      hd_tend (Eventually.of_forall fun n e ↦ by
        rw [Real.norm_of_nonneg (hd_nonneg n e)]
        exact hd_le n e)
    rwa [tsum_zero] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hT).2 ε hε] with n hn p hp
  have hpD : p ∈ exAK_D := ⟨hp.1.trans_lt hr₀, hp.2.trans_lt hr₁⟩
  have hF := exAK_tr_hasSum_uC (L := n + 3) (by omega) hpD
  have hsub := hF.sub (exAK_hasSum_Phia hpD)
  have hds : HasSum (d n) (∑' e, d n e) :=
    (Summable.of_nonneg_of_le (hd_nonneg n) (hd_le n) hbound).hasSum
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (hsub.norm_le_of_bounded hds fun e ↦ ?_) hn
  have he : exAK_tr_uC (n + 3) e * p.1 ^ e.1 * p.2 ^ e.2 -
      exAK_phiC e * p.1 ^ e.1 * p.2 ^ e.2 =
      (exAK_tr_uC (n + 3) e - exAK_phiC e) * (p.1 ^ e.1 * p.2 ^ e.2) := by ring
  rw [he, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp.1 _)
    (pow_le_pow_left₀ (norm_nonneg _) hp.2 _) (by positivity) (by positivity)) (norm_nonneg _)

/-- **Theorem `field:local-auto`, locally uniform convergence** (tex l.791-793): the limit
`Φ(v, q) = lim_L N⁻¹ log P_L(v, q)` of eq. `field:local-phi` is locally uniform on the polydisc
`|v| < 1/512`, `|q| < 2`; the tori are indexed by `L = n + 3`, and `log P_L` is the holomorphic
logarithm `exAK_logPa L` normalised at `v = 0`. -/
theorem exAK_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) ↦ exAK_logPa (n + 3) p / ((n + 3 : ℕ) : ℂ) ^ 3)
      exAK_Phia atTop exAK_D := by
  intro u hu x hx
  obtain ⟨r₀, hx0, hr₀⟩ := exists_between hx.1
  obtain ⟨r₁, hx1, hr₁⟩ := exists_between hx.2
  have h0 : 0 ≤ r₀ := (norm_nonneg _).trans hx0.le
  have h1 : 0 ≤ r₁ := (norm_nonneg _).trans hx1.le
  have hopen : IsOpen {p : ℂ × ℂ | ‖p.1‖ < r₀ ∧ ‖p.2‖ < r₁} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨{p : ℂ × ℂ | ‖p.1‖ < r₀ ∧ ‖p.2‖ < r₁},
    mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨hx0, hx1⟩), ?_⟩
  exact (exAK_lim_tendstoUniformlyOn h0 hr₀ h1 hr₁ u hu).mono fun n hn p hp ↦
    hn p ⟨hp.1.le, hp.2.le⟩

/-- The sum `Φ` is continuous on the polydisc `exAK_D` (a locally uniform limit of continuous
functions). -/
theorem exAK_continuousOn_Phia : ContinuousOn exAK_Phia exAK_D := by
  refine exAK_tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall fun n ↦ ?_).frequently
  intro p hp
  have h := exAK_logPa_analyticAt (L := n + 3) (by omega) (p := p)
    (hp.1.le.trans (by norm_num)) hp.2.le
  exact (h.continuousAt.div_const _).continuousWithinAt

/-! ### The size of the thermal array -/

/-- **Theorem `field:local-auto`, the coefficient bound** (tex l.4012):
`|h_{i,k}| ≤ (i + 1) 512^{i+1} log(23/14)` for all `i`, `k` (the paper's `h_{m-1,k}` with
`m = i + 1`). -/
theorem exAK_abs_h_le (i k : ℕ) :
    |((exAI_h i k : ℤ) : ℝ)| ≤ ((i : ℝ) + 1) * 512 ^ (i + 1) * Real.log (23 / 14) := by
  have hc := exAK_coeff_Phi_le (i + 1) k
  have hcast : ((exAI_h i k : ℤ) : ℝ) = ((i : ℝ) + 1) *
      ((MvPowerSeries.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 k) exAI_Phi : ℚ) :
        ℝ) := by
    have h2 : ((exAI_h i k : ℤ) : ℝ) = ((exAI_hQ i k : ℚ) : ℝ) := by
      rw [← exAI_h_cast i k]
      norm_cast
    rw [h2, exAI_hQ]
    push_cast
    ring
  rw [hcast, abs_mul, abs_of_nonneg (by positivity)]
  set φ : ℝ := |((MvPowerSeries.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 k)
    exAI_Phi : ℚ) : ℝ)| with hφ
  have h4 : (1 : ℝ) ≤ 512 ^ (i + 1) * ((1 / 512) ^ (i + 1) * 2 ^ k) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
    exact one_le_pow₀ (by norm_num)
  have h3 : φ ≤ Real.log (23 / 14) * 512 ^ (i + 1) :=
    calc φ ≤ φ * (512 ^ (i + 1) * ((1 / 512) ^ (i + 1) * 2 ^ k)) :=
          le_mul_of_one_le_right (abs_nonneg _) h4
      _ = φ * ((1 / 512) ^ (i + 1) * 2 ^ k) * 512 ^ (i + 1) := by ring
      _ ≤ Real.log (23 / 14) * 512 ^ (i + 1) := mul_le_mul_of_nonneg_right hc (by positivity)
  calc ((i : ℝ) + 1) * φ ≤ ((i : ℝ) + 1) * (Real.log (23 / 14) * 512 ^ (i + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((i : ℝ) + 1) * 512 ^ (i + 1) * Real.log (23 / 14) := by ring

/-- The numerical comparison of tex l.4012: `m 512^m log(23/14) < 2^{10m}` for `m = i + 1 ≥ 1`
(because `log(23/14) < 1` and `m < 2^m`). -/
theorem exAK_h_bd_lt (i : ℕ) :
    ((i : ℝ) + 1) * 512 ^ (i + 1) * Real.log (23 / 14) < 2 ^ (10 * (i + 1)) := by
  have hlog : Real.log (23 / 14) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have hlt : ((i : ℝ) + 1) < 2 ^ (i + 1) := by exact_mod_cast Nat.lt_two_pow_self (n := i + 1)
  have h512 : (0 : ℝ) < 512 ^ (i + 1) := by positivity
  have hpow : (2 : ℝ) ^ (10 * (i + 1)) = 512 ^ (i + 1) * 2 ^ (i + 1) := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [hpow]
  calc ((i : ℝ) + 1) * 512 ^ (i + 1) * Real.log (23 / 14)
      < ((i : ℝ) + 1) * 512 ^ (i + 1) * 1 :=
        mul_lt_mul_of_pos_left hlog (by positivity)
    _ = 512 ^ (i + 1) * ((i : ℝ) + 1) := by ring
    _ < 512 ^ (i + 1) * 2 ^ (i + 1) := mul_lt_mul_of_pos_left hlt h512

end Ising3D
