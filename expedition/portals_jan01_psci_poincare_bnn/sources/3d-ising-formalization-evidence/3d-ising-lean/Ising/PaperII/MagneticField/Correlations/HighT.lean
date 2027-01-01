import Ising.PaperII.MagneticField.Correlations.Global
import Ising.PaperII.MagneticField.AnalyticDomain.Main

/-!
# Stage ExAP: the zero-field susceptibility near `K = 0`

Tex 750-753 and 3987 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (inventory entry J59):
"Equivalently, near `K = 0`, with `v = tanh K` and the joint coefficients of
(field:ht-coefficients), `χ(K) = 1 + 2 Σ_{m ≥ 1} (h_{m-1,1}/m) v^m`", where
`χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` (`exAP_chi K`) and `h_{i,k} = [v^i q^k] ∂_v Φ` (`exAI_h i k`,
so that `h_{m-1,1}/m = [v^m q^1] Φ`). The paper's justification (tex 3987): "the equivalent local
high-temperature expression follows by differentiating (field:normalization) using
`q = h² + O(h⁴)`".

Here `Φ(v, q)` is the two-variable high-temperature series (`exAI_Phi`), `exAK_Phia` its sum on
the polydisc `|v| < 1/512`, `|q| < 2` (stage ExAK), and for `0 ≤ K`, `tanh K < 1/512`:
`ψ₃(K, h) = log 2 + 3 log cosh K + log cosh h + Φ(tanh K, tanh² h)` (`exAK_physical_ferro`).

* `exAP_ht_hasSum_Phi`: at real points of the polydisc, the real part of `exAK_Phia` is the sum
  of the real double series of `Φ`, which converges absolutely;
* `exAP_ht_Phi_slope`: the slope of `q ↦ Φ(v, q)` at `q = 0⁺` is `Σ_m [v^m q^1] Φ · v^m`;
* `exAP_ht_Phi_moments`: `Φ(v, q) - Φ(v, 0) = ½ Σ_{n ≥ 1} M_n(K) (1 - (1 - q)^n)/n` for
  `v = tanh K`, `0 ≤ q < 1` (from (field:global-series), `sech² h = 1 - q`);
* `exAP_chi_highT`: for `0 ≤ K`, `tanh K < 1/512`, the moments are summable and
  `χ(K) - 1 = Σ_{m ≥ 1} 2 (h_{m-1,1}/m) v^m`;
* `exAP_chi_highT_exists`: the same in the form "there is `v₀ > 0` such that for `0 ≤ v < v₀`".
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **The real double series of `Φ`.** For real `v`, `q` with `|v| < 1/512`, `|q| < 2`, the
series `Σ_{m,k} [v^m q^k] Φ · v^m q^k` converges absolutely and its sum is the real part of
`exAK_Phia (v, q)`. -/
theorem exAP_ht_hasSum_Phi (v q : ℝ) (hv : |v| < 1 / 512) (hq : |q| < 2) :
    (Summable fun e : ℕ × ℕ ↦
      |((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
        v ^ e.1 * q ^ e.2|) ∧
    HasSum (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
        v ^ e.1 * q ^ e.2)
      (exAK_Phia ((v : ℂ), (q : ℂ))).re := by
  have hp := exAK_ph_mem_D hv hq
  have hterm : ∀ e : ℕ × ℕ,
      exAK_phiC e * ((v : ℂ), (q : ℂ)).1 ^ e.1 * ((v : ℂ), (q : ℂ)).2 ^ e.2 =
      ((((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
        v ^ e.1 * q ^ e.2 : ℝ) : ℂ) := by
    intro e
    rw [exAK_phiC]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · refine (exAK_summable_Phia hp).congr fun e ↦ ?_
    rw [hterm e, Complex.norm_real, Real.norm_eq_abs]
  · have h := Complex.hasSum_re (exAK_hasSum_Phia hp)
    have e : (fun e : ℕ × ℕ ↦
        (exAK_phiC e * ((v : ℂ), (q : ℂ)).1 ^ e.1 * ((v : ℂ), (q : ℂ)).2 ^ e.2).re) =
        fun e : ℕ × ℕ ↦
          ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
            v ^ e.1 * q ^ e.2 :=
      funext fun e ↦ by rw [hterm e, Complex.ofReal_re]
    rwa [e] at h

/-- **The slope of a double series at `q = 0`.** If `Σ_e |a_e|` converges and
`P(q) = Σ_{(m,k)} a_{(m,k)} q^k` for `0 ≤ q ≤ 1`, then `Σ_m a_{(m,1)}` converges and its sum `D`
is the limit of `(P(q) - P(0))/q` as `q ↓ 0`; indeed `|P(q) - P(0) - q D| ≤ q² Σ_e |a_e|`. -/
theorem exAP_ht_slope_aux (a : ℕ × ℕ → ℝ) (P : ℝ → ℝ) (ha : Summable fun e ↦ |a e|)
    (hP : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → HasSum (fun e : ℕ × ℕ ↦ a e * q ^ e.2) (P q)) :
    ∃ D : ℝ, HasSum (fun m : ℕ ↦ a (m, 1)) D ∧
      Tendsto (fun q : ℝ ↦ (P q - P 0) / q) (𝓝[>] 0) (𝓝 D) := by
  have hs1 : Summable fun e : ℕ × ℕ ↦ a e * (if e.2 = 1 then 1 else 0) := by
    refine Summable.of_norm_bounded ha fun e ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs <;> simp
  obtain ⟨D, hD⟩ := hs1
  refine ⟨D, ?_, ?_⟩
  · have hinj : Function.Injective fun m : ℕ ↦ ((m, 1) : ℕ × ℕ) := fun m n h ↦ by
      simpa using h
    have h := (hinj.hasSum_iff (f := fun e : ℕ × ℕ ↦ a e * (if e.2 = 1 then 1 else 0)) ?_).2 hD
    · simpa [Function.comp_def] using h
    · rintro ⟨m, k⟩ hmk
      have hk : k ≠ 1 := by
        rintro rfl
        exact hmk ⟨m, rfl⟩
      simp [hk]
  · have hbound : ∀ q : ℝ, 0 < q → q < 1 → ‖(P q - P 0) / q - D‖ ≤ q * ∑' e, |a e| := by
      intro q hq0 hq1
      have h1 := ((hP q hq0.le hq1.le).sub (hP 0 le_rfl zero_le_one)).sub (hD.mul_left q)
      have h2 : ‖P q - P 0 - q * D‖ ≤ q ^ 2 * ∑' e, |a e| := by
        refine h1.norm_le_of_bounded (ha.hasSum.mul_left (q ^ 2)) ?_
        rintro ⟨m, k⟩
        rw [Real.norm_eq_abs]
        obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
        · simp
          positivity
        · simp [mul_comm]
          positivity
        · have hk0 : k ≠ 0 := by omega
          have hk1 : k ≠ 1 := by omega
          have e : a (m, k) * q ^ k - a (m, k) * 0 ^ k -
              q * (a (m, k) * if k = 1 then 1 else 0) = q ^ k * a (m, k) := by
            simp [hk0, hk1, mul_comm]
          show |a (m, k) * q ^ k - a (m, k) * 0 ^ k -
              q * (a (m, k) * if k = 1 then 1 else 0)| ≤ q ^ 2 * |a (m, k)|
          rw [e, abs_mul, abs_of_nonneg (pow_nonneg hq0.le k)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le hk) (abs_nonneg _)
      have h3 : (P q - P 0) / q - D = (P q - P 0 - q * D) / q := by
        field_simp
      rw [h3, norm_div, Real.norm_eq_abs q, abs_of_pos hq0, div_le_iff₀ hq0]
      calc ‖P q - P 0 - q * D‖ ≤ q ^ 2 * ∑' e, |a e| := h2
        _ = q * (∑' e, |a e|) * q := by ring
    have hlim : Tendsto (fun q : ℝ ↦ q * ∑' e, |a e|) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun q : ℝ ↦ q * ∑' e, |a e|) (𝓝 0) (𝓝 (0 * ∑' e, |a e|)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    exact hbound q hq.1 hq.2

/-- **The slope of `Φ` in `q` at `q = 0`.** For real `v` with `|v| < 1/512`, the series
`Σ_m [v^m q^1] Φ · v^m` converges, and its sum `D` is the limit of the difference quotients
`(Φ(v, q) - Φ(v, 0))/q` as `q ↓ 0`. -/
theorem exAP_ht_Phi_slope (v : ℝ) (hv : |v| < 1 / 512) :
    ∃ D : ℝ, HasSum (fun m : ℕ ↦
        ((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 1) exAI_Phi : ℚ) : ℝ) *
          v ^ m) D ∧
      Tendsto (fun q : ℝ ↦ ((exAK_Phia ((v : ℂ), (q : ℂ))).re -
        (exAK_Phia ((v : ℂ), ((0 : ℝ) : ℂ))).re) / q) (𝓝[>] 0) (𝓝 D) := by
  have ha : Summable fun e : ℕ × ℕ ↦
      |((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
        v ^ e.1| :=
    (exAP_ht_hasSum_Phi v 1 hv (by rw [abs_one]; exact one_lt_two)).1.congr fun e ↦ by
      rw [one_pow, mul_one]
  exact exAP_ht_slope_aux
    (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℝ) *
        v ^ e.1)
    (fun q : ℝ ↦ (exAK_Phia ((v : ℂ), (q : ℂ))).re) ha
    (fun q hq0 hq1 ↦ (exAP_ht_hasSum_Phi v q hv (by rw [abs_of_nonneg hq0]; linarith)).2)

/-- **The series (field:global-series) in the variable `q = tanh² h`.** For `0 ≤ K`,
`tanh K < 1/512` and `0 ≤ q < 1`:
`3K - 3 log cosh K - Φ(tanh K, q) = ½ Σ_{n ≥ 1} M_n(K) (1 - q)^n / n` (a convergent series),
by (field:global-series) and `exAK_physical_ferro` at the field `h = artanh √q`. -/
theorem exAP_ht_Phi_field (K : ℝ) (hK0 : 0 ≤ K) (hK : Real.tanh K < 1 / 512) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * (1 - q) ^ (n + 1) / (n + 1)))
      (3 * K - 3 * Real.log (Real.cosh K) -
        (exAK_Phia ((Real.tanh K : ℂ), (q : ℂ))).re) := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hq1
  have hth : Real.tanh (Real.artanh (Real.sqrt q)) ^ 2 = q := by
    rw [Real.tanh_artanh ⟨by linarith, hs1⟩, Real.sq_sqrt hq0]
  have hphys := exAK_physical_ferro K (Real.artanh (Real.sqrt q)) hK0 hK
  rw [hth] at hphys
  have hgs := exAP_global_series K hK0 (Real.artanh (Real.sqrt q))
  have e : (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh (Real.artanh (Real.sqrt q)) ^ 2) ^ (n + 1)) = fun n : ℕ ↦ 1 / 2 *
        (exAE_M (n + 1) K * (1 - q) ^ (n + 1) / (n + 1)) :=
    funext fun n ↦ by
      rw [exAP_series_term K hK0 _ n, exAG_moment_eq K hK0 (n + 1), exAG_one_div_cosh_sq, hth]
  rw [e] at hgs
  convert hgs using 1
  rw [hphys, Complex.ofReal_re, Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
  ring

/-- **The field dependence of `Φ` through the moments.** For `0 ≤ K`, `tanh K < 1/512` and
`0 ≤ q < 1`: `Φ(tanh K, q) - Φ(tanh K, 0) = ½ Σ_{n ≥ 1} M_n(K) (1 - (1 - q)^n)/n`
(a convergent series), by (field:global-series) at the field `h` with `tanh² h = q`, where
`sech² h = 1 - q`. -/
theorem exAP_ht_Phi_moments (K : ℝ) (hK0 : 0 ≤ K) (hK : Real.tanh K < 1 / 512) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * (1 - (1 - q) ^ (n + 1)) / (n + 1)))
      ((exAK_Phia ((Real.tanh K : ℂ), (q : ℂ))).re -
        (exAK_Phia ((Real.tanh K : ℂ), ((0 : ℝ) : ℂ))).re) := by
  have h0 := exAP_ht_Phi_field K hK0 hK 0 le_rfl one_pos
  have hq := exAP_ht_Phi_field K hK0 hK q hq0 hq1
  convert h0.sub hq using 1
  · funext n
    ring
  · ring

/-- The averaged geometric sum `G_n(q) = (Σ_{i ≤ n} (1 - q)^i)/(n + 1)` lies in `[0, 1]` for
`0 ≤ q ≤ 1`. -/
theorem exAP_ht_geom_avg_mem (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), (1 - q) ^ i) / ((n : ℝ) + 1) ∧
      (∑ i ∈ Finset.range (n + 1), (1 - q) ^ i) / ((n : ℝ) + 1) ≤ 1 := by
  have h0 : 0 ≤ 1 - q := by linarith
  have h1 : 1 - q ≤ 1 := by linarith
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg h0 i) hn.le, ?_⟩
  rw [div_le_one hn]
  calc ∑ i ∈ Finset.range (n + 1), (1 - q) ^ i
      ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ pow_le_one₀ h0 h1
    _ = n + 1 := by simp

/-- **An Abelian limit for nonnegative series.** Let `M_n ≥ 0` and suppose that for `0 < q < 1`
the series `Σ_n M_n G_n(q)`, `G_n(q) = (Σ_{i ≤ n} (1 - q)^i)/(n + 1)`, converges to `R(q)`, and
that `R(q) → L` as `q ↓ 0`. Then `Σ_n M_n = L` (monotone convergence: `0 ≤ G_n(q) ≤ 1` and
`G_n(q) → 1` as `q ↓ 0`). -/
theorem exAP_ht_abel (M : ℕ → ℝ) (R : ℝ → ℝ) (L : ℝ) (hM : ∀ n, 0 ≤ M n)
    (hR : ∀ q : ℝ, 0 < q → q < 1 → HasSum (fun n : ℕ ↦
      M n * ((∑ i ∈ Finset.range (n + 1), (1 - q) ^ i) / ((n : ℝ) + 1))) (R q))
    (hL : Tendsto R (𝓝[>] 0) (𝓝 L)) : HasSum M L := by
  have hIoo : ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, M n ≤ L := by
    intro F
    have hc : Continuous fun q : ℝ ↦ ∑ n ∈ F,
        M n * ((∑ i ∈ Finset.range (n + 1), (1 - q) ^ i) / ((n : ℝ) + 1)) := by
      fun_prop
    have ht : Tendsto (fun q : ℝ ↦ ∑ n ∈ F,
        M n * ((∑ i ∈ Finset.range (n + 1), (1 - q) ^ i) / ((n : ℝ) + 1))) (𝓝[>] 0)
        (𝓝 (∑ n ∈ F, M n)) := by
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have e : ∑ n ∈ F, M n * ((∑ i ∈ Finset.range (n + 1), (1 - (0 : ℝ)) ^ i) /
          ((n : ℝ) + 1)) = ∑ n ∈ F, M n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp [hn]
      rwa [e] at h
    refine le_of_tendsto_of_tendsto ht hL ?_
    filter_upwards [hIoo] with q hq
    exact sum_le_hasSum F
      (fun n _ ↦ mul_nonneg (hM n) (exAP_ht_geom_avg_mem n q hq.1.le hq.2.le).1)
      (hR q hq.1 hq.2)
  have hsum : Summable M := summable_of_sum_le hM hfin
  have hle : ∑' n, M n ≤ L := hsum.tsum_le_of_sum_le hfin
  have hge : L ≤ ∑' n, M n := by
    refine le_of_tendsto hL ?_
    filter_upwards [hIoo] with q hq
    refine hasSum_le (fun n ↦ ?_) (hR q hq.1 hq.2) hsum.hasSum
    exact mul_le_of_le_one_right (hM n) (exAP_ht_geom_avg_mem n q hq.1.le hq.2.le).2
  have heq : ∑' n, M n = L := le_antisymm hle hge
  rw [← heq]
  exact hsum.hasSum

/-- **The zero-field susceptibility near `K = 0`, tex 750-753 (inventory entry J59).** For
`0 ≤ K` with `v = tanh K < 1/512`: the moment series `Σ_{n ≥ 1} M_n(K)` converges, and
`χ(K) = 1 + Σ_{n ≥ 1} M_n(K) = 1 + 2 Σ_{m ≥ 1} (h_{m-1,1}/m) v^m`, where `h_{i,k}` are the joint
coefficients (`exAI_h i k`) of (field:ht-coefficients). The index `m ≥ 1` is written `m + 1`. -/
theorem exAP_chi_highT (K : ℝ) (hK0 : 0 ≤ K) (hK : Real.tanh K < 1 / 512) :
    (Summable fun n : ℕ ↦ exAE_M (n + 1) K) ∧
    HasSum (fun m : ℕ ↦ 2 * ((exAI_h m 1 : ℤ) : ℝ) / (m + 1) * Real.tanh K ^ (m + 1))
      (exAP_chi K - 1) := by
  have hv0 : 0 ≤ Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hK0) (Real.cosh_pos K).le
  have hv : |Real.tanh K| < 1 / 512 := by rwa [abs_of_nonneg hv0]
  obtain ⟨D, hD, hslope⟩ := exAP_ht_Phi_slope (Real.tanh K) hv
  have hM : HasSum (fun n : ℕ ↦ exAE_M (n + 1) K) (2 * D) := by
    refine exAP_ht_abel (fun n ↦ exAE_M (n + 1) K)
      (fun q : ℝ ↦ 2 * (((exAK_Phia ((Real.tanh K : ℂ), (q : ℂ))).re -
        (exAK_Phia ((Real.tanh K : ℂ), ((0 : ℝ) : ℂ))).re) / q)) (2 * D)
      (fun n ↦ exAP_M_nonneg K hK0 (n + 1)) ?_ (hslope.const_mul 2)
    intro q hq0 hq1
    have h := (exAP_ht_Phi_moments K hK0 hK q hq0.le hq1).mul_left (2 / q)
    convert h using 1
    · funext n
      have hg := geom_sum_mul (1 - q) (n + 1)
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      linear_combination (-exAE_M (n + 1) K) * hg
    · field_simp
  have hchi : exAP_chi K - 1 = 2 * D := by
    rw [exAP_chi, hM.tsum_eq]
    ring
  refine ⟨hM.summable, ?_⟩
  rw [hchi]
  have hD1 := (hasSum_nat_add_iff' 1).2 hD
  have h00 : ((MvPowerSeries.coeff (Finsupp.single 0 0 + Finsupp.single 1 1) exAI_Phi : ℚ) : ℝ)
      = 0 := by
    rw [exAI_coeff_Phi_qdeg zero_lt_one, Rat.cast_zero]
  rw [Finset.sum_range_one, h00, zero_mul, sub_zero] at hD1
  convert hD1.mul_left 2 using 1
  funext m
  have hc : ((exAI_h m 1 : ℤ) : ℝ) = ((m : ℝ) + 1) *
      ((MvPowerSeries.coeff (Finsupp.single 0 (m + 1) + Finsupp.single 1 1) exAI_Phi : ℚ) : ℝ) := by
    have h1 := exAI_h_cast m 1
    rw [exAI_hQ] at h1
    have h2 : (((exAI_h m 1 : ℤ) : ℚ) : ℝ) = ((m : ℝ) + 1) *
        ((MvPowerSeries.coeff (Finsupp.single 0 (m + 1) + Finsupp.single 1 1) exAI_Phi : ℚ) :
          ℝ) := by
      rw [h1]
      push_cast
      ring
    exact_mod_cast h2
  have hn : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [hc]
  field_simp

/-- **The zero-field susceptibility near `K = 0`, in the variable `v = tanh K` (J59).** There
is `v₀ > 0` (namely `v₀ = 1/512`) such that for every `0 ≤ v < v₀`, at the coupling
`K = artanh v`: the moment series converges and
`χ(K) - 1 = 2 Σ_{m ≥ 1} (h_{m-1,1}/m) v^m`. -/
theorem exAP_chi_highT_exists : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 ≤ v → v < v₀ →
    (Summable fun n : ℕ ↦ exAE_M (n + 1) (Real.artanh v)) ∧
    HasSum (fun m : ℕ ↦ 2 * ((exAI_h m 1 : ℤ) : ℝ) / (m + 1) * v ^ (m + 1))
      (exAP_chi (Real.artanh v) - 1) := by
  refine ⟨1 / 512, by norm_num, fun v hv0 hv1 ↦ ?_⟩
  have ht : Real.tanh (Real.artanh v) = v := Real.tanh_artanh ⟨by linarith, by linarith⟩
  have h := exAP_chi_highT (Real.artanh v) (Real.artanh_nonneg hv0) (by rw [ht]; exact hv1)
  rwa [ht] at h

end Ising3D
