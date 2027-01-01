import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Consequences.Correlations.Ott
import Ising.Shared.Foundations.PressureSeries
import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Arithmetic.LowOrders.HighTemperature
import Ising.PaperII.Arithmetic.Kernels.Even
import Ising.Shared.Foundations.GibbsModel

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCSpecHeat`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ## Statements (appendix C, l.59)

Route: `p2W_zero_field_even` (2) writes `ψ(K) = log 2 + 3 log cosh K + F₃(tanh K)` with `F₃` a
convergent power series for `tanh² K < 1/100`; its coefficients through `v⁴` are `0, 0, 0, 0, 3`
(`p2V_ht_pressure` / `isotropicSeries`); differentiate twice by the chain rule (`d/dK = (1 - v²)
d/dv`) and multiply by `K² = artanh² v`. Moderate-hard (analytic composition). -/

/-- The coefficients `cₙ` of the isotropic series, as reals. -/
private def p2FC_aux_sh_c (n : ℕ) : ℝ := ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)

/-- The coefficients of the isotropic series are bounded by `192 · 800ⁿ`. -/
private theorem p2FC_aux_sh_bound (n : ℕ) : ‖p2FC_aux_sh_c n‖ * (1 / 800) ^ n ≤ 192 := by
  have h1 := abs_coeff_isotropicSeries_le n
  have h2 : (2 * (n : ℝ) + 1) ≤ 2 * 2 ^ n := by
    have h := Nat.lt_two_pow_self (n := n)
    have h3 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h
    linarith
  have h3 : (2 * (n : ℝ) + 1) ^ 3 ≤ (2 * 2 ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  rw [Real.norm_eq_abs, p2FC_aux_sh_c]
  calc |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * (1 / 800) ^ n
      ≤ 24 * (2 * 2 ^ n) ^ 3 * 100 ^ n * (1 / 800) ^ n := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
        gcongr
    _ = 192 * (8 * 100 * (1 / 800)) ^ n := by
        rw [mul_pow (8 * 100 : ℝ), mul_pow (8 : ℝ), mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
        ring
    _ = 192 := by norm_num

/-- The power series `∑ cₙ₊₃ sⁿ` of the shifted coefficients. -/
private def p2FC_aux_sh_ser : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n ↦ p2FC_aux_sh_c (n + 3)

/-- The sum `q(s) = ∑ cₙ₊₃ sⁿ`. -/
private def p2FC_aux_sh_q : ℝ → ℝ := p2FC_aux_sh_ser.sum

/-- The shifted series converges on the ball of radius `1/800`. -/
private theorem p2FC_aux_sh_hasFPS :
    HasFPowerSeriesOnBall p2FC_aux_sh_q p2FC_aux_sh_ser 0 (1 / 800 : NNReal) := by
  have hr : ((1 / 800 : NNReal) : ENNReal) ≤ p2FC_aux_sh_ser.radius := by
    refine p2FC_aux_sh_ser.le_radius_of_bound (192 * 800 ^ 3) fun n ↦ ?_
    rw [p2FC_aux_sh_ser, FormalMultilinearSeries.ofScalars_norm]
    have h := p2FC_aux_sh_bound (n + 3)
    have he : ‖p2FC_aux_sh_c (n + 3)‖ * (((1 / 800 : NNReal) : ℝ)) ^ n =
        ‖p2FC_aux_sh_c (n + 3)‖ * (1 / 800) ^ (n + 3) * 800 ^ 3 := by
      push_cast
      ring
    rw [he]
    nlinarith
  exact (p2FC_aux_sh_ser.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)).mono
    (by norm_num) hr

/-- `q` is analytic on the ball of radius `1/800`. -/
private theorem p2FC_aux_sh_q_analytic :
    AnalyticOnNhd ℝ p2FC_aux_sh_q (Metric.ball 0 (1 / 800)) := by
  have h := p2FC_aux_sh_hasFPS.analyticOnNhd
  rw [Metric.eball_coe] at h
  simpa using h

/-- The series of `q` converges to `q`. -/
private theorem p2FC_aux_sh_q_hasSum {s : ℝ} (hs : |s| < 1 / 800) :
    HasSum (fun n ↦ p2FC_aux_sh_c (n + 3) * s ^ n) (p2FC_aux_sh_q s) := by
  have hmem : s ∈ Metric.eball (0 : ℝ) ((1 / 800 : NNReal) : ENNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    simpa using hs
  have h := p2FC_aux_sh_hasFPS.hasSum hmem
  simpa [p2FC_aux_sh_ser, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

/-- Near `K = 0`, `ψ(K) = log 2 + 3 log cosh K + 3 tanh⁴ K + tanh⁶ K · q(tanh² K)`. -/
private theorem p2FC_aux_sh_iso_eq (K : ℝ) (hK : Real.tanh K ^ 2 < 1 / 800) :
    isoPressure K = Real.log 2 + 3 * Real.log (Real.cosh K) + 3 * Real.tanh K ^ 4 +
      Real.tanh K ^ 6 * p2FC_aux_sh_q (Real.tanh K ^ 2) := by
  have hs : |Real.tanh K ^ 2| < 1 / 800 := by rwa [abs_of_nonneg (sq_nonneg _)]
  have h := p2FC_aux_sh_q_hasSum hs
  have h2 : HasSum (fun n ↦ p2FC_aux_sh_c (n + 3) * (Real.tanh K ^ 2) ^ (n + 3))
      ((Real.tanh K ^ 2) ^ 3 * p2FC_aux_sh_q (Real.tanh K ^ 2)) := by
    convert h.mul_left ((Real.tanh K ^ 2) ^ 3) using 1
    funext n
    ring
  have h3 : HasSum (fun n ↦ p2FC_aux_sh_c n * (Real.tanh K ^ 2) ^ n)
      ((Real.tanh K ^ 2) ^ 3 * p2FC_aux_sh_q (Real.tanh K ^ 2) +
        ∑ i ∈ Finset.range 3, p2FC_aux_sh_c i * (Real.tanh K ^ 2) ^ i) := by
    rw [← hasSum_nat_add_iff' 3]
    simpa using h2
  rw [isoPressure_eq_series K (by linarith)]
  simp only [p2FC_aux_sh_c] at h3
  rw [h3.tsum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries,
    coeff_one_isotropicSeries, coeff_two_isotropicSeries]
  push_cast
  ring

/-- `tanh = sinh / cosh` as functions. -/
private theorem p2FC_aux_sh_tanh_fun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
  funext fun x ↦ Real.tanh_eq_sinh_div_cosh x

/-- `tanh' = 1 - tanh²`. -/
private theorem p2FC_aux_sh_tanh_hasDeriv (K : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh K ^ 2) K := by
  have hc := (Real.cosh_pos K).ne'
  have h := (Real.hasDerivAt_sinh K).div (Real.hasDerivAt_cosh K) hc
  rw [p2FC_aux_sh_tanh_fun]
  convert h using 1
  beta_reduce
  field_simp

/-- `tanh` is `C²`. -/
private theorem p2FC_aux_sh_tanh_contDiff : ContDiff ℝ 2 Real.tanh := by
  rw [p2FC_aux_sh_tanh_fun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- For `K ≥ 0` with `tanh K ≤ 1/2`: `K ≤ 2 tanh K` and `K² = t² + 2t⁴/3 + O(t⁶)`. -/
private theorem p2FC_aux_sh_K_sq_nonneg {K : ℝ} (hK0 : 0 ≤ K) (hK : Real.tanh K ^ 2 ≤ 1 / 4) :
    K ^ 2 ≤ 4 * Real.tanh K ^ 2 ∧
      |K ^ 2 - Real.tanh K ^ 2 - 2 / 3 * Real.tanh K ^ 4| ≤ 6 * Real.tanh K ^ 6 := by
  set t := Real.tanh K with ht
  have ht0 : 0 ≤ t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hK0) (Real.cosh_pos K).le
  have ht1 : t ≤ 1 / 2 := by nlinarith
  have hlt : t < 1 := by linarith
  have hKt : K = Real.artanh t := (Real.artanh_tanh K).symm
  have hlo := Real.sum_range_le_artanh ht0 hlt 2
  have hhi := Real.artanh_le_sum_range_add ht0 hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  rw [← hKt] at hlo hhi
  norm_num at hlo hhi
  have hden : t ^ 5 / (1 - t ^ 2) ≤ 4 / 3 * t ^ 5 := by
    rw [div_le_iff₀ (by nlinarith)]
    have h5 : 0 ≤ t ^ 5 := by positivity
    nlinarith
  set e := K - t - t ^ 3 / 3 with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 4 / 3 * t ^ 5 := by linarith
  have ht3 : t ^ 3 ≤ t / 4 := by nlinarith
  have ht5 : t ^ 5 ≤ t / 16 := by nlinarith
  have hKle : K ≤ 2 * t := by linarith
  have hid : K ^ 2 - t ^ 2 - 2 / 3 * t ^ 4 = e * (K + t + t ^ 3 / 3) + t ^ 6 / 9 := by
    rw [he]
    ring
  refine ⟨by nlinarith, ?_⟩
  rw [hid, abs_le]
  have h6 : 0 ≤ t ^ 6 := by positivity
  have hsum : K + t + t ^ 3 / 3 ≤ 3 * t := by linarith
  have hsum0 : 0 ≤ K + t + t ^ 3 / 3 := by positivity
  have hprod : e * (K + t + t ^ 3 / 3) ≤ 4 / 3 * t ^ 5 * (3 * t) :=
    mul_le_mul he1 hsum hsum0 (by positivity)
  constructor <;> nlinarith [mul_nonneg he0 hsum0]

/-- `K² ≤ 4 tanh² K` and `|K² - t² - 2t⁴/3| ≤ 6 t⁶` when `tanh² K ≤ 1/4`. -/
private theorem p2FC_aux_sh_K_sq {K : ℝ} (hK : Real.tanh K ^ 2 ≤ 1 / 4) :
    K ^ 2 ≤ 4 * Real.tanh K ^ 2 ∧
      |K ^ 2 - Real.tanh K ^ 2 - 2 / 3 * Real.tanh K ^ 4| ≤ 6 * Real.tanh K ^ 6 := by
  rcases le_total 0 K with h0 | h0
  · exact p2FC_aux_sh_K_sq_nonneg h0 hK
  · have h := p2FC_aux_sh_K_sq_nonneg (K := -K) (by linarith) (by rwa [Real.tanh_neg, neg_sq])
    have e4 : (-Real.tanh K) ^ 4 = Real.tanh K ^ 4 := by ring
    have e6 : (-Real.tanh K) ^ 6 = Real.tanh K ^ 6 := by ring
    rwa [Real.tanh_neg, neg_sq, neg_sq, e4, e6] at h

/-- The open set `tanh² K < 1/800` on which the series representation holds. -/
private def p2FC_aux_sh_U : Set ℝ := {K | Real.tanh K ^ 2 < 1 / 800}

/-- `U` is open. -/
private theorem p2FC_aux_sh_U_open : IsOpen p2FC_aux_sh_U :=
  isOpen_lt (p2FC_aux_sh_tanh_contDiff.continuous.pow 2) continuous_const

/-- `U` is a neighbourhood of `0`. -/
private theorem p2FC_aux_sh_U_mem : p2FC_aux_sh_U ∈ 𝓝 (0 : ℝ) :=
  p2FC_aux_sh_U_open.mem_nhds (by simp [p2FC_aux_sh_U])

/-- `Q(K) = q(tanh² K)`. -/
private def p2FC_aux_sh_Q (K : ℝ) : ℝ := p2FC_aux_sh_q (Real.tanh K ^ 2)

/-- `W(K) = 3 + tanh² K · Q(K)`, so that `ψ = log 2 + 3 log cosh + tanh⁴ · W` on `U`. -/
private def p2FC_aux_sh_W (K : ℝ) : ℝ := 3 + Real.tanh K ^ 2 * p2FC_aux_sh_Q K

/-- The closed form of the pressure on `U`. -/
private def p2FC_aux_sh_G (K : ℝ) : ℝ :=
  Real.log 2 + 3 * Real.log (Real.cosh K) + Real.tanh K ^ 4 * p2FC_aux_sh_W K

/-- `Q` is `C²` on `U`. -/
private theorem p2FC_aux_sh_Q_contDiffOn : ContDiffOn ℝ 2 p2FC_aux_sh_Q p2FC_aux_sh_U := by
  have hq : ContDiffOn ℝ 2 p2FC_aux_sh_q (Metric.ball 0 (1 / 800)) :=
    p2FC_aux_sh_q_analytic.contDiffOn_of_completeSpace
  refine hq.comp (p2FC_aux_sh_tanh_contDiff.pow 2).contDiffOn fun K hK ↦ ?_
  simp only [p2FC_aux_sh_U, Set.mem_ofPred_eq] at hK
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hK

/-- `W` is `C²` on `U`. -/
private theorem p2FC_aux_sh_W_contDiffOn : ContDiffOn ℝ 2 p2FC_aux_sh_W p2FC_aux_sh_U :=
  contDiffOn_const.add ((p2FC_aux_sh_tanh_contDiff.pow 2).contDiffOn.mul
    p2FC_aux_sh_Q_contDiffOn)

/-- `G` is `C²` on `U`. -/
private theorem p2FC_aux_sh_G_contDiffOn : ContDiffOn ℝ 2 p2FC_aux_sh_G p2FC_aux_sh_U :=
  (contDiffOn_const.add (contDiffOn_const.mul (Real.contDiff_cosh.log fun x ↦
    (Real.cosh_pos x).ne').contDiffOn)).add
    ((p2FC_aux_sh_tanh_contDiff.pow 4).contDiffOn.mul p2FC_aux_sh_W_contDiffOn)

/-- On `U`, the zero-field pressure is `G`. -/
private theorem p2FC_aux_sh_psi_eq {K : ℝ} (hK : K ∈ p2FC_aux_sh_U) :
    p2F_psi3D (exAE_y K) 0 = p2FC_aux_sh_G K := by
  have h1 : p2F_psi3D (exAE_y K) 0 = isoPressure K := p2F_psi3D_eq K 0
  rw [h1, p2FC_aux_sh_iso_eq K hK, p2FC_aux_sh_G, p2FC_aux_sh_W, p2FC_aux_sh_Q]
  ring

/-- `V(K) = 2 (1 - tanh² K) Q(K) + tanh K · Q'(K)`, so that `W' = tanh · V` on `U`. -/
private def p2FC_aux_sh_V (K : ℝ) : ℝ :=
  2 * (1 - Real.tanh K ^ 2) * p2FC_aux_sh_Q K + Real.tanh K * deriv p2FC_aux_sh_Q K

/-- `W' = tanh · V` on `U`. -/
private theorem p2FC_aux_sh_W_hasDeriv {K : ℝ} (hK : K ∈ p2FC_aux_sh_U) :
    HasDerivAt p2FC_aux_sh_W (Real.tanh K * p2FC_aux_sh_V K) K := by
  have hQ : HasDerivAt p2FC_aux_sh_Q (deriv p2FC_aux_sh_Q K) K :=
    ((p2FC_aux_sh_Q_contDiffOn.contDiffAt (p2FC_aux_sh_U_open.mem_nhds hK)).differentiableAt
      (by norm_num)).hasDerivAt
  have h := (((p2FC_aux_sh_tanh_hasDeriv K).pow 2).mul hQ).const_add 3
  refine h.congr_deriv ?_
  simp only [p2FC_aux_sh_V, Pi.pow_apply]
  push_cast
  ring

/-- The second derivative of `G` on `U`. -/
private def p2FC_aux_sh_G2 (K : ℝ) : ℝ :=
  3 * (1 - Real.tanh K ^ 2) + (12 * Real.tanh K ^ 2 * (1 - Real.tanh K ^ 2) ^ 2 -
    8 * Real.tanh K ^ 4 * (1 - Real.tanh K ^ 2)) * p2FC_aux_sh_W K +
    8 * Real.tanh K ^ 3 * (1 - Real.tanh K ^ 2) * deriv p2FC_aux_sh_W K +
    Real.tanh K ^ 4 * deriv (deriv p2FC_aux_sh_W) K

/-- `G'` on `U`. -/
private theorem p2FC_aux_sh_G_hasDeriv {K : ℝ} (hK : K ∈ p2FC_aux_sh_U) :
    HasDerivAt p2FC_aux_sh_G (3 * Real.tanh K + 4 * Real.tanh K ^ 3 *
      (1 - Real.tanh K ^ 2) * p2FC_aux_sh_W K + Real.tanh K ^ 4 * deriv p2FC_aux_sh_W K) K := by
  have hW : HasDerivAt p2FC_aux_sh_W (deriv p2FC_aux_sh_W K) K :=
    ((p2FC_aux_sh_W_contDiffOn.contDiffAt (p2FC_aux_sh_U_open.mem_nhds hK)).differentiableAt
      (by norm_num)).hasDerivAt
  have hc := ((Real.hasDerivAt_cosh K).log (Real.cosh_pos K).ne').const_mul 3
  have h := (hc.const_add (Real.log 2)).add (((p2FC_aux_sh_tanh_hasDeriv K).pow 4).mul hW)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Real.tanh_eq_sinh_div_cosh]
  push_cast
  ring

/-- `G'' = G2` on `U`. -/
private theorem p2FC_aux_sh_G_deriv2 {K : ℝ} (hK : K ∈ p2FC_aux_sh_U) :
    deriv (deriv p2FC_aux_sh_G) K = p2FC_aux_sh_G2 K := by
  have hU := p2FC_aux_sh_U_open.mem_nhds hK
  have heq : deriv p2FC_aux_sh_G =ᶠ[𝓝 K] fun x ↦ 3 * Real.tanh x + 4 * Real.tanh x ^ 3 *
      (1 - Real.tanh x ^ 2) * p2FC_aux_sh_W x + Real.tanh x ^ 4 * deriv p2FC_aux_sh_W x := by
    filter_upwards [hU] with x hx
    exact (p2FC_aux_sh_G_hasDeriv hx).deriv
  rw [heq.deriv_eq]
  have hW : HasDerivAt p2FC_aux_sh_W (deriv p2FC_aux_sh_W K) K :=
    ((p2FC_aux_sh_W_contDiffOn.contDiffAt hU).differentiableAt (by norm_num)).hasDerivAt
  have hW' : HasDerivAt (deriv p2FC_aux_sh_W) (deriv (deriv p2FC_aux_sh_W) K) K :=
    (((p2FC_aux_sh_W_contDiffOn.deriv_of_isOpen p2FC_aux_sh_U_open (m := 1)
      (by norm_num)).contDiffAt hU).differentiableAt (by norm_num)).hasDerivAt
  have ht := p2FC_aux_sh_tanh_hasDeriv K
  have h := ((ht.const_mul 3).add (((ht.pow 3).const_mul 4).mul
    ((ht.pow 2).const_sub 1) |>.mul hW)).add ((ht.pow 4).mul hW')
  refine h.deriv.trans ?_
  simp only [p2FC_aux_sh_G2, Pi.pow_apply, Pi.mul_apply]
  push_cast
  ring

/-- The remainder factor `M` with `G'' = 3 + 33 tanh² + tanh⁴ · M` on `U`. -/
private def p2FC_aux_sh_M (K : ℝ) : ℝ :=
  -72 + 36 * Real.tanh K ^ 2 + 12 * (1 - Real.tanh K ^ 2) ^ 2 * p2FC_aux_sh_Q K -
    8 * (1 - Real.tanh K ^ 2) * p2FC_aux_sh_W K + 8 * (1 - Real.tanh K ^ 2) * p2FC_aux_sh_V K +
    deriv (deriv p2FC_aux_sh_W) K

/-- `G'' = 3 + 33 tanh² + tanh⁴ · M` on `U`. -/
private theorem p2FC_aux_sh_G2_eq {K : ℝ} (hK : K ∈ p2FC_aux_sh_U) :
    p2FC_aux_sh_G2 K = 3 + 33 * Real.tanh K ^ 2 + Real.tanh K ^ 4 * p2FC_aux_sh_M K := by
  have hW : p2FC_aux_sh_W K = 3 + Real.tanh K ^ 2 * p2FC_aux_sh_Q K := rfl
  rw [p2FC_aux_sh_G2, p2FC_aux_sh_M, (p2FC_aux_sh_W_hasDeriv hK).deriv]
  linear_combination (12 * Real.tanh K ^ 2 * (1 - Real.tanh K ^ 2) ^ 2) * hW

/-- `M` is continuous at `0`. -/
private theorem p2FC_aux_sh_M_cont : ContinuousAt p2FC_aux_sh_M 0 := by
  have hQ : ContinuousOn p2FC_aux_sh_Q p2FC_aux_sh_U := p2FC_aux_sh_Q_contDiffOn.continuousOn
  have hQ' : ContinuousOn (deriv p2FC_aux_sh_Q) p2FC_aux_sh_U :=
    (p2FC_aux_sh_Q_contDiffOn.deriv_of_isOpen p2FC_aux_sh_U_open (m := 1)
      (by norm_num)).continuousOn
  have hW : ContinuousOn p2FC_aux_sh_W p2FC_aux_sh_U := p2FC_aux_sh_W_contDiffOn.continuousOn
  have hW'' : ContinuousOn (deriv (deriv p2FC_aux_sh_W)) p2FC_aux_sh_U :=
    ((p2FC_aux_sh_W_contDiffOn.deriv_of_isOpen p2FC_aux_sh_U_open (m := 1)
      (by norm_num)).deriv_of_isOpen p2FC_aux_sh_U_open (m := 0) (by norm_num)).continuousOn
  have ht : Continuous Real.tanh := p2FC_aux_sh_tanh_contDiff.continuous
  have hT : ContinuousOn (fun K : ℝ ↦ Real.tanh K ^ 2) p2FC_aux_sh_U := (ht.pow 2).continuousOn
  have h1 : ContinuousOn (fun K : ℝ ↦ 1 - Real.tanh K ^ 2) p2FC_aux_sh_U :=
    continuousOn_const.sub hT
  have hV : ContinuousOn p2FC_aux_sh_V p2FC_aux_sh_U :=
    ((continuousOn_const.mul h1).mul hQ).add (ht.continuousOn.mul hQ')
  have hM : ContinuousOn p2FC_aux_sh_M p2FC_aux_sh_U :=
    ((((continuousOn_const.add (continuousOn_const.mul hT)).add
      ((continuousOn_const.mul (h1.pow 2)).mul hQ)).sub ((continuousOn_const.mul h1).mul hW)).add
      ((continuousOn_const.mul h1).mul hV)).add hW''
  exact hM.continuousAt p2FC_aux_sh_U_mem

/-- The final scalar estimate: `|K² (3 + 33 t² + t⁴ M) - (3t² + 35t⁴)| ≤ (4C + 90) |t⁶|`. -/
private theorem p2FC_aux_sh_final_bound {K t M C : ℝ} (ht : t ^ 2 < 1 / 800)
    (hK : K ^ 2 ≤ 4 * t ^ 2) (hE : |K ^ 2 - t ^ 2 - 2 / 3 * t ^ 4| ≤ 6 * t ^ 6)
    (hM : |M| ≤ C) :
    |K ^ 2 * (3 + 33 * t ^ 2 + t ^ 4 * M) - (3 * t ^ 2 + 35 * t ^ 4)| ≤ (4 * C + 90) * |t ^ 6| := by
  set E := K ^ 2 - t ^ 2 - 2 / 3 * t ^ 4 with hEdef
  have hid : K ^ 2 * (3 + 33 * t ^ 2 + t ^ 4 * M) - (3 * t ^ 2 + 35 * t ^ 4) =
      K ^ 2 * t ^ 4 * M + 3 * E + 33 * t ^ 2 * E + 22 * t ^ 6 := by
    rw [hEdef]
    ring
  have h2 : 0 ≤ t ^ 2 := sq_nonneg t
  have h4 : 0 ≤ t ^ 4 := by positivity
  have h6 : |t ^ 6| = t ^ 6 := abs_of_nonneg (by positivity)
  have hC : 0 ≤ C := (abs_nonneg M).trans hM
  have e1 : |K ^ 2 * t ^ 4 * M| ≤ 4 * C * t ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg K), abs_of_nonneg h4]
    calc K ^ 2 * t ^ 4 * |M| ≤ (4 * t ^ 2) * t ^ 4 * C := by gcongr
      _ = 4 * C * t ^ 6 := by ring
  have e2 : |3 * E| ≤ 18 * t ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have e3 : |33 * t ^ 2 * E| ≤ 33 * t ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 33 * t ^ 2)]
    calc 33 * t ^ 2 * |E| ≤ 33 * t ^ 2 * (6 * t ^ 6) := by gcongr
      _ ≤ 33 * t ^ 6 := by nlinarith [pow_nonneg h2 3]
  have e4 : |22 * t ^ 6| = 22 * t ^ 6 := abs_of_nonneg (by positivity)
  rw [hid, h6]
  calc |K ^ 2 * t ^ 4 * M + 3 * E + 33 * t ^ 2 * E + 22 * t ^ 6|
      ≤ |K ^ 2 * t ^ 4 * M| + |3 * E| + |33 * t ^ 2 * E| + |22 * t ^ 6| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ (4 * C + 90) * t ^ 6 := by nlinarith

/-- **(C:59)** "Applying `K² d²/dK²` gives `c(T, 0)/k_B = 3v² + 35v⁴ + O(v⁶)`": the zero-field
pressure is twice continuously differentiable near `K = 0`, and
`K² d²/dK² ψ_3D(e^{-4K}, 0) = 3 tanh² K + 35 tanh⁴ K + O(tanh⁶ K)` as `K → 0` (both signs, as in
`p2V_ht_pressure`). -/
theorem p2FC_ht_heat :
    (∀ᶠ K : ℝ in 𝓝 0, ContDiffAt ℝ 2 (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) K) ∧
    (fun K : ℝ ↦ K ^ 2 * deriv (deriv fun K' : ℝ ↦ p2F_psi3D (exAE_y K') 0) K -
        (3 * Real.tanh K ^ 2 + 35 * Real.tanh K ^ 4)) =O[𝓝 0] fun K : ℝ ↦ Real.tanh K ^ 6 := by
  refine ⟨?_, ?_⟩
  · filter_upwards [p2FC_aux_sh_U_mem] with K hK
    have hU := p2FC_aux_sh_U_open.mem_nhds hK
    refine (p2FC_aux_sh_G_contDiffOn.contDiffAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx using p2FC_aux_sh_psi_eq hx
  · have hψ : (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) =ᶠ[𝓝 0] p2FC_aux_sh_G := by
      filter_upwards [p2FC_aux_sh_U_mem] with x hx using p2FC_aux_sh_psi_eq hx
    obtain ⟨C, hC⟩ := (p2FC_aux_sh_M_cont.tendsto.isBigO_one ℝ).bound
    refine IsBigO.of_bound (4 * C + 90) ?_
    filter_upwards [hψ.deriv.deriv, hC, p2FC_aux_sh_U_mem] with K hK2 hKC hKU
    have hKU' : Real.tanh K ^ 2 < 1 / 800 := hKU
    rw [hK2, p2FC_aux_sh_G_deriv2 hKU, p2FC_aux_sh_G2_eq hKU]
    obtain ⟨hKsq, hE⟩ := p2FC_aux_sh_K_sq (K := K) (by linarith)
    rw [norm_one, mul_one, Real.norm_eq_abs] at hKC
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact p2FC_aux_sh_final_bound hKU' hKsq hE hKC

end Ising3D

end
