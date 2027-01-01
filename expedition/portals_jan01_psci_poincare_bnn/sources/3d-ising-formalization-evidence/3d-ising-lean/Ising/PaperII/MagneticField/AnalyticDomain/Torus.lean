import Ising.PaperII.MagneticField.AnalyticDomain.ZeroFree
import Ising.PaperII.MagneticField.AnalyticDomain.Cauchy
import Ising.PaperII.MagneticField.Transforms.PhiArrays

/-!
# The holomorphic logarithm of `P_L` and the coefficient bounds (stage ExAK, tex l.4012)

Paper: `cubic_ising_onsager.tex`, l.4012: "Summing the logarithms of the deletion ratios with the
branch normalized at `v = 0` gives `|log P_L| ≤ N log(23/14)`. Together with stabilization,
Cauchy's coefficient estimates imply …". The torus `T_L`, `L ≥ 2`, is a loop-free graph of
maximum degree at most six with `L³` vertices, and `P_L = exAI_P L` is its field polynomial
(`exAK_tr_P_eq`). Hence, for `exAK_logPa L` (the telescoped logarithm of `T_L`):

* `exAK_logPa_zero_left`, `exAK_exp_logPa`, `exAK_logPa_analyticAt`, `exAK_norm_logPa_le`:
  `exAK_logPa L` vanishes at `v = 0`, is an analytic logarithm of `P_L` at every point with
  `|v| ≤ 1/432`, `|q| ≤ 2`, and `|log P_L| ≤ L³ log(23/14)` for `|v| ≤ 1/512`, `|q| ≤ 2`;
* `exAK_tr_coeff_logP_le`: Cauchy, `|[v^m q^k] log P_L| 512^{-m} 2^k ≤ L³ log(23/14)`;
* `exAK_coeff_Phi_le`: by stabilisation, `|[v^m q^k] Φ| 512^{-m} 2^k ≤ log(23/14)`;
* `exAK_tr_hasSum_logPa`: on `exAK_D` the logarithm is the sum of the formal logarithm;
* `exAK_summable_Phia`: the series `Φ` converges absolutely on `exAK_D`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

noncomputable section

/-! ### The torus as a graph of maximum degree six -/

/-- The field polynomial `P_L` of eq. `field:source-poly` is the field polynomial of the torus
graph. -/
theorem exAK_tr_P_eq (L : ℕ) [NeZero L] : exAI_P L = exAK_gP (infraEdges L) := by
  unfold exAI_P exAK_gP
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [exAI_odd_eq_bdry]

/-- Every site of the torus lies on at most six bonds. -/
theorem exAK_tr_deg_le (L : ℕ) [NeZero L] (w : InfraSite L) :
    cubAA_deg (infraEdges L) w ≤ 6 := by
  rw [cubAA_deg, bulkModTwo_star_eq]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

/-- The torus graph has at most `L³` vertices. -/
theorem exAK_tr_card_verts_le (L : ℕ) [NeZero L] :
    (cubAA_verts (infraEdges L)).card ≤ L ^ 3 := by
  rw [← bulkModTwo_card_site L]
  exact Finset.card_le_univ _

/-- The value of the field polynomial of the torus graph is the value of `P_L`. -/
theorem exAK_tr_ev (L : ℕ) [NeZero L] (v q : ℂ) :
    exAK_ev (infraEdges L) v q = MvPolynomial.aeval ![v, q] (exAI_P L) := by
  rw [exAK_tr_P_eq]
  rfl

/-! ### The holomorphic logarithm of `P_L` -/

/-- **Normalisation** (tex l.4012): `exAK_logPa L` vanishes at `v = 0`, for every `q`. -/
theorem exAK_logPa_zero_left (L : ℕ) [NeZero L] (q : ℂ) : exAK_logPa L (0, q) = 0 :=
  exAK_glog_zero_left _ q

/-- **Zero-freeness of `P_L`** (tex l.4007-4012): for `L ≥ 2`, `P_L(v, q) ≠ 0` whenever
`|v| ≤ 1/432` and `|q| ≤ 2`. -/
theorem exAK_tr_P_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) {v q : ℂ} (hv : ‖v‖ ≤ 1 / 432)
    (hq : ‖q‖ ≤ 2) : MvPolynomial.aeval ![v, q] (exAI_P L) ≠ 0 := by
  rw [← exAK_tr_ev]
  exact (exAK_zeroFree _ (bulkModTwo_edges_not_isDiag L hL) (exAK_tr_deg_le L) hv hq).1

/-- **The logarithm of `P_L`** (tex l.4012): for `L ≥ 2`,
`exp (exAK_logPa L (v, q)) = P_L(v, q)` whenever `|v| ≤ 1/432` and `|q| ≤ 2`. -/
theorem exAK_exp_logPa {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℂ × ℂ} (hv : ‖p.1‖ ≤ 1 / 432)
    (hq : ‖p.2‖ ≤ 2) :
    Complex.exp (exAK_logPa L p) = MvPolynomial.aeval ![p.1, p.2] (exAI_P L) := by
  rw [← exAK_tr_ev]
  exact exAK_exp_glog _ (bulkModTwo_edges_not_isDiag L hL) (exAK_tr_deg_le L) hv hq

/-- **The logarithmic bound** (tex l.4012): for `L ≥ 2`, `|log P_L(v, q)| ≤ N log(23/14)`,
`N = L³`, whenever `|v| ≤ 1/512` and `|q| ≤ 2`. -/
theorem exAK_norm_logPa_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℂ × ℂ}
    (hv : ‖p.1‖ ≤ 1 / 512) (hq : ‖p.2‖ ≤ 2) :
    ‖exAK_logPa L p‖ ≤ (L : ℝ) ^ 3 * Real.log (23 / 14) := by
  refine (exAK_norm_glog_le _ (bulkModTwo_edges_not_isDiag L hL) (exAK_tr_deg_le L) hv
    hq).trans ?_
  have hlog : 0 ≤ Real.log (23 / 14) := Real.log_nonneg (by norm_num)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast exAK_tr_card_verts_le L) hlog

/-- **Holomorphy** (tex l.4012): for `L ≥ 2`, `exAK_logPa L` is analytic at every point with
`|v| ≤ 1/432`, `|q| ≤ 2`. -/
theorem exAK_logPa_analyticAt {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℂ × ℂ}
    (hv : ‖p.1‖ ≤ 1 / 432) (hq : ‖p.2‖ ≤ 2) : AnalyticAt ℂ (exAK_logPa L) p :=
  exAK_glog_analyticAt _ (bulkModTwo_edges_not_isDiag L hL) (exAK_tr_deg_le L) hv hq

/-- **Uniqueness** (tex l.4012): for `L ≥ 2`, every continuous logarithm of `P_L` on the
polydisc `exAK_D` that vanishes at the origin equals `exAK_logPa L` there. -/
theorem exAK_logPa_unique {L : ℕ} [NeZero L] (hL : 2 ≤ L) {M : ℂ × ℂ → ℂ}
    (hM : ContinuousOn M exAK_D) (hM0 : M (0, 0) = 0)
    (hMexp : ∀ p ∈ exAK_D, Complex.exp (M p) = MvPolynomial.aeval ![p.1, p.2] (exAI_P L)) :
    Set.EqOn M (exAK_logPa L) exAK_D :=
  exAK_glog_unique _ (bulkModTwo_edges_not_isDiag L hL) (exAK_tr_deg_le L) hM hM0
    fun p hp ↦ by rw [hMexp p hp, exAK_tr_ev]

/-- `exAK_logPa L` is continuous on the closed polydisc `|v| ≤ 1/512`, `|q| ≤ 2`. -/
theorem exAK_tr_continuousOn_logPa {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ContinuousOn (exAK_logPa L) {p : ℂ × ℂ | ‖p.1‖ ≤ 1 / 512 ∧ ‖p.2‖ ≤ 2} := fun p hp ↦
  (exAK_logPa_analyticAt hL (hp.1.trans (by norm_num)) hp.2).continuousAt.continuousWithinAt

/-! ### Cauchy's estimates -/

/-- **Cauchy's estimate in finite volume** (tex l.4012): for `L ≥ 2` and all `m`, `k`,
`|[v^m q^k] log P_L| (1/512)^m 2^k ≤ L³ log(23/14)`. -/
theorem exAK_tr_coeff_logP_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (m k : ℕ) :
    |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) : ℚ) : ℝ)| *
      ((1 / 512) ^ m * 2 ^ k) ≤ (L : ℝ) ^ 3 * Real.log (23 / 14) :=
  exAK_cau_coeff_bound (exAI_P L) (exAI_constantCoeff_P L) (by norm_num) (by norm_num)
    (exAK_logPa L) (exAK_logPa_zero_left L 0) (exAK_tr_continuousOn_logPa hL)
    (fun _ hv hq ↦ exAK_exp_logPa hL (hv.trans (by norm_num)) hq)
    (fun _ hv hq ↦ exAK_norm_logPa_le hL hv hq) m k

/-- **Cauchy's estimate for `Φ`** (tex l.4012): for all `m`, `k`,
`|[v^m q^k] Φ| (1/512)^m 2^k ≤ log(23/14)`, i.e. `|[v^m q^k] Φ| ≤ 512^m 2^{-k} log(23/14)`
(stabilisation on the torus of side `m + 3`). -/
theorem exAK_coeff_Phi_le (m k : ℕ) :
    |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi : ℚ) : ℝ)| *
      ((1 / 512) ^ m * 2 ^ k) ≤ Real.log (23 / 14) := by
  have h := exAK_tr_coeff_logP_le (L := m + 3) (by omega) m k
  rw [exAI_coeff_logP_stable (L := m + 3) (by omega) (by omega) k] at h
  push_cast at h
  rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-! ### The coefficients as complex numbers -/

/-- The coefficient `[v^m q^k] Φ`, `e = (m, k)`, as a complex number. -/
def exAK_phiC (e : ℕ × ℕ) : ℂ :=
  ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) exAI_Phi : ℚ) : ℂ)

/-- The normalised finite-volume coefficient `L⁻³ [v^m q^k] log P_L`, `e = (m, k)`, as a complex
number. -/
def exAK_tr_uC (L : ℕ) [NeZero L] (e : ℕ × ℕ) : ℂ :=
  ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) (exAI_logP L) : ℚ) : ℂ) /
    (L : ℂ) ^ 3

/-- `exAK_Phia` is the sum of the series with coefficients `exAK_phiC`. -/
theorem exAK_Phia_eq (p : ℂ × ℂ) :
    exAK_Phia p = ∑' e : ℕ × ℕ, exAK_phiC e * p.1 ^ e.1 * p.2 ^ e.2 := rfl

/-- `|[v^m q^k] Φ| (1/512)^m 2^k ≤ log(23/14)`, in complex form. -/
theorem exAK_tr_norm_phiC_le (e : ℕ × ℕ) :
    ‖exAK_phiC e‖ * ((1 / 512) ^ e.1 * 2 ^ e.2) ≤ Real.log (23 / 14) := by
  rw [exAK_phiC, Complex.norm_ratCast]
  exact exAK_coeff_Phi_le e.1 e.2

/-- `|L⁻³ [v^m q^k] log P_L| (1/512)^m 2^k ≤ log(23/14)` for `L ≥ 2`, in complex form. -/
theorem exAK_tr_norm_uC_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (e : ℕ × ℕ) :
    ‖exAK_tr_uC L e‖ * ((1 / 512) ^ e.1 * 2 ^ e.2) ≤ Real.log (23 / 14) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  rw [exAK_tr_uC, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ratCast,
    div_mul_eq_mul_div, div_le_iff₀ hL3, mul_comm (Real.log _)]
  exact exAK_tr_coeff_logP_le hL e.1 e.2

/-- **Stabilisation** (tex l.4000): for `L ≥ 3` and `m < L` the normalised finite-volume
coefficient is the coefficient of `Φ`. -/
theorem exAK_tr_uC_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) {e : ℕ × ℕ} (he : e.1 < L) :
    exAK_tr_uC L e = exAK_phiC e := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [exAK_tr_uC, exAK_phiC, exAI_coeff_logP_stable hL he e.2]
  push_cast
  field_simp

/-- A monomial term with `|c| (1/512)^m 2^k ≤ C` is bounded by the geometric term
`C (512|v|)^m (|q|/2)^k`. -/
theorem exAK_tr_term_le {c : ℂ} {C : ℝ} {m k : ℕ} (hc : ‖c‖ * ((1 / 512) ^ m * 2 ^ k) ≤ C)
    (v q : ℂ) : ‖c * v ^ m * q ^ k‖ ≤ C * ((512 * ‖v‖) ^ m * (‖q‖ / 2) ^ k) := by
  have h1 : ‖v‖ ^ m = (1 / 512 : ℝ) ^ m * (512 * ‖v‖) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have h2 : ‖q‖ ^ k = (2 : ℝ) ^ k * (‖q‖ / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have h : ‖c * v ^ m * q ^ k‖ =
      ‖c‖ * ((1 / 512) ^ m * 2 ^ k) * ((512 * ‖v‖) ^ m * (‖q‖ / 2) ^ k) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, h1, h2]
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- The double geometric series `Σ_{m,k} C a^m b^k` converges for `0 ≤ a, b < 1`. -/
theorem exAK_tr_summable_geom {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1)
    (C : ℝ) : Summable fun e : ℕ × ℕ ↦ C * (a ^ e.1 * b ^ e.2) :=
  ((summable_geometric_of_lt_one ha0 ha).mul_of_nonneg (summable_geometric_of_lt_one hb0 hb)
    (fun _ ↦ pow_nonneg ha0 _) (fun _ ↦ pow_nonneg hb0 _)).mul_left C

/-! ### The series on the polydisc -/

/-- **The logarithm is the sum of its Taylor series** (tex l.4012): for `L ≥ 2` and
`(v, q) ∈ exAK_D`, `log P_L(v, q) = Σ_{m,k} [v^m q^k] log P_L · v^m q^k`, the formal logarithm
`exAI_logP L` summed at the point. -/
theorem exAK_tr_hasSum_logPa {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℂ × ℂ} (hp : p ∈ exAK_D) :
    HasSum (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        (exAI_logP L) : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2) (exAK_logPa L p) :=
  exAK_cau_hasSum (exAI_P L) (exAI_constantCoeff_P L) (by norm_num) (by norm_num)
    (exAK_logPa L) (exAK_logPa_zero_left L 0) (exAK_tr_continuousOn_logPa hL)
    (fun _ hv hq ↦ exAK_exp_logPa hL (hv.trans (by norm_num)) hq)
    (fun _ hv hq ↦ exAK_norm_logPa_le hL hv hq) hp.1 hp.2

/-- The normalised logarithm `L⁻³ log P_L` is the sum of the series with the normalised
coefficients, on `exAK_D`. -/
theorem exAK_tr_hasSum_uC {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℂ × ℂ} (hp : p ∈ exAK_D) :
    HasSum (fun e : ℕ × ℕ ↦ exAK_tr_uC L e * p.1 ^ e.1 * p.2 ^ e.2)
      (exAK_logPa L p / (L : ℂ) ^ 3) := by
  have h := (exAK_tr_hasSum_logPa hL hp).div_const ((L : ℂ) ^ 3)
  have heq : (fun e : ℕ × ℕ ↦ exAK_tr_uC L e * p.1 ^ e.1 * p.2 ^ e.2) = fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        (exAI_logP L) : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2 / (L : ℂ) ^ 3 := by
    funext e
    rw [exAK_tr_uC]
    ring
  rw [heq]
  exact h

/-- **Absolute convergence of `Φ`** (tex l.791-793): at every point of the polydisc
`|v| < 1/512`, `|q| < 2` the series `Σ_{m,k} [v^m q^k] Φ · v^m q^k` converges absolutely. -/
theorem exAK_summable_Phia {p : ℂ × ℂ} (hp : p ∈ exAK_D) :
    Summable fun e : ℕ × ℕ ↦ ‖exAK_phiC e * p.1 ^ e.1 * p.2 ^ e.2‖ := by
  have h1 := hp.1
  have h2 := hp.2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ exAK_tr_term_le (exAK_tr_norm_phiC_le e) p.1 p.2)
    (exAK_tr_summable_geom (by positivity) (by linarith) (by positivity) (by linarith) _)

/-- On `exAK_D` the value `exAK_Phia p` is the (unconditional) sum of the series `Φ`. -/
theorem exAK_hasSum_Phia {p : ℂ × ℂ} (hp : p ∈ exAK_D) :
    HasSum (fun e : ℕ × ℕ ↦ exAK_phiC e * p.1 ^ e.1 * p.2 ^ e.2) (exAK_Phia p) :=
  (exAK_summable_Phia hp).of_norm.hasSum

end

end Ising3D
