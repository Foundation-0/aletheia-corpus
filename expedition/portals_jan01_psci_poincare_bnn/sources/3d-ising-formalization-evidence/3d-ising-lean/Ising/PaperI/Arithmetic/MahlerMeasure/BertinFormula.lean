import Ising.PaperI.Arithmetic.MahlerMeasure.EulerProducts
import Ising.Shared.ModularForms.LevelSix.Main
import Ising.PaperI.Arithmetic.MahlerMeasure.Measure

/-!
# Bertin's evaluation of the Mahler measure on the level-six family (Appendix C.1)

Appendix C.1 of `manuscript/ising_obstructions_combined.tex` (l.2880-2905, "Normalization of
`eq:bertin`") cites Bertin's theorem: for `0 < s ≪ 1`, `q = s²`,
`v = s (E(q) E(q⁶) / (E(q²) E(q³)))⁶` (`E(x) = ∏_{k ≥ 1} (1 - x^k)`) and `κ = v + 1/v > 6`,

`m(L - κ) = ∫_{[0,1]³} log |L(θ) - κ| dθ
  = -log s + Σ_{n ≥ 1} (σ₃(n)/n) (4 qⁿ - 8 q^{2n} + 12 q^{3n} - 24 q^{6n})`,

`L(θ) = Σ_i 2 cos(2π θ_i)`. The library does not import Bertin's theorem; this file REPROVES the
formula for this family on an interval `0 < s < s₀`, from the formal identity
`bridge_prop41` (`κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`) and the Mahler-measure
normalisation `combR_mahler_normalization` (`m(L - κ) = log κ + log Φ(1/κ)`):

* `combRB_germ_V`: the formal series `v = bridgeV` converges near `0` with sum `combRB_v`;
* `combRB_bridge_eventually`: both sides of `bridge_prop41` are evaluated at small real `s`
  (germs of convergent series are closed under products, inverses and substitution,
  `CombRBEval.lean`; the Euler products are the real infinite products, `CombRBEuler.lean`);
* `combRB_bertin_real`: `κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` as real numbers;
* `combRB_product_form` (l.2903-2905): `m(L - κ) = -log s - 4 log D(s²) + 8 log D(s⁴)
  - 12 log D(s⁶) + 24 log D(s¹²)`;
* `combRB_bertin`: Bertin's series, via `log D(x) = -Σ_n (σ₃(n)/n) xⁿ` (`combRB_log_D`);
* `combRB_eta_quotient`: `v` is the eta quotient `(η(τ) η(6τ) / (η(2τ) η(3τ)))⁶` at `τ = i t`,
  `s = e^{-π t}`, for Mathlib's Dedekind eta function.

The radius `s₀` is not explicit: it is the size of a neighbourhood of `0` on which the finitely
many germ evaluations hold.
-/

open Filter Topology
open scoped PowerSeries
open PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The real functions -/

/-- `v(s) = s (E(q) E(q⁶) / (E(q²) E(q³)))⁶` with `q = s²` and `E(x) = ∏_{k ≥ 1} (1 - x^k)`
(`combRB_E`): the eta quotient `(η(τ) η(6τ) / (η(2τ) η(3τ)))⁶` at `s = e^{πiτ}`. -/
def combRB_v (s : ℝ) : ℝ :=
  s * (combRB_E (s ^ 2) * combRB_E ((s ^ 2) ^ 6) /
    (combRB_E ((s ^ 2) ^ 2) * combRB_E ((s ^ 2) ^ 3))) ^ 6

/-- `κ(s) = v(s) + 1/v(s)`. -/
def combRB_kappa (s : ℝ) : ℝ := combRB_v s + (combRB_v s)⁻¹

/-- `w(s) = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶ = v(s)/s`. -/
def combRB_w (s : ℝ) : ℝ :=
  (combRB_E (s ^ 2) * combRB_E (s ^ 12) * (combRB_E (s ^ 4) * combRB_E (s ^ 6))⁻¹) ^ 6

/-- `R(s) = D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` with `D(x) = ∏_{k ≥ 1} (1 - x^k)^{k²}`
(`combRB_D`). -/
def combRB_R (s : ℝ) : ℝ :=
  combRB_D (s ^ 4) ^ 8 * combRB_D (s ^ 12) ^ 24 *
    (combRB_D (s ^ 2) ^ 4 * combRB_D (s ^ 6) ^ 12)⁻¹

/-- `v(s) = s w(s)`. -/
theorem combRB_v_eq (s : ℝ) : combRB_v s = s * combRB_w s := by
  rw [combRB_v, combRB_w, div_eq_mul_inv, ← pow_mul, ← pow_mul, ← pow_mul]

/-! ### The germs of the formal series of Proposition 4.1 -/

/-- The series `w = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶` converges near `0`, with sum `w(s)`. -/
theorem combRB_germ_W : combRB_germ bridgeW combRB_w := by
  have hc : constantCoeff (bridgeExpand 4 (bridgeEta ℚ) * bridgeExpand 6 (bridgeEta ℚ)) ≠ 0 := by
    rw [map_mul, bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
    norm_num
  exact combRB_germ_pow (combRB_germ_mul (combRB_germ_mul
    (combRB_germ_expand combRB_germ_eta (NeZero.ne 2))
    (combRB_germ_expand combRB_germ_eta (NeZero.ne 12)))
    (combRB_germ_inv (combRB_germ_mul (combRB_germ_expand combRB_germ_eta (NeZero.ne 4))
      (combRB_germ_expand combRB_germ_eta (NeZero.ne 6))) hc)) 6

/-- **The eta quotient as a convergent series**: the formal series `v = bridgeV` converges
absolutely near `0`, and its sum is `v(s) = s (E(q) E(q⁶) / (E(q²) E(q³)))⁶`, `q = s²`. -/
theorem combRB_germ_V : combRB_germ bridgeV combRB_v :=
  combRB_germ_congr (combRB_germ_mul combRB_germ_X combRB_germ_W)
    (Eventually.of_forall fun s ↦ (combRB_v_eq s).symm)

/-- The series `1/κ = v/(1 + v²)` converges near `0`, with sum `v(s)/(1 + v(s)²)`. -/
theorem combRB_germ_T :
    combRB_germ (bridgeV * (1 + bridgeV ^ 2)⁻¹)
      fun s ↦ combRB_v s * (1 + combRB_v s ^ 2)⁻¹ := by
  have hc : constantCoeff (1 + bridgeV ^ 2) ≠ 0 := by
    simp [bridge_V_constantCoeff]
  exact combRB_germ_mul combRB_germ_V
    (combRB_germ_inv (combRB_germ_add combRB_germ_one (combRB_germ_pow combRB_germ_V 2)) hc)

/-- The real coefficients of `Φ` over `ℚ` are the integer coefficients of `cubicPhi`. -/
theorem combRB_phi_coeff (k : ℕ) :
    ((coeff k bridgePhi : ℚ) : ℝ) = ((coeff k cubicPhi : ℤ) : ℝ) := by
  rw [bridgePhi, coeff_map]
  simp

/-- The majorant of the lattice return product `Φ` converges at radius `1/7`
(`|c_n| ≤ 6^n`). -/
theorem combRB_phi_summable :
    Summable fun k ↦ |((coeff k bridgePhi : ℚ) : ℝ)| * (1 / 7 : ℝ) ^ k := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num))
  have e : (6 / 7 : ℝ) ^ k = 6 ^ k * (1 / 7) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [combRB_phi_coeff, e]
  exact mul_le_mul_of_nonneg_right (combR_mahler_coeff_abs_le k) (by positivity)

/-- The series `Φ(v/(1 + v²))` converges near `0`, with sum `Σ_k c_k (v(s)/(1 + v(s)²))^k`. -/
theorem combRB_germ_phi :
    combRB_germ (PowerSeries.subst (bridgeV * (1 + bridgeV ^ 2)⁻¹) bridgePhi)
      fun s ↦ ∑' k, ((coeff k bridgePhi : ℚ) : ℝ) *
        (combRB_v s * (1 + combRB_v s ^ 2)⁻¹) ^ k := by
  have h0 : constantCoeff (bridgeV * (1 + bridgeV ^ 2)⁻¹) = 0 := by
    rw [map_mul, bridge_V_constantCoeff, zero_mul]
  exact combRB_germ_subst combRB_germ_T h0 (by norm_num : (0 : ℝ) < 1 / 7)
    combRB_phi_summable

/-- The series `D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` converges near `0`, with sum `R(s)`. -/
theorem combRB_germ_R : combRB_germ bridgeRHS combRB_R := by
  have hc : constantCoeff (bridgeExpand 2 (bridgeDq ℚ) ^ 4 * bridgeExpand 6 (bridgeDq ℚ) ^ 12)
      ≠ 0 := by
    rw [map_mul, map_pow, map_pow, bridge_Dq_expand_constantCoeff,
      bridge_Dq_expand_constantCoeff]
    norm_num
  exact combRB_germ_mul (combRB_germ_mul
    (combRB_germ_pow (combRB_germ_expand combRB_germ_Dq (NeZero.ne 4)) 8)
    (combRB_germ_pow (combRB_germ_expand combRB_germ_Dq (NeZero.ne 12)) 24))
    (combRB_germ_inv (combRB_germ_mul
      (combRB_germ_pow (combRB_germ_expand combRB_germ_Dq (NeZero.ne 2)) 4)
      (combRB_germ_pow (combRB_germ_expand combRB_germ_Dq (NeZero.ne 6)) 12)) hc)

/-- **Proposition 4.1 evaluated near `0`**: for real `s` near `0`,
`(1 + v²) Σ_k c_k (v/(1 + v²))^k = w R(s)`, the two sides of `bridge_prop41` summed at `s`. -/
theorem combRB_bridge_eventually :
    ∀ᶠ s in 𝓝 (0 : ℝ), (1 + combRB_v s ^ 2) * ∑' k, ((coeff k bridgePhi : ℚ) : ℝ) *
      (combRB_v s * (1 + combRB_v s ^ 2)⁻¹) ^ k = combRB_w s * combRB_R s := by
  have hL := combRB_germ_mul (combRB_germ_add combRB_germ_one (combRB_germ_pow combRB_germ_V 2))
    combRB_germ_phi
  rw [bridge_prop41] at hL
  filter_upwards [hL, combRB_germ_mul combRB_germ_W combRB_germ_R] with s h1 h2
  exact combRB_eval_unique h1 h2

/-! ### The interval `0 < s < s₀` -/

/-- `w(s) > 0` for `0 < s < 1`. -/
theorem combRB_w_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < combRB_w s := by
  have hE : ∀ d : ℕ, d ≠ 0 → 0 < combRB_E (s ^ d) := fun d hd ↦
    combRB_E_pos (by
      rw [abs_pow, abs_of_pos hs0]
      exact pow_lt_one₀ hs0.le hs1 hd)
  exact pow_pos (mul_pos (mul_pos (hE 2 (by norm_num)) (hE 12 (by norm_num)))
    (inv_pos.2 (mul_pos (hE 4 (by norm_num)) (hE 6 (by norm_num))))) 6

/-- **The core of Appendix C.1 on an interval**: there is `s₀ ∈ (0, 1]` such that for
`0 < s < s₀` the series `v` converges absolutely at `s` with sum `v(s) > 0`, `κ = v + 1/v > 6`,
and `κ exp(-Σ_{m ≥ 1} u_m / (m κ^m)) = s⁻¹ R(s)` (`u_m` the number of closed walks of length
`m` on `ℤ³`; the exponential is `Φ(1/κ)`). -/
theorem combRB_core :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      combRB_eval bridgeV s (combRB_v s) ∧ 0 < combRB_v s ∧ 6 < combRB_kappa s ∧
      combRB_kappa s * Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) /
        (((m : ℝ) + 1) * combRB_kappa s ^ (m + 1))) = s⁻¹ * combRB_R s := by
  have hev := (combRB_germ_V.and (combRB_germ_small combRB_germ_V bridge_V_constantCoeff
    (by norm_num : (0 : ℝ) < 1 / 6))).and combRB_bridge_eventually
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun s hs0 hs ↦ ?_⟩
  have hs1 : s < 1 := hs.trans_le (min_le_right _ _)
  obtain ⟨⟨hV, hsmall⟩, hid⟩ := hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hs.trans_le (min_le_left _ _))
  have hw : 0 < combRB_w s := combRB_w_pos hs0 hs1
  have hv : 0 < combRB_v s := by
    rw [combRB_v_eq]
    exact mul_pos hs0 hw
  have hv6 : combRB_v s < 1 / 6 := by
    have h1 := (combRB_eval_abs_le hV).trans_lt hsmall
    rwa [abs_of_pos hv] at h1
  have hκ : 6 < combRB_kappa s := by
    have h1 : 6 < (combRB_v s)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hv]
      linarith
    rw [combRB_kappa]
    linarith
  have hκ0 : 0 < combRB_kappa s := by linarith
  have hinv : (combRB_kappa s)⁻¹ = combRB_v s * (1 + combRB_v s ^ 2)⁻¹ := by
    rw [combRB_kappa]
    field_simp
    ring
  obtain ⟨-, hΦ⟩ := combR_mahler_normalization (combRB_kappa s) hκ
  have hsum : ∑' k, ((coeff k bridgePhi : ℚ) : ℝ) *
      (combRB_v s * (1 + combRB_v s ^ 2)⁻¹) ^ k =
      Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) /
        (((m : ℝ) + 1) * combRB_kappa s ^ (m + 1))) := by
    rw [← hinv, ← hΦ.tsum_eq]
    exact tsum_congr fun k ↦ by rw [combRB_phi_coeff]
  rw [hsum] at hid
  refine ⟨hV, hv, hκ, ?_⟩
  have hκv : combRB_kappa s * combRB_v s = 1 + combRB_v s ^ 2 := by
    rw [combRB_kappa]
    field_simp
    ring
  have h2 : combRB_kappa s * combRB_v s * Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) /
      (((m : ℝ) + 1) * combRB_kappa s ^ (m + 1))) = combRB_w s * combRB_R s := by
    rw [hκv]
    exact hid
  rw [combRB_v_eq] at h2
  have h3 : combRB_kappa s * Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) /
      (((m : ℝ) + 1) * combRB_kappa s ^ (m + 1))) * (s * combRB_w s) =
      s⁻¹ * combRB_R s * (s * combRB_w s) := by
    have e : s⁻¹ * combRB_R s * (s * combRB_w s) = combRB_w s * combRB_R s := by
      field_simp
    rw [e, ← h2]
    ring
  exact mul_right_cancel₀ (mul_pos hs0 hw).ne' h3

/-- `D(s^d) > 0` for `0 < s < 1` and `d ≥ 1`. -/
theorem combRB_D_pow_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {d : ℕ} (hd : d ≠ 0) :
    0 < combRB_D (s ^ d) :=
  combRB_D_pos (by
    rw [abs_pow, abs_of_pos hs0]
    exact pow_lt_one₀ hs0.le hs1 hd)

/-- `log R(s) = 8 log D(s⁴) + 24 log D(s¹²) - 4 log D(s²) - 12 log D(s⁶)` for `0 < s < 1`. -/
theorem combRB_log_R {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.log (combRB_R s) = 8 * Real.log (combRB_D (s ^ 4)) + 24 * Real.log (combRB_D (s ^ 12)) -
      4 * Real.log (combRB_D (s ^ 2)) - 12 * Real.log (combRB_D (s ^ 6)) := by
  have h2 := (combRB_D_pow_pos hs0 hs1 (d := 2) (by norm_num)).ne'
  have h4 := (combRB_D_pow_pos hs0 hs1 (d := 4) (by norm_num)).ne'
  have h6 := (combRB_D_pow_pos hs0 hs1 (d := 6) (by norm_num)).ne'
  have h12 := (combRB_D_pow_pos hs0 hs1 (d := 12) (by norm_num)).ne'
  rw [combRB_R, Real.log_mul (mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ h12))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h6))), Real.log_inv,
    Real.log_mul (pow_ne_zero _ h4) (pow_ne_zero _ h12),
    Real.log_mul (pow_ne_zero _ h2) (pow_ne_zero _ h6), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-! ### The theorems of Appendix C.1 -/

/-- **`eq:bertin` on a real interval** (Appendix C.1, l.2905): there is `s₀ > 0` such that for
`0 < s < s₀`, with `κ = v + 1/v > 6`, the series `Φ(1/κ) = Σ_n c_n κ^{-n}` of the lattice return
product converges and
`κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` as real numbers, where
`D(x) = ∏_{k ≥ 1} (1 - x^k)^{k²}` is the real infinite product. -/
theorem combRB_bertin_real :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      6 < combRB_kappa s ∧
      Summable (fun n : ℕ ↦ ((coeff n cubicPhi : ℤ) : ℝ) * (combRB_kappa s)⁻¹ ^ n) ∧
      combRB_kappa s * ∑' n : ℕ, ((coeff n cubicPhi : ℤ) : ℝ) * (combRB_kappa s)⁻¹ ^ n =
        s⁻¹ * (combRB_D (s ^ 4) ^ 8 * combRB_D (s ^ 12) ^ 24 /
          (combRB_D (s ^ 2) ^ 4 * combRB_D (s ^ 6) ^ 12)) := by
  obtain ⟨s₀, hs₀, -, h⟩ := combRB_core
  refine ⟨s₀, hs₀, fun s hs0 hs ↦ ?_⟩
  obtain ⟨-, -, hκ, hid⟩ := h s hs0 hs
  obtain ⟨-, hΦ⟩ := combR_mahler_normalization (combRB_kappa s) hκ
  refine ⟨hκ, hΦ.summable, ?_⟩
  rw [hΦ.tsum_eq, hid, combRB_R, div_eq_mul_inv]

/-- **Appendix C.1, the product form** (l.2903-2905): there is `s₀ > 0` such that for
`0 < s < s₀`, with `κ = v + 1/v > 6`, `v = s (E(q) E(q⁶) / (E(q²) E(q³)))⁶`, `q = s²`,
`∫_{[0,1]³} log |L(θ) - κ| dθ = -log s - 4 log D(s²) + 8 log D(s⁴) - 12 log D(s⁶)
  + 24 log D(s¹²)`,
where `L = Σ_i 2cos(2πθ_i)` and `D(x) = ∏_{k ≥ 1} (1 - x^k)^{k²}`. -/
theorem combRB_product_form :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      6 < combRB_kappa s ∧
      (∫ θ in Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1),
          Real.log |∑ i, 2 * Real.cos (2 * Real.pi * θ i) - combRB_kappa s|) =
        -Real.log s - 4 * Real.log (combRB_D (s ^ 2)) + 8 * Real.log (combRB_D (s ^ 4)) -
          12 * Real.log (combRB_D (s ^ 6)) + 24 * Real.log (combRB_D (s ^ 12)) := by
  obtain ⟨s₀, hs₀, hs₀1, h⟩ := combRB_core
  refine ⟨s₀, hs₀, fun s hs0 hs ↦ ?_⟩
  have hs1 : s < 1 := hs.trans_le hs₀1
  obtain ⟨-, -, hκ, hid⟩ := h s hs0 hs
  obtain ⟨hint, -⟩ := combR_mahler_normalization (combRB_kappa s) hκ
  refine ⟨hκ, ?_⟩
  have hκ0 : combRB_kappa s ≠ 0 := by linarith
  have hR : 0 < combRB_R s := by
    have h1 : 0 < s⁻¹ * combRB_R s := by
      rw [← hid]
      exact mul_pos (by linarith) (Real.exp_pos _)
    exact (pos_iff_pos_of_mul_pos h1).1 (inv_pos.2 hs0)
  have hlog := congrArg Real.log hid
  rw [Real.log_mul hκ0 (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (inv_ne_zero hs0.ne') hR.ne', Real.log_inv, combRB_log_R hs0 hs1] at hlog
  rw [hint]
  linarith

/-- **Bertin's formula on the level-six family** (Appendix C.1, l.2894-2899: the cited
evaluation of Bertin, reproved for this family): there is `s₀ > 0` such that for every real `s`
with `0 < s < s₀`, with `q = s²`, `v = s (E(q) E(q⁶) / (E(q²) E(q³)))⁶`
(`E(x) = ∏_{k ≥ 1} (1 - x^k)`, `combRB_v`) and `κ = v + 1/v` (`combRB_kappa`):

* the formal series `v = bridgeV` converges at `s` with sum `v`;
* `κ > 6`;
* the series `Σ_{n ≥ 1} (σ₃(n)/n) (4 qⁿ - 8 q^{2n} + 12 q^{3n} - 24 q^{6n})` converges;
* `∫_{[0,1]³} log |Σ_i 2cos(2πθ_i) - κ| dθ
    = -log s + Σ_{n ≥ 1} (σ₃(n)/n) (4 qⁿ - 8 q^{2n} + 12 q^{3n} - 24 q^{6n})`.

The integral is in the form of `combR_mahler_normalization`. -/
theorem combRB_bertin :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      HasSum (fun n : ℕ ↦ ((coeff n bridgeV : ℚ) : ℝ) * s ^ n) (combRB_v s) ∧
      6 < combRB_kappa s ∧
      Summable (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 (n + 1) : ℝ) / ((n : ℝ) + 1) *
        (4 * (s ^ 2) ^ (n + 1) - 8 * (s ^ 2) ^ (2 * (n + 1)) + 12 * (s ^ 2) ^ (3 * (n + 1)) -
          24 * (s ^ 2) ^ (6 * (n + 1)))) ∧
      (∫ θ in Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1),
          Real.log |∑ i, 2 * Real.cos (2 * Real.pi * θ i) - combRB_kappa s|) =
        -Real.log s + ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℝ) / ((n : ℝ) + 1) *
          (4 * (s ^ 2) ^ (n + 1) - 8 * (s ^ 2) ^ (2 * (n + 1)) + 12 * (s ^ 2) ^ (3 * (n + 1)) -
            24 * (s ^ 2) ^ (6 * (n + 1))) := by
  obtain ⟨s₀, hs₀, hs₀1, h⟩ := combRB_core
  obtain ⟨s₁, hs₁, hprod⟩ := combRB_product_form
  refine ⟨min s₀ s₁, lt_min hs₀ hs₁, fun s hs0 hs ↦ ?_⟩
  have hs1 : s < 1 := (hs.trans_le (min_le_left _ _)).trans_le hs₀1
  obtain ⟨hV, -, hκ, -⟩ := h s hs0 (hs.trans_le (min_le_left _ _))
  obtain ⟨-, hint⟩ := hprod s hs0 (hs.trans_le (min_le_right _ _))
  have hD : ∀ d : ℕ, d ≠ 0 → HasSum (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 (n + 1) : ℝ) /
      ((n : ℝ) + 1) * (s ^ d) ^ (n + 1)) (-Real.log (combRB_D (s ^ d))) := fun d hd ↦
    combRB_log_D (by
      rw [abs_pow, abs_of_pos hs0]
      exact pow_lt_one₀ hs0.le hs1 hd)
  have hsum : HasSum (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 (n + 1) : ℝ) / ((n : ℝ) + 1) *
      (4 * (s ^ 2) ^ (n + 1) - 8 * (s ^ 2) ^ (2 * (n + 1)) + 12 * (s ^ 2) ^ (3 * (n + 1)) -
        24 * (s ^ 2) ^ (6 * (n + 1))))
      (4 * -Real.log (combRB_D (s ^ 2)) - 8 * -Real.log (combRB_D (s ^ 4)) +
        12 * -Real.log (combRB_D (s ^ 6)) - 24 * -Real.log (combRB_D (s ^ 12))) := by
    have h1 := ((((hD 2 (by norm_num)).mul_left 4).sub ((hD 4 (by norm_num)).mul_left 8)).add
      ((hD 6 (by norm_num)).mul_left 12)).sub ((hD 12 (by norm_num)).mul_left 24)
    refine h1.congr_fun fun n ↦ ?_
    simp only [← pow_mul]
    ring
  refine ⟨hV.2, hκ, hsum.summable, ?_⟩
  rw [hint, hsum.tsum_eq]
  ring

/-! ### The eta quotient -/

/-- Mathlib's Dedekind eta function on the imaginary axis: for `t > 0`, `d ≥ 1` and
`s = e^{-π t}`, `η(d · i t) = e^{2π i (d · i t)/24} E(s^{2d})`. -/
theorem combRB_eta_eval {t : ℝ} (ht : 0 < t) (d : ℕ) (hd : d ≠ 0) :
    ModularForm.eta ((d : ℂ) * (Complex.I * t)) =
      Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (Complex.I * t)) / 24) *
        ((combRB_E ((Real.exp (-(Real.pi * t)) ^ 2) ^ d) : ℝ) : ℂ) := by
  have hs0 : 0 < Real.exp (-(Real.pi * t)) := Real.exp_pos _
  have hs1 : Real.exp (-(Real.pi * t)) < 1 := by
    have h0 : Real.exp (-(Real.pi * t)) < Real.exp 0 :=
      Real.exp_lt_exp.2 (by linarith [mul_pos Real.pi_pos ht])
    rwa [Real.exp_zero] at h0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Real.exp (-(Real.pi * t)) ^ 2) ^ d := ⟨_, rfl⟩
  have hx1 : |x| < 1 := by
    rw [hx, ← pow_mul, abs_pow, abs_of_pos hs0]
    exact pow_lt_one₀ hs0.le hs1 (Nat.mul_ne_zero two_ne_zero hd)
  have hq : Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (Complex.I * t))) = (x : ℂ) := by
    rw [hx, ← pow_mul, ← Real.exp_natCast_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * d * t : ℂ) * Complex.I_sq
  have hQ : Function.Periodic.qParam 24 ((d : ℂ) * (Complex.I * t)) =
      Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (Complex.I * t)) / 24) := by
    rw [Function.Periodic.qParam, Complex.ofReal_ofNat]
  have hP : ∏' n, (1 - ModularForm.eta_q n ((d : ℂ) * (Complex.I * t))) =
      ((combRB_E x : ℝ) : ℂ) := by
    have hm := (combRB_E_multipliable hx1).map_tprod Complex.ofRealHom
      Complex.continuous_ofReal
    simp only [Complex.ofRealHom_eq_coe] at hm
    rw [combRB_E, hm]
    refine tprod_congr fun n ↦ ?_
    rw [ModularForm.eta_q_eq_pow, hq]
    push_cast
    rfl
  rw [← hx, ModularForm.eta, hQ, hP]

/-- **The eta quotient** (Appendix C.1, l.2882-2887): for `τ = i t`, `t > 0`, and
`s = e^{πiτ} = e^{-π t}`, Mathlib's Dedekind eta function `η` satisfies
`(η(τ) η(6τ) / (η(2τ) η(3τ)))⁶ = v(s)`. -/
theorem combRB_eta_quotient {t : ℝ} (ht : 0 < t) :
    (ModularForm.eta (Complex.I * t) * ModularForm.eta (6 * (Complex.I * t)) /
      (ModularForm.eta (2 * (Complex.I * t)) * ModularForm.eta (3 * (Complex.I * t)))) ^ 6 =
      ((combRB_v (Real.exp (-(Real.pi * t))) : ℝ) : ℂ) := by
  have h1 := combRB_eta_eval ht 1 one_ne_zero
  have h2 := combRB_eta_eval ht 2 two_ne_zero
  have h3 := combRB_eta_eval ht 3 three_ne_zero
  have h6 := combRB_eta_eval ht 6 (by norm_num)
  rw [Nat.cast_one, one_mul, pow_one] at h1
  rw [Nat.cast_ofNat] at h2 h3 h6
  have hexp : (Complex.exp (2 * Real.pi * Complex.I * (Complex.I * t) / 24) *
      Complex.exp (2 * Real.pi * Complex.I * (6 * (Complex.I * t)) / 24) /
      (Complex.exp (2 * Real.pi * Complex.I * (2 * (Complex.I * t)) / 24) *
        Complex.exp (2 * Real.pi * Complex.I * (3 * (Complex.I * t)) / 24))) ^ 6 =
      Complex.exp (-((Real.pi : ℂ) * t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    linear_combination (Real.pi * t : ℂ) * Complex.I_sq
  rw [h1, h2, h3, h6, combRB_v]
  push_cast
  rw [← hexp]
  ring

end

end Ising3D
