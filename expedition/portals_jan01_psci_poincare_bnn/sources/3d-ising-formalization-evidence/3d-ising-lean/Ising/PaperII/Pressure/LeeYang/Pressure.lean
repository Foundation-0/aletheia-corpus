import Ising.PaperII.Pressure.LeeYang.Model

/-!
# Stage P2E: the finite-volume pressure through the folded zeros, for every `L` and every `h`

Paper II: (eq:zero-log) (`07-yang-lee.tex`, lines 122-130), (eq:pressure-correction) and the
paragraph after (eq:physical-bound) (`04-coefficient-reconstruction.tex`, lines 583-608),
(eq:moment-order), (eq:finite-pressure), (eq:finite-zero-pressure) (`05-zero-field.tex`).

Every statement holds for every periodic cube (odd side included), for `K ≥ 0` (`0 < y ≤ 1`)
and every real `h`, zero field included: at finite volume all folded zeros satisfy `λ_j < 1`,
so that `1 - w λ_j > 0` also at `w = sech² 0 = 1`.

* `p2E_moment_order`, `p2E_mom_zero`, `p2E_mom_nonneg`, `p2E_mom_le_one`, `p2E_mom_antitone`:
  (eq:moment-order);
* `p2E_three_K`: `-(3/4) log y = 3K`;
* `p2E_zero_log`: the first equality of (eq:zero-log);
* `p2E_log_series`, `p2E_zero_log_series`: the second equality of (eq:zero-log);
* `p2E_finite_pressure`, `p2E_finite_pressure_tsum`: (eq:finite-pressure) at every real `h`;
* `p2E_pressure_correction`, `p2E_physical_bound`, `p2E_correction_majorant`,
  `p2E_correction_summable`: (eq:pressure-correction), (eq:physical-bound) and the majorant
  `w^n/(2n)`;
* `p2E_finite_zero_pressure`, `p2E_finite_zero_pressure_tsum`, `p2E_pressure_series_uniform`:
  (eq:finite-zero-pressure) and the uniform convergence of the series of (eq:finite-pressure)
  up to `w = 1`.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The moments -/

/-- `m_{V,0}(y) = 1`, for every real `K`. -/
theorem p2E_mom_zero (L : ℕ) [NeZero L] (K : ℝ) : p2E_mom L K 0 = 1 := by
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [p2E_mom]
  simp only [pow_zero]
  rw [Multiset.map_const', Multiset.sum_replicate, exAH_zeros_card, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self hL0

/-- `m_{V,n}(y) ≥ 0` for `K ≥ 0`. -/
theorem p2E_mom_nonneg (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ p2E_mom L K n := by
  refine div_nonneg (Multiset.sum_nonneg fun x hx ↦ ?_) (by positivity)
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hx
  exact pow_nonneg (p2E_fold_mem_Ico L K hK ζ hζ).1 _

/-- The moments `m_{V,n}(y)` are nonincreasing in `n`, for `K ≥ 0`. -/
theorem p2E_mom_antitone (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    Antitone (p2E_mom L K) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  refine div_le_div_of_nonneg_right (Multiset.sum_map_le_sum_map _ _ fun ζ hζ ↦ ?_)
    (by positivity)
  obtain ⟨h0, h1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h0 _) h1.le

/-- `m_{V,n}(y) ≤ 1` for `K ≥ 0`. -/
theorem p2E_mom_le_one (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    p2E_mom L K n ≤ 1 := by
  exact (p2E_mom_antitone L K hK (Nat.zero_le n)).trans_eq (p2E_mom_zero L K)

/-- **(eq:moment-order).** For `K ≥ 0` (`0 < y ≤ 1`) and every `L`:
`1 = m_{V,0}(y) ≥ m_{V,1}(y) ≥ m_{V,2}(y) ≥ ⋯ ≥ 0`. -/
theorem p2E_moment_order (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    p2E_mom L K 0 = 1 ∧ (∀ n : ℕ, p2E_mom L K (n + 1) ≤ p2E_mom L K n) ∧
      ∀ n : ℕ, 0 ≤ p2E_mom L K n := by
  exact ⟨p2E_mom_zero L K, fun n ↦ p2E_mom_antitone L K hK (Nat.le_succ n),
    fun n ↦ p2E_mom_nonneg L K hK n⟩

/-! ### The logarithm of the norm product -/

/-- `-(3/4) log y = 3K` for `y = e^{-4K}`. -/
theorem p2E_three_K (K : ℝ) : -(3 / 4) * Real.log (exAE_y K) = 3 * K := by
  rw [exAE_y, Real.log_exp]
  ring

/-- `0 < sech² h ≤ 1`. -/
theorem p2E_sech_sq_mem (h : ℝ) : 0 < 1 / Real.cosh h ^ 2 ∧ 1 / Real.cosh h ^ 2 ≤ 1 := by
  have hc : 1 ≤ Real.cosh h ^ 2 := by nlinarith [Real.one_le_cosh h]
  have hpos : 0 < Real.cosh h ^ 2 := by positivity
  exact ⟨by positivity, (div_le_one hpos).2 hc⟩

/-- The logarithm of the norm product: for `K ≥ 0` and every real `h`,
`Σ_j log(1 - w λ_j) = 2 log Q_V(t, y) - 2V log(1 + t)`. -/
theorem p2E_sum_log (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum =
      2 * Real.log ((exAH_QR L K).eval (Real.exp (-2 * h))) -
        2 * (L : ℝ) ^ 3 * Real.log (1 + Real.exp (-2 * h)) := by
  have hQ := p2E_QR_eval_pos L K (Real.exp (-2 * h)) (Real.exp_pos _)
  have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
  have hlogP := (exAH_log_multiset_prod
    ((exAH_zeros L K).map fun ζ ↦ 1 - exAH_fold ζ / Real.cosh h ^ 2) (fun x hx ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hx
      exact p2E_factor_pos L K hK h ζ hζ)).2
  have h5 : ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)) =
      ((exAH_zeros L K).map fun ζ ↦ 1 - exAH_fold ζ / Real.cosh h ^ 2).map Real.log := by
    rw [Multiset.map_map]
    rfl
  rw [h5, ← hlogP, ← p2E_norm_product L K hK h,
    Real.log_div (pow_pos hQ 2).ne' (pow_pos ht1 _).ne', Real.log_pow, Real.log_pow]
  norm_num

/-- **(eq:zero-log), first equality.** For `K ≥ 0`, every `L` and every real `h` (zero field
included), `ψ_V(y, h) - log(2 cosh h) + (3/4) log y = (2V)⁻¹ Σ_{j=1}^V log(1 - w λ_j)`,
`w = sech² h`. -/
theorem p2E_zero_log (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    p2E_psi L K h - Real.log (2 * Real.cosh h) + 3 / 4 * Real.log (exAE_y K) =
      ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (2 * (L : ℝ) ^ 3) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h3 : 3 / 4 * Real.log (exAE_y K) = -(3 * K) := by
    rw [exAE_y, Real.log_exp]
    ring
  rw [p2E_sum_log L K hK h, p2E_psi_eq_log_Q, h3, ← exAH_log_two_cosh]
  field_simp
  ring

/-- The logarithmic series of the folded zeros: for `K ≥ 0` and `|w| ≤ 1`,
`Σ_{n ≥ 1} m_{V,n}(y) w^n/n = -V⁻¹ Σ_j log(1 - w λ_j)` (the index `n ≥ 1` is written
`n + 1`). The endpoint `w = 1` is included because `λ_j < 1`. -/
theorem p2E_log_series (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw : |w| ≤ 1) :
    HasSum (fun n : ℕ ↦ p2E_mom L K (n + 1) / (n + 1) * w ^ (n + 1))
      (-(((exAH_zeros L K).map fun ζ ↦ Real.log (1 - w * exAH_fold ζ)).sum / (L : ℝ) ^ 3)) := by
  have h1 : ∀ ζ ∈ exAH_zeros L K,
      HasSum (fun n : ℕ ↦ (w * exAH_fold ζ) ^ (n + 1) / ((n : ℝ) + 1))
        (-Real.log (1 - w * exAH_fold ζ)) := by
    intro ζ hζ
    obtain ⟨h0, hlt⟩ := p2E_fold_mem_Ico L K hK ζ hζ
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_mul, abs_of_nonneg h0]
    calc |w| * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw h0
      _ < 1 := by linarith
  have h2 := (p2E_ms_hasSum (exAH_zeros L K)
    (fun ζ n ↦ (w * exAH_fold ζ) ^ (n + 1) / ((n : ℝ) + 1))
    (fun ζ ↦ -Real.log (1 - w * exAH_fold ζ)) h1).div_const ((L : ℝ) ^ 3)
  have hterm : ∀ n : ℕ,
      ((exAH_zeros L K).map fun ζ ↦ (w * exAH_fold ζ) ^ (n + 1) / ((n : ℝ) + 1)).sum /
        (L : ℝ) ^ 3 = p2E_mom L K (n + 1) / (n + 1) * w ^ (n + 1) := by
    intro n
    have h3 : ((exAH_zeros L K).map fun ζ ↦ (w * exAH_fold ζ) ^ (n + 1) / ((n : ℝ) + 1)) =
        (exAH_zeros L K).map fun ζ ↦ (w ^ (n + 1) / ((n : ℝ) + 1)) * exAH_fold ζ ^ (n + 1) :=
      Multiset.map_congr rfl fun ζ _ ↦ by
        rw [mul_pow]
        ring
    rw [h3, Multiset.sum_map_mul_left, p2E_mom]
    ring
  have hval : ((exAH_zeros L K).map fun ζ ↦ -Real.log (1 - w * exAH_fold ζ)).sum /
      (L : ℝ) ^ 3 =
      -(((exAH_zeros L K).map fun ζ ↦ Real.log (1 - w * exAH_fold ζ)).sum / (L : ℝ) ^ 3) := by
    have h4 : ((exAH_zeros L K).map fun ζ ↦ -Real.log (1 - w * exAH_fold ζ)) =
        (exAH_zeros L K).map fun ζ ↦ (-1 : ℝ) * Real.log (1 - w * exAH_fold ζ) :=
      Multiset.map_congr rfl fun ζ _ ↦ by ring
    rw [h4, Multiset.sum_map_mul_left]
    ring
  simp only [hterm] at h2
  rw [hval] at h2
  exact h2

/-- `log(1 - w λ) = log(1 - λ/cosh² h)` for `w = 1/cosh² h`, summed over the zeros. -/
theorem p2E_sum_log_sech (L : ℕ) [NeZero L] (K h : ℝ) :
    ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - 1 / Real.cosh h ^ 2 * exAH_fold ζ)) =
      (exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2) :=
  Multiset.map_congr rfl fun ζ _ ↦ by rw [one_div, inv_mul_eq_div]

/-- **(eq:zero-log), second equality.** For `K ≥ 0`, every `L` and every real `h`,
`(2V)⁻¹ Σ_j log(1 - w λ_j) = -½ Σ_{n ≥ 1} m_{V,n}(y) w^n/n`, `w = sech² h`. -/
theorem p2E_zero_log_series (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    HasSum (fun n : ℕ ↦ -(1 / 2) * (p2E_mom L K (n + 1) / (n + 1) *
        (1 / Real.cosh h ^ 2) ^ (n + 1)))
      (((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (2 * (L : ℝ) ^ 3)) := by
  have h1 := (p2E_log_series L K hK (1 / Real.cosh h ^ 2) (by
    rw [abs_of_pos (p2E_sech_sq_mem h).1]
    exact (p2E_sech_sq_mem h).2)).mul_left (-(1 / 2))
  rw [p2E_sum_log_sech] at h1
  have h2 : -(1 / 2) *
      -(((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (L : ℝ) ^ 3) =
      ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (2 * (L : ℝ) ^ 3) := by
    rw [mul_comm (2 : ℝ), ← div_div]
    ring
  rw [h2] at h1
  exact h1

/-! ### The pressure -/

/-- **(eq:finite-pressure), every real field.** For `K ≥ 0` (`0 < y ≤ 1`), every `L` and every
real `h` (either sign, and `h = 0`), the series `Σ_{n ≥ 1} m_{V,n}(y) w^n/n`, `w = sech² h`,
converges and `ψ_V(y, h) = log(2 cosh h) - (3/4) log y - ½ Σ_{n ≥ 1} m_{V,n}(y) w^n/n`. -/
theorem p2E_finite_pressure (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    HasSum (fun n : ℕ ↦ p2E_mom L K (n + 1) / (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1))
      (2 * (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) - p2E_psi L K h)) := by
  have h1 := p2E_log_series L K hK (1 / Real.cosh h ^ 2) (by
    rw [abs_of_pos (p2E_sech_sq_mem h).1]
    exact (p2E_sech_sq_mem h).2)
  rw [p2E_sum_log_sech] at h1
  have h2 := p2E_zero_log L K hK h
  have h5 : ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
      (2 * (L : ℝ) ^ 3) =
      ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (L : ℝ) ^ 3 / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div]
  have h4 : 2 * (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) - p2E_psi L K h) =
      -(((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (L : ℝ) ^ 3) := by
    linarith
  rw [h4]
  exact h1

/-- **(eq:finite-pressure)** with the sum written as a `tsum` (the series converges by
`p2E_finite_pressure`). -/
theorem p2E_finite_pressure_tsum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    p2E_psi L K h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) -
      1 / 2 * ∑' n : ℕ, p2E_mom L K (n + 1) / (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) := by
  rw [(p2E_finite_pressure L K hK h).tsum_eq]
  ring

/-- **(eq:pressure-correction).** For `K > 0` (`0 < y < 1`), every `L` and every real `h`
(`t = e^{-2h}`, `w = sech² h`; the paper states it for small `w > 0` and extends it to
`0 < w < 1`): `log(2 cosh h) + 3K - ψ_V(y, h) = -V⁻¹ log(Q_V(t, y)/(1 + t)^V) =
Σ_{n ≥ 1} ξ₀^n B_{V,n}(y) w^n/n`. -/
theorem p2E_pressure_correction (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (h : ℝ) :
    Real.log (2 * Real.cosh h) + 3 * K - p2E_psi L K h =
        -(Real.log ((exAH_QR L K).eval (Real.exp (-2 * h)) /
          (1 + Real.exp (-2 * h)) ^ (L ^ 3)) / (L : ℝ) ^ 3) ∧
      HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) * p2E_BV L K (n + 1) / (n + 1) *
          (1 / Real.cosh h ^ 2) ^ (n + 1))
        (Real.log (2 * Real.cosh h) + 3 * K - p2E_psi L K h) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hQ := p2E_QR_eval_pos L K (Real.exp (-2 * h)) (Real.exp_pos _)
  have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
  constructor
  · rw [Real.log_div hQ.ne' (pow_pos ht1 _).ne', Real.log_pow, p2E_psi_eq_log_Q,
      ← exAH_log_two_cosh]
    push_cast
    field_simp
    ring
  · have h1 := (p2E_finite_pressure L K hK.le h).mul_left (1 / 2)
    have h2 : 1 / 2 * (2 * (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log (exAE_y K) -
        p2E_psi L K h)) = Real.log (2 * Real.cosh h) + 3 * K - p2E_psi L K h := by
      have := p2E_three_K K
      linarith
    rw [h2] at h1
    have hf : (fun n : ℕ ↦ exAE_d K ^ (n + 1) * p2E_BV L K (n + 1) / (n + 1) *
        (1 / Real.cosh h ^ 2) ^ (n + 1)) =
        fun n : ℕ ↦ 1 / 2 * (p2E_mom L K (n + 1) / (n + 1) *
          (1 / Real.cosh h ^ 2) ^ (n + 1)) := by
      funext n
      rw [p2E_mom_eq_BV L K hK.ne' (n + 1)]
      ring
    rw [hf]
    exact h1

/-- **(eq:physical-bound).** `0 ≤ ξ₀^n B_{V,n}(y) ≤ ½` for every `n`, every `L` and `K > 0`
(`0 < y < 1`). -/
theorem p2E_physical_bound (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) :
    0 ≤ exAE_d K ^ n * p2E_BV L K n ∧ exAE_d K ^ n * p2E_BV L K n ≤ 1 / 2 := by
  have h := p2E_mom_eq_BV L K hK.ne' n
  have h0 := p2E_mom_nonneg L K hK.le n
  have h1 := p2E_mom_le_one L K hK.le n
  constructor <;> linarith

/-- **The majorant `w^n/(2n)`, independent of the volume** (`04`, line 608): for `K > 0`,
`n ≥ 1` and `w ≥ 0`, `0 ≤ ξ₀^n B_{V,n}(y) w^n/n ≤ w^n/(2n)`. -/
theorem p2E_correction_majorant (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ exAE_d K ^ n * p2E_BV L K n / n * w ^ n ∧
      exAE_d K ^ n * p2E_BV L K n / n * w ^ n ≤ w ^ n / (2 * n) := by
  obtain ⟨h0, h1⟩ := p2E_physical_bound L K hK n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw2 := pow_nonneg hw n
  constructor
  · exact mul_nonneg (div_nonneg h0 hn0.le) hw2
  · have h2 : exAE_d K ^ n * p2E_BV L K n / n ≤ 1 / 2 / n :=
      div_le_div_of_nonneg_right h1 hn0.le
    calc exAE_d K ^ n * p2E_BV L K n / n * w ^ n ≤ 1 / 2 / n * w ^ n :=
        mul_le_mul_of_nonneg_right h2 hw2
      _ = w ^ n / (2 * n) := by
        field_simp

/-- **The series of (eq:pressure-correction) converges for `|w| < 1`** (`04`, lines 603-604),
absolutely, for `K > 0` and every `L`. -/
theorem p2E_correction_summable (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (w : ℝ)
    (hw : |w| < 1) :
    Summable fun n : ℕ ↦ |exAE_d K ^ (n + 1) * p2E_BV L K (n + 1) / (n + 1) * w ^ (n + 1)| := by
  have hgeo : Summable fun n : ℕ ↦ |w| ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (abs_nonneg w) hw)
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) hgeo
  obtain ⟨-, h1⟩ := p2E_correction_majorant L K hK (n + 1) (by omega) |w| (abs_nonneg w)
  have hc : 0 ≤ exAE_d K ^ (n + 1) * p2E_BV L K (n + 1) / ((n : ℝ) + 1) :=
    div_nonneg (p2E_physical_bound L K hK (n + 1)).1 (by positivity)
  rw [abs_mul, abs_of_nonneg hc, abs_pow]
  push_cast at h1
  refine h1.trans (div_le_self (pow_nonneg (abs_nonneg w) _) ?_)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-! ### Zero field -/

/-- **(eq:finite-zero-pressure).** For `K ≥ 0` and every `L` the series `Σ_{n ≥ 1} m_{V,n}/n`
converges and `ψ_V(y, 0) = log 2 - (3/4) log y - ½ Σ_{n ≥ 1} m_{V,n}(y)/n`. -/
theorem p2E_finite_zero_pressure (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    HasSum (fun n : ℕ ↦ p2E_mom L K (n + 1) / (n + 1))
      (2 * (Real.log 2 - 3 / 4 * Real.log (exAE_y K) - p2E_psi L K 0)) := by
  have h := p2E_finite_pressure L K hK 0
  simpa using h

/-- **(eq:finite-zero-pressure)** with the sum written as a `tsum`. -/
theorem p2E_finite_zero_pressure_tsum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    p2E_psi L K 0 = Real.log 2 - 3 / 4 * Real.log (exAE_y K) -
      1 / 2 * ∑' n : ℕ, p2E_mom L K (n + 1) / (n + 1) := by
  rw [(p2E_finite_zero_pressure L K hK).tsum_eq]
  ring

/-- **The series of (eq:finite-pressure) converges uniformly up to `w = 1`** (`05`, lines
339-340), at fixed volume and temperature: the partial sums of `Σ_{n ≥ 1} m_{V,n}(y) w^n/n`
converge uniformly on `0 ≤ w ≤ 1` (Weierstrass test with the convergent majorant
`m_{V,n}(y)/n`). The majorant independent of the volume and of the temperature,
`1/(2 n^{3/2})` of (eq:pressure-majorant), needs lem:uniform and belongs to the next stage. -/
theorem p2E_pressure_series_uniform (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (w : ℝ) ↦ ∑ n ∈ Finset.range N, p2E_mom L K (n + 1) / (n + 1) * w ^ (n + 1))
      (fun w : ℝ ↦ ∑' n : ℕ, p2E_mom L K (n + 1) / (n + 1) * w ^ (n + 1)) atTop
      (Set.Icc 0 1) := by
  refine tendstoUniformlyOn_tsum_nat (p2E_finite_zero_pressure L K hK).summable
    fun n w hw ↦ ?_
  have hc : 0 ≤ p2E_mom L K (n + 1) / ((n : ℝ) + 1) :=
    div_nonneg (p2E_mom_nonneg L K hK _) (by positivity)
  have hw2 : 0 ≤ w ^ (n + 1) := pow_nonneg hw.1 _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hw2)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ hw.1 hw.2)

end

end Ising3D
