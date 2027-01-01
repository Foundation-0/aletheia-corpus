import Ising.PaperII.Arithmetic.LowOrders.HighTemperature
import Ising.PaperII.Pressure.Analyticity.LowTemperature

set_option autoImplicit false

/-!
# Paper II, stage P2V: the first terms of the low-temperature expansion

Source: `appendices/C-series-expansions.tex`, l.103-106 (C.24) of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2V_lt_cut`: through the order `s = 6` the sum in (eq:lt-pressure) has at most two terms,
  `⌊(s/3)^{3/2}⌋ ≤ 2`, so only `G_1` and `G_2` enter;
* `p2V_lt_layers`: `C_s^*(1) = 0, 0, 0, 1, 0, 3, -7/2` for `s = 0, …, 6`;
* `p2V_lt_taylor`: these are the Taylor coefficients at `y = 0` of the analytic continuation of
  `ψ_{3D}(y, 0) + (3/4) log y`;
* `p2V_lt_pressure`, `p2V_lt_pressure_K`:
  `ψ_{3D}(y, 0) = 3K + y³ + 3y⁵ - (7/2) y⁶ + O(y⁷)`, as `y ↓ 0` and as `K → ∞` with `y = e^{-4K}`.
-/

open Filter Topology Asymptotics

namespace Ising3D

/-- **C.24** (l.103): "Through `s = 6` only `G_1 = -y³` and `G_2 = 7y⁶ - 6y⁵` enter": the upper
limit `⌊(s/3)^{3/2}⌋` of the sum in (eq:lt-pressure) is at most `2` for `s ≤ 6` (and equal to `2`
for `s = 6`). -/
theorem p2V_lt_cut :
    (∀ s : ℕ, s ≤ 6 → ⌊((s : ℝ) / 3) ^ (3 / 2 : ℝ)⌋₊ ≤ 2) ∧
      ⌊(((6 : ℕ) : ℝ) / 3) ^ (3 / 2 : ℝ)⌋₊ = 2 ∧
      exAE_q 1 = -Polynomial.X ^ 3 ∧ exAE_q 2 = 7 * Polynomial.X ^ 6 - 6 * Polynomial.X ^ 5 := by
  refine ⟨fun s hs ↦ ?_, ?_, p2V_G_mayer.1, p2V_G_mayer.2.1⟩
  · rw [p2M_floor_cut]
    interval_cases s <;> decide +kernel
  · rw [p2M_floor_cut]
    decide +kernel

/-- `C_s^*(1) = -Σ_m [y^s] G_m/m` for `s ≤ 6`, with the cut replaced by `m ≤ 2`: the additional
terms vanish. -/
theorem p2V_lt_layer_two (s : ℕ) (hs : s ≤ 6) : (p2Q_magLayer s).eval 1 =
    -(((exAE_q 1).coeff s : ℚ) + ((exAE_q 2).coeff s : ℚ) / 2) := by
  obtain ⟨-, -, g1, g2⟩ := p2V_lt_cut
  rw [p2M_Cstar_eq, p2M_floor_cut]
  interval_cases s
  all_goals
    first
      | rw [show Nat.sqrt (0 ^ 3 / 27) = 0 by decide +kernel]
      | rw [show Nat.sqrt (1 ^ 3 / 27) = 0 by decide +kernel]
      | rw [show Nat.sqrt (2 ^ 3 / 27) = 0 by decide +kernel]
      | rw [show Nat.sqrt (3 ^ 3 / 27) = 1 by decide +kernel]
      | rw [show Nat.sqrt (4 ^ 3 / 27) = 1 by decide +kernel]
      | rw [show Nat.sqrt (5 ^ 3 / 27) = 2 by decide +kernel]
      | rw [show Nat.sqrt (6 ^ 3 / 27) = 2 by decide +kernel]
    simp [g1, g2, Finset.sum_Icc_succ_top, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]

/-- **C.24**, the coefficients `C_s^*(1) = [y^s](ψ_{3D}(y, 0) + (3/4) log y)` for `s ≤ 6`:
`0, 0, 0, 1, 0, 3, -7/2`. -/
theorem p2V_lt_layers :
    (p2Q_magLayer 0).eval 1 = 0 ∧ (p2Q_magLayer 1).eval 1 = 0 ∧ (p2Q_magLayer 2).eval 1 = 0 ∧
      (p2Q_magLayer 3).eval 1 = 1 ∧ (p2Q_magLayer 4).eval 1 = 0 ∧ (p2Q_magLayer 5).eval 1 = 3 ∧
      (p2Q_magLayer 6).eval 1 = -7 / 2 := by
  obtain ⟨-, -, g1, g2⟩ := p2V_lt_cut
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [p2V_lt_layer_two _ (by norm_num), g1, g2] <;>
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] <;> norm_num

/-- **C.24**, Taylor coefficients: the function `ψ_{3D}(y, 0) + (3/4) log y` of real `y > 0` has an
analytic continuation to a complex neighbourhood of `y = 0`, and for every such continuation `g` the
Taylor coefficients at `0` through the order six are those of `y³ + 3y⁵ - (7/2)y⁶`. -/
theorem p2V_lt_taylor :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), g (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ)) ∧
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 →
      (∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), g (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ)) →
      g 0 = 0 ∧ iteratedDeriv 1 g 0 / (Nat.factorial 1 : ℕ) = 0 ∧
        iteratedDeriv 2 g 0 / (Nat.factorial 2 : ℕ) = 0 ∧
        iteratedDeriv 3 g 0 / (Nat.factorial 3 : ℕ) = 1 ∧
        iteratedDeriv 4 g 0 / (Nat.factorial 4 : ℕ) = 0 ∧
        iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℕ) = 3 ∧
        iteratedDeriv 6 g 0 / (Nat.factorial 6 : ℕ) = -7 / 2 := by
  refine ⟨p2M_lt_pressure.1.1, fun g hg hev ↦ ?_⟩
  obtain ⟨h0, h⟩ := p2M_lt_pressure.1.2 g hg hev
  obtain ⟨-, l1, l2, l3, l4, l5, l6⟩ := p2V_lt_layers
  have h1 : ∀ s : ℕ, 1 ≤ s →
      iteratedDeriv s g 0 / (Nat.factorial s : ℕ) = (((p2Q_magLayer s).eval 1 : ℚ) : ℂ) :=
    fun s hs ↦ (h s hs).1
  rw [h1 1 le_rfl, h1 2 (by norm_num), h1 3 (by norm_num), h1 4 (by norm_num), h1 5 (by norm_num),
    h1 6 (by norm_num), l1, l2, l3, l4, l5, l6]
  push_cast
  exact ⟨h0, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **C.24** (l.104-105), the displayed low-temperature series:
`ψ_{3D}(y, 0) = 3K + y³ + 3y⁵ - (7/2) y⁶ + O(y⁷)` as `y ↓ 0`, with `K = p2F_K y = -(1/4) log y`. -/
theorem p2V_lt_pressure :
    (fun y : ℝ ↦ p2F_psi3D y 0 - (3 * p2F_K y + y ^ 3 + 3 * y ^ 5 - 7 / 2 * y ^ 6))
      =O[𝓝[>] 0] fun y : ℝ ↦ y ^ 7 := by
  set c : ℕ → ℝ := fun s ↦ (((p2Q_magLayer s).eval 1 : ℚ) : ℝ) with hc
  have hr : Real.exp (-25) < Real.exp (-24) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨hs, -⟩ := p2M_lt_pressure.2 (Real.exp (-25)) (Real.exp_pos _) hr
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := p2V_lt_layers
  have hb : ∀ n, ‖c n‖ * Real.exp (-25) ^ n ≤
      ∑' s : ℕ, |(((p2Q_magLayer (s + 1)).eval 1 : ℚ) : ℝ) * Real.exp (-25) ^ (s + 1)| := by
    intro n
    rcases n with _ | n
    · simp only [hc, l0, Rat.cast_zero, norm_zero, zero_mul]
      exact tsum_nonneg fun s ↦ abs_nonneg _
    · have h := hs.le_tsum n fun s _ ↦ abs_nonneg _
      rwa [abs_mul, abs_of_pos (pow_pos (Real.exp_pos (-25)) _), ← Real.norm_eq_abs] at h
  have h := (p2V_power_tail c (Real.exp (-25)) _ (Real.exp_pos _) hb 7).mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-24))] with y hy
  obtain ⟨hsum, hhas⟩ := p2M_lt_pressure.2 y hy.1 hy.2
  have h1 : HasSum (fun s ↦ c s * y ^ s) (p2F_psi3D y 0 + 3 / 4 * Real.log y) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hc, l0] using hhas
  rw [h1.tsum_eq]
  simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2, l3, l4, l5, l6, p2F_K]
  push_cast
  ring

/-- **C.24** in the coupling: with `y = e^{-4K}`, as `K → ∞`,
`ψ_{3D}(y, 0) = 3K + e^{-12K} + 3 e^{-20K} - (7/2) e^{-24K} + O(e^{-28K})`; in particular
`3K + e^{-12K} + 3 e^{-20K} + O(e^{-24K})`, "the terms through `y⁵`". -/
theorem p2V_lt_pressure_K :
    ((fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 -
        (3 * K + Real.exp (-12 * K) + 3 * Real.exp (-20 * K) - 7 / 2 * Real.exp (-24 * K)))
      =O[atTop] fun K : ℝ ↦ Real.exp (-28 * K)) ∧
    (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 -
        (3 * K + Real.exp (-12 * K) + 3 * Real.exp (-20 * K)))
      =O[atTop] fun K : ℝ ↦ Real.exp (-24 * K) := by
  have hy : Tendsto exAE_y atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun K ↦ Real.exp_pos _⟩
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hpow : ∀ (K : ℝ) (j : ℕ), exAE_y K ^ j = Real.exp (-(4 * j) * K) := fun K j ↦ by
    rw [exAE_y, ← Real.exp_natCast_mul]
    congr 1
    ring
  have h1 : (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 -
      (3 * K + Real.exp (-12 * K) + 3 * Real.exp (-20 * K) - 7 / 2 * Real.exp (-24 * K)))
      =O[atTop] fun K : ℝ ↦ Real.exp (-28 * K) := by
    refine (p2V_lt_pressure.comp_tendsto hy).congr' ?_ ?_
    · filter_upwards with K
      have hK : p2F_K (exAE_y K) = K := by
        rw [p2F_K, exAE_y, Real.log_exp]
        ring
      simp only [Function.comp_apply, hK, hpow]
      norm_num
    · filter_upwards with K
      simp only [Function.comp_apply, hpow]
      norm_num
  refine ⟨h1, ?_⟩
  have h2 : (fun K : ℝ ↦ Real.exp (-28 * K)) =O[atTop] fun K : ℝ ↦ Real.exp (-24 * K) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  refine ((h1.trans h2).sub ((isBigO_refl (fun K : ℝ ↦ Real.exp (-24 * K)) atTop).const_mul_left
    (7 / 2))).congr' ?_ EventuallyEq.rfl
  filter_upwards with K
  ring

end Ising3D
