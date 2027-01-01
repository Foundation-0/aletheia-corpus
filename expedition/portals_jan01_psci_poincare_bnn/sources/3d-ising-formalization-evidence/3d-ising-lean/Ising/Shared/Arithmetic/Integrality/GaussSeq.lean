import Ising.Shared.Isotropic.Coupling.KFormalDefs
import Ising.Shared.Arithmetic.Integrality.GaussCongruence
import Ising.Shared.Analysis.PowerSeries.LogDerivative
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Lattice.Series.LowOrder
import Ising.Shared.Analysis.Convergence.RadiusLeOne

/-!
# The integer sequence `cₙ = n aₙ` and the coefficients of the energy series
-/

namespace Ising3D

/-- The integers `cₙ = n aₙ`: they vanish at `n = 0, 1`, satisfy the Gauss congruences
`p ∣ c_{np} - c_n`, and are not eventually zero. -/
theorem exists_gauss_seq :
    ∃ c : ℕ → ℤ, (∀ n : ℕ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = c n) ∧
      c 0 = 0 ∧ c 1 = 0 ∧ (∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ c (n * p) - c n) ∧
      ∀ N : ℕ, ∃ n, N ≤ n ∧ c n ≠ 0 := by
  obtain ⟨E, hE, h⟩ := exp_isotropicSeries_integral
  obtain ⟨a, ha, hXa⟩ :=
    exists_logDerivative isotropicSeries constantCoeff_isotropicSeries E hE h
  have hc : ∀ n : ℕ,
      (n : ℚ) * PowerSeries.coeff n isotropicSeries = PowerSeries.coeff n a := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hXa
    rcases n with _ | n
    · simp at hn
      simp [← hn]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hn
      simpa [mul_comm] using hn
  refine ⟨fun n ↦ PowerSeries.coeff n a, hc, ?_, ?_, gauss_congruence E a hE ha, ?_⟩
  · have h0 := hc 0
    rw [Nat.cast_zero, zero_mul] at h0
    exact_mod_cast h0.symm
  · have h1 := hc 1
    rw [coeff_one_isotropicSeries] at h1
    simp at h1
    exact_mod_cast h1.symm
  · intro N
    by_contra hcon
    push Not at hcon
    have hzero : ∀ n ≥ max N 1, PowerSeries.coeff n isotropicSeries = 0 := by
      intro n hn
      have h1 := hc n
      rw [hcon n (le_of_max_le_left hn), Int.cast_zero, mul_eq_zero] at h1
      rcases h1 with h0 | h0
      · have : n = 0 := by exact_mod_cast h0
        omega
      · exact h0
    have htop : (cSeries isotropicSeries).radius = ⊤ := by
      apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
      exact FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℂ (by simp [hzero n hn])
    have hle := radius_isotropicSeries_le_one
    rw [htop] at hle
    exact absurd hle (by simp)

/-- The coefficients of the derivative of the pressure series: `3 + 2 c_{n+1}` in odd degree
`2n + 1` and `0` in even degree. -/
theorem coeff_derivative_pressureSeriesX (c : ℕ → ℤ)
    (hc : ∀ n : ℕ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = c n) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (PowerSeries.derivative pressureSeriesX) =
        3 + 2 * (c (n + 1) : ℚ) ∧
      PowerSeries.coeff (2 * n) (PowerSeries.derivative pressureSeriesX) = 0 := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, pressureSeriesX,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  constructor
  · have he : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
    have hd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [ite_eq_left he, hd, ← hc (n + 1)]
    push_cast
    field_simp
    ring
  · have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.2 ⟨n, rfl⟩
    rw [ite_eq_right ho, zero_mul]

/-- The coefficients of the energy series `E₀ = 3x + 2 Σ (c_{k+1} - c_k) x^{2k+1}`. -/
theorem coeff_energySeriesX (c : ℕ → ℤ)
    (hc : ∀ n : ℕ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = c n) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) energySeriesX =
        (if k = 0 then 3 else 0) + 2 * ((c (k + 1) : ℚ) - c k) ∧
      PowerSeries.coeff (2 * k) energySeriesX = 0 := by
  have hc0 : (c 0 : ℚ) = 0 := by simpa using (hc 0).symm
  rw [energySeriesX, thetaOp, sub_mul, one_mul, map_sub, map_sub]
  rcases k with _ | k
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      ite_eq_right (show ¬ 2 ≤ 2 * 0 + 1 by omega), ite_eq_right (show ¬ 2 ≤ 2 * 0 by omega),
      sub_zero, sub_zero, ite_eq_left rfl]
    refine ⟨?_, (coeff_derivative_pressureSeriesX c hc 0).2⟩
    rw [(coeff_derivative_pressureSeriesX c hc 0).1, hc0]
    ring
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      ite_eq_left (show 2 ≤ 2 * (k + 1) + 1 by omega),
      ite_eq_left (show 2 ≤ 2 * (k + 1) by omega),
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
      (coeff_derivative_pressureSeriesX c hc (k + 1)).1,
      (coeff_derivative_pressureSeriesX c hc k).1,
      (coeff_derivative_pressureSeriesX c hc (k + 1)).2,
      (coeff_derivative_pressureSeriesX c hc k).2, ite_eq_right (Nat.add_one_ne_zero k)]
    constructor <;> ring

/-- The energy series has integer coefficients. -/
theorem exists_int_energySeriesX :
    ∃ F : PowerSeries ℤ, energySeriesX = PowerSeries.map (Int.castRingHom ℚ) F := by
  obtain ⟨c, hc, -⟩ := exists_gauss_seq
  refine ⟨PowerSeries.mk fun N ↦
    if Odd N then (if N / 2 = 0 then 3 else 0) + 2 * (c (N / 2 + 1) - c (N / 2)) else 0, ?_⟩
  ext N
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have ho : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 ⟨k, by ring⟩
    rw [ite_eq_right ho, (coeff_energySeriesX c hc k).2, map_zero]
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hd : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_left ho, hd, (coeff_energySeriesX c hc k).1, eq_intCast]
    split_ifs <;> push_cast <;> ring

end Ising3D
