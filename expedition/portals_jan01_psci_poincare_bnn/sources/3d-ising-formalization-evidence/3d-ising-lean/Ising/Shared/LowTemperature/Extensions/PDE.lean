import Ising.Shared.LowTemperature.Extensions.Definitions

/-!
# The low-temperature obstruction, supplements: the mixed-PDE example

`Θ = Σ_{m ≥ 2} c_m q^{d(m)} u^m` (`c_m = 1` for even, `2` for odd `m`) has the degree and
leading-coefficient data of the reduced pressure `f` (`lowT_coeff_law`), so it satisfies no
algebraic differential equation in `u` alone (`lowT_not_ADEu_of_degree`). On the monomial
`q^a u^m` the operator `4θ - δ²` (`θ = q ∂_q`, `δ = u ∂_u`) acts by `4a - m²`, which at
`a = d(m)` equals `-(m mod 2) ∈ {0, -1}`; hence `(4θ - δ²)(4θ - δ² + 1) Θ = 0`
coefficient by coefficient, while the operator is nonzero (it multiplies `q` by `20`).
-/

namespace Ising3D

/-- Coefficients of an Euler derivative: `[x^e] X_i ∂_i φ = e_i [x^e] φ`. -/
theorem lowTX_coeff_X_mul_pderiv (i : Fin 2) (φ : MvPowerSeries (Fin 2) ℚ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X i * MvPowerSeries.pderiv i φ) =
      (e i : ℚ) * MvPowerSeries.coeff e φ := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h]
    have h1 : 1 ≤ e i := by simpa using (Finsupp.single_le_iff.1 h)
    have h2 : (e - Finsupp.single i 1 : Fin 2 →₀ ℕ) i = e i - 1 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [h2, mul_comm]
    congr 1
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
  · have h0 : e i = 0 := by
      by_contra hne
      exact h (Finsupp.single_le_iff.2 (by omega))
    simp [h0]

/-- `4θ - δ²` acts on the coefficient of `q^a u^m` by `4a - m²`. -/
theorem lowTX_coeff_heatOp (G : MvPowerSeries (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowTX_heatOp G) =
      (4 * (e 0 : ℚ) - (e 1 : ℚ) ^ 2) * MvPowerSeries.coeff e G := by
  have h4 : (4 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.C 4 := by
    rw [map_ofNat]
  rw [lowTX_heatOp, map_sub, h4, MvPowerSeries.coeff_C_mul, lowTX_thetaQ, lowTX_deltaV,
    lowTX_deltaV, lowTX_coeff_X_mul_pderiv, lowTX_coeff_X_mul_pderiv,
    lowTX_coeff_X_mul_pderiv]
  ring

/-- The coefficients of `Θ`. -/
theorem lowTX_coeff_Theta (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e lowTX_Theta =
      if 2 ≤ e 1 ∧ e 0 = lowT_d (e 1) then (if Even (e 1) then 1 else 2) else 0 :=
  rfl

/-- `4 d(m) - m² = -(m mod 2)`, so `(4 d(m) - m²)(4 d(m) - m² + 1) = 0`. -/
theorem lowTX_heat_eigen (m : ℕ) :
    (4 * (lowT_d m : ℚ) - (m : ℚ) ^ 2) * (4 * (lowT_d m : ℚ) - (m : ℚ) ^ 2 + 1) = 0 := by
  have h := lowTG_d_sq m
  have hq : 4 * (lowT_d m : ℚ) - (m : ℚ) ^ 2 = -((m % 2 : ℕ) : ℚ) := by
    have : (4 * lowT_d m + m % 2 : ℕ) = (m ^ 2 : ℕ) := h
    have h' : 4 * (lowT_d m : ℚ) + ((m % 2 : ℕ) : ℚ) = (m : ℚ) ^ 2 := by exact_mod_cast this
    linarith
  rw [hq]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    norm_num

/-- **The mixed PDE.** `(4θ - δ²)(4θ - δ² + 1) Θ = 0`. -/
theorem lowTX_heat_Theta : lowTX_heatOp (lowTX_heatOp lowTX_Theta + lowTX_Theta) = 0 := by
  ext e
  rw [show MvPowerSeries.coeff e (0 : MvPowerSeries (Fin 2) ℚ) = 0 from map_zero _,
    lowTX_coeff_heatOp, map_add, lowTX_coeff_heatOp, lowTX_coeff_Theta]
  split_ifs with h hev
  · rw [h.2]
    linear_combination lowTX_heat_eigen (e 1)
  · rw [h.2]
    linear_combination 2 * lowTX_heat_eigen (e 1)
  · ring

/-- The operator `(4θ - δ²)(4θ - δ² + 1)` is nonzero: it sends `q` to `20 q`. -/
theorem lowTX_heatOp_X_zero :
    lowTX_heatOp (lowTX_heatOp (MvPowerSeries.X 0) + MvPowerSeries.X 0) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [show MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
      (0 : MvPowerSeries (Fin 2) ℚ) = 0 from map_zero _, lowTX_coeff_heatOp, map_add,
    lowTX_coeff_heatOp, MvPowerSeries.coeff_X] at h1
  simp only [Finsupp.single_eq_same, Fin.isValue, Finsupp.single_apply,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h1
  norm_num at h1

/-- `lowT_mono a m` evaluated at the two variables. -/
theorem lowTX_mono_apply (a m : ℕ) : lowT_mono a m 0 = a ∧ lowT_mono a m 1 = m :=
  ⟨lowTC_mono_zero a m, lowTC_mono_one a m⟩

/-- The coefficients of `Θ` in the `(a, m)` notation. -/
theorem lowTX_coeff_Theta_mono (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) lowTX_Theta =
      if 2 ≤ m ∧ a = lowT_d m then (if Even m then 1 else 2) else 0 := by
  rw [lowTX_coeff_Theta, lowTC_mono_zero, lowTC_mono_one]

/-- **Degree data.** A nonzero coefficient `[q^a u^m] Θ` has `m ≥ 2` and `a ≤ d(m)`. -/
theorem lowTX_Theta_van (a m : ℕ) (h : MvPowerSeries.coeff (lowT_mono a m) lowTX_Theta ≠ 0) :
    2 ≤ m ∧ a ≤ lowT_d m := by
  rw [lowTX_coeff_Theta_mono] at h
  by_cases h' : 2 ≤ m ∧ a = lowT_d m
  · exact ⟨h'.1, h'.2.le⟩
  · simp only [h', ↓reduceIte, ne_eq, not_true_eq_false] at h

/-- **Leading data.** `[q^{d(m)} u^m] Θ = [q^{d(m)} u^m] f` for `m ≥ 2`. -/
theorem lowTX_Theta_top (m : ℕ) (hm : 2 ≤ m) :
    MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowTX_Theta =
      MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy := by
  rw [lowTX_coeff_Theta_mono, lowT_coeff_law.2 m hm]
  simp [hm]

/-- **No algebraic differential equation in `u`.** -/
theorem lowTX_Theta_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowTX_Theta) := by
  refine lowT_not_ADEu_of_degree _ (fun a m h ↦ lowTX_Theta_van a m ?_) (fun m hm ↦ ?_)
  · intro h0
    apply h
    rw [MvPowerSeries.coeff_map, h0, map_zero]
  · rw [MvPowerSeries.coeff_map, lowTX_coeff_Theta_mono]
    simp only [hm, true_and, ↓reduceIte]
    split_ifs <;> norm_num

end Ising3D
