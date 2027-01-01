import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Clusters.BoxFormula
import Ising.Shared.Lattice.Series.HtLogBridge

/-!
# The thermodynamic limit equals the eight-box mixed difference
-/

open Filter Topology

namespace Ising3D

/-- `(n - k) / n → 1` in `ℚ` as `n → ∞` (truncated subtraction). -/
theorem tendsto_natSub_div_self (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℚ) / (n : ℚ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 - (k : ℚ) / (n : ℚ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (k : ℚ)).const_sub 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_sub (by omega), sub_div, div_self hn0]

/-- The normalised box-translate count `Π_d (L_d - e_d)⁺ / (L 0 L 1 L 2)` tends to `1` as all
sides of the box tend to infinity. -/
theorem tendsto_prod_sub_div_box (e : Fin 3 → ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦ (∏ d, ((L d - e d : ℕ) : ℚ)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))
      atTop (𝓝 1) := by
  have h : ∀ d, Tendsto (fun L : Fin 3 → ℕ ↦ ((L d - e d : ℕ) : ℚ) / (L d : ℚ)) atTop (𝓝 1) :=
    fun d ↦ (tendsto_natSub_div_self (e d)).comp
      (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL d⟩)
  have h3 := ((h 0).mul (h 1)).mul (h 2)
  simp only [one_mul] at h3
  refine h3.congr fun L ↦ ?_
  simp only [Fin.prod_univ_three, Nat.cast_mul]
  rw [div_mul_div_comm, div_mul_div_comm]

/-- If the coefficient of `m` in `log Z` of every box is the box formula
`Σ_e w(e) Π_d (L_d - e_d)⁺`, then the normalised coefficients of `log Z^{HT}` of the boxes tend
to `Σ_e w(e)`. -/
theorem tendsto_coeff_htLog_box (m : Fin 3 →₀ ℕ) (s : Finset (Fin 3 → ℕ))
    (w : (Fin 3 → ℕ) → ℚ)
    (hsw : ∀ L : Fin 3 → ℕ, MvPowerSeries.coeff m (logSeries (bonds (box L))) =
      ∑ e ∈ s, w e * ∏ d, ((L d - e d : ℕ) : ℚ)) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        MvPowerSeries.coeff (2 • m) (htLog (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))
      atTop (𝓝 (∑ e ∈ s, w e)) := by
  have h : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ e ∈ s, w e *
      ((∏ d, ((L d - e d : ℕ) : ℚ)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))) atTop
      (𝓝 (∑ e ∈ s, w e * 1)) :=
    tendsto_finsetSum s fun e _ ↦ (tendsto_prod_sub_div_box e).const_mul (w e)
  simp only [mul_one] at h
  refine h.congr fun L ↦ ?_
  rw [coeff_two_smul_htLog, hsw, Finset.sum_div]
  simp only [mul_div_assoc]

/-- Under the box formula, the coefficient of `m` in the free energy is `Σ_e w(e)`. -/
theorem coeff_htFreeEnergy_eq_sum (m : Fin 3 →₀ ℕ) (s : Finset (Fin 3 → ℕ))
    (w : (Fin 3 → ℕ) → ℚ)
    (hsw : ∀ L : Fin 3 → ℕ, MvPowerSeries.coeff m (logSeries (bonds (box L))) =
      ∑ e ∈ s, w e * ∏ d, ((L d - e d : ℕ) : ℚ)) :
    MvPowerSeries.coeff m htFreeEnergy = ∑ e ∈ s, w e := by
  rw [MvPowerSeries.coeff_apply]
  exact (tendsto_coeff_htLog_box m s w hsw).limUnder_eq

/-- The coefficient of `m` in the reduced free energy `f` (a thermodynamic limit) equals the
three-axis mixed difference of the coefficients of `log Z` over the eight boxes with sides
`L_d - ε_d`, `ε ∈ {0,1}³`, as soon as every side is at least `2 |m| + 1`. -/
theorem coeff_htFreeEnergy_eq_mixedDifference (m : Fin 3 →₀ ℕ) (L : Fin 3 → ℕ)
    (hL : ∀ d, 2 * m.degree + 1 ≤ L d) :
    MvPowerSeries.coeff m htFreeEnergy =
      ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        MvPowerSeries.coeff m (logSeries (bonds (box fun d ↦ L d - (ε d : ℕ)))) := by
  obtain ⟨s, w, hs, hsw⟩ := coeff_logSeries_box m
  rw [coeff_htFreeEnergy_eq_sum m s w hsw]
  simp only [hsw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have key : ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
      ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ) = 1 := by
    simp_rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun d (j : Fin 2) ↦ (-1 : ℚ) ^ (j : ℕ) * ((L d - j - e d : ℕ) : ℚ)]
    refine Finset.prod_eq_one fun d _ ↦ ?_
    have h1 := hs e he d
    have h2 := hL d
    have h3 : L d - 0 - e d = (L d - 1 - e d) + 1 := by omega
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, h3,
      Nat.cast_add, Nat.cast_one]
    ring
  symm
  calc ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        (w e * ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ))
      = w e * ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          ∏ d, ((L d - (ε d : ℕ) - e d : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ ↦ by ring
    _ = w e := by rw [key, mul_one]

end Ising3D
