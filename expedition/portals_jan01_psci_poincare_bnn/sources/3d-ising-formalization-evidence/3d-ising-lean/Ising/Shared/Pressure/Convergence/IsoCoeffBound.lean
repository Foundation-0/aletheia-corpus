import Ising.Shared.Lattice.Series.ZeroFreeDisc
import Ising.Shared.Pressure.Convergence.IsoPolyBridge
import Ising.Shared.Analysis.PowerSeries.LogCoeffBound
import Ising.Shared.Lattice.Coefficients.IsoMixedDifference

/-!
# An exponential bound on the coefficients of the isotropic series
-/

open scoped Polynomial

namespace Ising3D

/-- `isoPoly G` has no complex zero in the disc `|t| < 1/100`. -/
theorem isoPoly_eval_ne_zero (G : Finset Bond) (z : ℂ) (hz : ‖z‖ < 1 / 100) :
    Polynomial.eval₂ (Int.castRingHom ℂ) z (isoPoly G) ≠ 0 := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  rw [← hv, eval₂_isoPoly_sq]
  apply sourceSum_empty_ne_zero
  have h1 : ‖v‖ ^ 2 < 1 / 100 := by rw [← norm_pow, hv]; exact hz
  nlinarith [norm_nonneg v]

/-- The `n`-th coefficient of the isotropic logarithm of a bond set `G` is at most
`|G| · 100ⁿ` in absolute value. -/
theorem abs_coeff_rename_logSeries_le (G : Finset Bond) (n : ℕ) :
    |((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) :
      PowerSeries ℚ) : ℚ) : ℝ)| ≤ G.card * 100 ^ n := by
  rw [rename_logSeries]
  refine (abs_coeff_log_le_of_zero_free (isoPoly G) (coeff_zero_isoPoly G) (1 / 100)
    (by norm_num) (fun z hz ↦ isoPoly_eval_ne_zero G z hz) n).trans ?_
  rw [one_div, inv_pow, div_inv_eq_mul]
  gcongr
  exact_mod_cast natDegree_isoPoly_le G

/-- A box with all sides at most `m` has at most `3 m³` bonds. -/
theorem card_bonds_box_le (L : Fin 3 → ℕ) (m : ℕ) (hL : ∀ d, L d ≤ m) :
    (bonds (box L)).card ≤ 3 * m ^ 3 := by
  calc (bonds (box L)).card ≤ (box L ×ˢ (Finset.univ : Finset (Fin 3))).card :=
        Finset.card_filter_le _ _
    _ = (∏ d, L d) * 3 := by
        rw [Finset.card_product, box, Fintype.card_piFinset]
        simp
    _ ≤ 3 * m ^ 3 := by
        rw [Fin.prod_univ_three]
        have h0 := hL 0
        have h1 := hL 1
        have h2 := hL 2
        calc L 0 * L 1 * L 2 * 3 ≤ m * m * m * 3 := by gcongr
          _ = 3 * m ^ 3 := by ring

/-- The coefficients of the isotropic high-temperature series grow at most like `100ⁿ` (up to a
polynomial factor). -/
theorem abs_coeff_isotropicSeries_le (n : ℕ) :
    |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n := by
  rw [coeff_isotropicSeries_eq_mixedDifference n (fun _ ↦ 2 * n + 1) (fun _ ↦ le_rfl)]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ε : Fin 3 → Fin 2,
      |(-1 : ℝ) ^ (∑ d, (ε d : ℕ)) * ((PowerSeries.coeff n (MvPowerSeries.rename
        (fun _ : Fin 3 ↦ ()) (logSeries (bonds (box fun d ↦ 2 * n + 1 - (ε d : ℕ)))) :
          PowerSeries ℚ) : ℚ) : ℝ)| ≤ 3 * (2 * n + 1) ^ 3 * 100 ^ n := by
    intro ε
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (abs_coeff_rename_logSeries_le _ n).trans ?_
    have hc := card_bonds_box_le (fun d ↦ 2 * n + 1 - (ε d : ℕ)) (2 * n + 1) fun d ↦ by omega
    gcongr
    exact_mod_cast hc
  refine (Finset.sum_le_sum fun ε _ ↦ hterm ε).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end Ising3D
