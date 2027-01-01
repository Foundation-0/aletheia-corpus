import Ising.Shared.Analysis.PowerSeries.MvLogCoeffBound
import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Pressure.Convergence.IsoCoeffBound

/-!
# Coefficient bounds for the free energy from a zero-free polydisc
-/

namespace Ising3D

/-- If the even-subgraph polynomials of all regions have no zeros on the closed polydisc of
polyradius `ρ`, then `|[q^m] f| · ρ^m ≤ 24 (2|m| + 1)³`. -/
theorem abs_coeff_htFreeEnergy_mul_le (ρ : Fin 3 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (hzf : ∀ (Λ : Finset Site) (z : Fin 3 → ℂ), (∀ d, ‖z d‖ ≤ ρ d) →
      MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0)
    (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ∏ d, ρ d ^ m d ≤
      24 * (2 * (m.degree : ℝ) + 1) ^ 3 := by
  have hP : 0 ≤ ∏ d, ρ d ^ m d := Finset.prod_nonneg fun d _ ↦ pow_nonneg (hρ d).le _
  rw [coeff_htFreeEnergy_eq_mixedDifference m (fun _ ↦ 2 * m.degree + 1) (fun _ ↦ le_rfl)]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hP).trans ?_
  rw [Finset.sum_mul]
  have hterm : ∀ ε : Fin 3 → Fin 2,
      |(-1 : ℝ) ^ (∑ d, (ε d : ℕ)) * ((MvPowerSeries.coeff m (logSeries
        (bonds (box fun d ↦ 2 * m.degree + 1 - (ε d : ℕ)))) : ℚ) : ℝ)| * ∏ d, ρ d ^ m d ≤
        3 * (2 * (m.degree : ℝ) + 1) ^ 3 := by
    intro ε
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (abs_coeff_logSeries_mul_le _ ρ hρ (hzf _) m).trans ?_
    have hc := card_bonds_box_le (fun d ↦ 2 * m.degree + 1 - (ε d : ℕ)) (2 * m.degree + 1)
      fun d ↦ by omega
    exact_mod_cast hc
  refine (Finset.sum_le_sum fun ε _ ↦ hterm ε).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end Ising3D
