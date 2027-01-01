import Ising.Shared.Foundations.CollectedResults
import Ising.PaperI.Arithmetic.MahlerMeasure.MahlerLog
import Ising.PaperI.Arithmetic.MahlerMeasure.MahlerEval

/-!
# The Mahler-measure normalisation of Appendix C.1

The first half of Appendix C.1 of `manuscript/ising_obstructions_combined.tex`
(l.2872-2893): for real `κ > 6` and the simple cubic step polynomial
`L(θ) = Σ_i (X_i + X_i⁻¹) = Σ_i 2 cos(2πθ_i)` on the torus,

`m(L - κ) = ∫_{[0,1]³} log |L(θ) - κ| dθ = log κ - Σ_{m ≥ 1} u_m / (m κ^m)
  = log κ + log Φ(1/κ)`,

where `u_m = cubicReturn m` is the number of closed walks of length `m` on `ℤ³` and `Φ` is the
lattice return product (`cubicPhi`), whose power series converges at `1/κ` with sum
`exp(-Σ_{m ≥ 1} u_m / (m κ^m))` (`combR_mahler_normalization`).

Since `|L| ≤ 6 < κ`, the series `log |L - κ| = log κ - Σ_m (L/κ)^m / m` converges uniformly and
is integrated termwise, with `∫ L^m = u_m` by orthogonality of the characters of the torus
(`CombRMahlerTorus.lean`, `CombRMahlerLog.lean`). The evaluation of `Φ` uses `|c_n| ≤ 6^n` and
the equation `F' = -U' F` for `F(y) = Σ c_n y^n`, `U(y) = Σ u_m y^m / m` on `|y| < 1/6`
(`CombRMahlerEval.lean`). Bertin's evaluation of `m(L - κ)` (the second half of Appendix C.1)
is external; `eq:bertin` itself is proved by another route (`bridge_prop41_laurent`).
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- **Appendix C.1, the logarithmic Mahler measure** (l.2888-2893): for real `κ > 6`,
`∫_{[0,1]³} log|L(θ) - κ| dθ = log κ - Σ_{m ≥ 1} u_m/(m κ^m) = log κ + log Φ(1/κ)`, where
`L = Σ_i 2cos(2πθ_i)` and `u_m` is the number of closed walks of length `m` on `ℤ³`. -/
theorem combR_mahler_normalization (κ : ℝ) (hκ : 6 < κ) :
    (∫ θ in Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1),
        Real.log |∑ i, 2 * Real.cos (2 * Real.pi * θ i) - κ|) =
      Real.log κ - ∑' m : ℕ, (cubicReturn (m + 1) : ℝ) / (((m : ℝ) + 1) * κ ^ (m + 1)) ∧
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n cubicPhi : ℤ) : ℝ) * κ⁻¹ ^ n)
      (Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) / (((m : ℝ) + 1) * κ ^ (m + 1)))) := by
  refine ⟨combR_mahler_integral_log κ hκ, ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hx : |κ⁻¹| < 1 / 6 := by
    rw [abs_inv, abs_of_pos hκ0, one_div]
    exact (inv_lt_inv₀ hκ0 (by norm_num)).2 hκ
  have e : (fun m : ℕ ↦ (cubicReturn (m + 1) : ℝ) / (((m : ℝ) + 1) * κ ^ (m + 1))) =
      fun m ↦ (cubicReturn (m + 1) : ℝ) * κ⁻¹ ^ (m + 1) / ((m : ℝ) + 1) := by
    funext m
    rw [inv_pow]
    field_simp
  rw [e]
  exact combR_mahler_phi_hasSum hx

end

end Ising3D
