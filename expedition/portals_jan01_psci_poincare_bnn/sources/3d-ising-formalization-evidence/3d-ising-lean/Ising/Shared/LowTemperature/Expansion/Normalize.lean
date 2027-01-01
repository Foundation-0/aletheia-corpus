import Ising.Shared.LowTemperature.Expansion.Geom
import Ising.Shared.LowTemperature.Expansion.NormBonds

/-!
# The low-temperature obstruction: finite normalisation (`LT-FINITE-NORMALIZATION`)

Each direction has `L³ + L²` bonds meeting `Λ_L`; dividing every broken bond's weight by its
all-plus weight gives the factor `e^{-2K_i}`, so
`Z_L = exp((K_x + 2K_⊥)(L³ + L²)) Ξ_L(e^{-4K_x}, e^{-4K_⊥})`.
-/

namespace Ising3D

/-- The plus-boundary partition function in terms of `Ξ_L`. -/
theorem lowT_normalization (L : ℕ) (hL : 1 ≤ L) (Kx Kp : ℝ) :
    lowT_Z L Kx Kp = Real.exp ((Kx + 2 * Kp) * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2)) *
      MvPolynomial.eval ![Real.exp (-4 * Kx), Real.exp (-4 * Kp)]
        (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) := by
  rw [lowT_Z, quickEvalHt_sum, lowT_Xi, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [lowTM_energy_eq L hL Kx Kp (Finset.mem_powerset.1 hS)]
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Ising3D
