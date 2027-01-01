import Ising.Shared.Theta.Series.Theta
import Ising.Shared.Theta.Series.Decomp

/-!
# Stage A8: the gauge identity

Stage A8 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`):
`V_d^d ∏_r θ_{n,2d-r}^{r²} = q^{A_d} Θ^{8A_d + S_d}` for the gauge series
`V_d = D⁷ E^{-μ_d} T_d^{8d}`, `d = 2ⁿ` (`thetaTower_gauge`).

By the theta product formula `thetaTower_product`,
`∏_r θ_{n,2d-r}^{r²} = q^{A_d} E^{4d² S_d} (∏_r K_r^{r²})^d` (`thetaTowerGauge_prod`; the
exponents are the sums `Σ_r r² = S_d` and `Σ_r r² ((2d-r)²-1)/8 = A_d` of
`thetaTower_exponents`). Multiplying by `V_d^d = D^{7d} E^{-dμ_d} T_d^{8d²}`, the residue-class
decomposition `D⁷ ∏_r K_r^{r²} T_d^{8d} = 1` (`thetaTower_decomp`) removes `D`, `K` and `T`, and
`4d² S_d = d μ_d + 3 (8A_d + S_d)` (`thetaTowerGauge_exponent`) together with `E³ = Θ`
(`modTwo_jacobi`) gives the right-hand side.
-/

open PowerSeries

namespace Ising3D

/-- The exponent identity `4d² S_d = d μ_d + 3 (8 A_d + S_d)`, `d = 2ⁿ`. -/
theorem thetaTowerGauge_exponent (n : ℕ) :
    4 * 4 ^ n * thetaTowerS n =
      2 ^ n * thetaTowerMu n + 3 * (8 * thetaTowerA n + thetaTowerS n) := by
  obtain ⟨-, -, -, -, -, -, hrel⟩ := thetaTower_exponents n
  have h3 : 3 ≤ 4 * 4 ^ n := by
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h4 : (4 * 4 ^ n - 3) * thetaTowerS n + 3 * thetaTowerS n = 4 * 4 ^ n * thetaTowerS n := by
    rw [← add_mul, Nat.sub_add_cancel h3]
  rw [← h4, ← hrel]
  ring

/-- The product of the theta functions by the theta product formula:
`∏_r θ_{n,2d-r}^{r²} = q^{A_d} E^{4d² S_d} (∏_r K_r^{r²})^d`, `d = 2ⁿ`. -/
theorem thetaTowerGauge_prod (n : ℕ) :
    ∏ r ∈ thetaTowerOdd n, thetaTowerLevelTheta n (2 ^ (n + 1) - r : ℕ) ^ (r ^ 2) =
      X ^ thetaTowerA n * modTwoEta ^ (4 * 4 ^ n * thetaTowerS n) *
        (∏ r ∈ thetaTowerOdd n, thetaTowerK n r ^ (r ^ 2)) ^ (2 ^ n) := by
  obtain ⟨-, -, -, -, hS, hA, -⟩ := thetaTower_exponents n
  rw [← hA, ← hS, ← Finset.prod_pow_eq_pow_sum, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range] at hr
  rw [thetaTower_product n r hr.2 hr.1]
  ring

/-- (G) **The gauge identity**: `V_d^d ∏_r θ_{n,2d-r}^{r²} = q^{A_d} Θ^{8A_d + S_d}`. -/
theorem thetaTower_gauge (n : ℕ) :
    thetaTowerV n ^ (2 ^ n) *
        ∏ r ∈ thetaTowerOdd n, thetaTowerLevelTheta n (2 ^ (n + 1) - r : ℕ) ^ (r ^ 2) =
      X ^ thetaTowerA n * thetaTowerJacobi ^ (8 * thetaTowerA n + thetaTowerS n) := by
  have hdec := thetaTower_decomp n
  have hi : modTwoEta * modTwoEta⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [modTwoEta, thetaTowerProd_constantCoeff]
      exact one_ne_zero)
  rw [thetaTowerGauge_prod, thetaTowerV, thetaTowerGauge_exponent, ← modTwo_jacobi]
  generalize modTwoEta⁻¹ = i at hi ⊢
  generalize (∏ r ∈ thetaTowerOdd n, thetaTowerK n r ^ (r ^ 2)) = P at hdec ⊢
  calc (modTwoD ^ 7 * i ^ thetaTowerMu n * thetaTowerT n ^ (8 * 2 ^ n)) ^ 2 ^ n *
        (X ^ thetaTowerA n *
          modTwoEta ^ (2 ^ n * thetaTowerMu n + 3 * (8 * thetaTowerA n + thetaTowerS n)) *
          P ^ 2 ^ n)
      = X ^ thetaTowerA n * (modTwoD ^ 7 * P * thetaTowerT n ^ (8 * 2 ^ n)) ^ 2 ^ n *
          (modTwoEta * i) ^ (2 ^ n * thetaTowerMu n) *
          (modTwoEta ^ 3) ^ (8 * thetaTowerA n + thetaTowerS n) := by ring
    _ = X ^ thetaTowerA n * (modTwoEta ^ 3) ^ (8 * thetaTowerA n + thetaTowerS n) := by
      rw [hdec, hi, one_pow, one_pow, mul_one, mul_one]

end Ising3D
