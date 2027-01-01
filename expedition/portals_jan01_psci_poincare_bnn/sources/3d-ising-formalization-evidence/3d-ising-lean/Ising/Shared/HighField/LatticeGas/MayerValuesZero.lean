import Ising.Shared.HighField.LatticeGas.MayerLimit
import Ising.Shared.HighField.LatticeGas.GasClusterDisjoint

/-!
# Regression values at zero coupling: independent spins

At `K = 0` the spins are independent, the lattice-gas polynomial of a region `Λ` is
`Ξ_Λ(z) = (1 + z)^{|Λ|}` and `Z_Λ(0, 0) = 2^{|Λ|}`. Hence, exactly in every finite volume,
`[zⁿ] log Ξ_Λ = |Λ| (-1)^{n+1}/n`, and the per-site quantities are constant along the boxes:

* `mayerValues_gasLogCoeff_zero`: `[zⁿ] log Ξ_Λ = |Λ| (-1)^{n+1}/n` at `K = 0`;
* `mayerValues_tendsto_gasLogCoeff_zero`: the per-site coefficient of a box tends to
  `(-1)^{n+1}/n`;
* `mayerValues_tendsto_logPartition_zero`: `N⁻¹ log Z_N(0, 0) → log 2`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- At `K = 0` every set of minus spins has weight `1`, so the lattice-gas polynomial is
`Ξ_Λ(z) = Σ_{S ⊆ Λ} z^{|S|} = (1 + z)^{|Λ|}`. -/
theorem mayerValues_latticeGasPoly_zero (Λ : Finset Site) :
    latticeGasPoly Λ 0 = (1 + Polynomial.X) ^ Λ.card := by
  unfold latticeGasPoly
  simp only [mul_zero, zero_mul, Real.exp_zero]
  rw [← Finset.prod_const, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const, Polynomial.X_pow_eq_monomial]

/-- The formal logarithm of a power: `log (f ^ N) = N • log f` for a real power series `f` with
constant coefficient `1`. -/
theorem mayerValues_logOf_pow (f : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) (N : ℕ) :
    PowerSeries.logOf (f ^ N) = N • PowerSeries.logOf f := by
  induction N with
  | zero =>
    have h := logOf_mul_real 1 1 (map_one _) (map_one _)
    rw [mul_one] at h
    simpa using h
  | succ N ih =>
    rw [pow_succ, logOf_mul_real _ _ (by simp [hf]) hf, ih, succ_nsmul]

/-- At `K = 0`, exactly in every finite volume, `[zⁿ] log Ξ_Λ = |Λ| (-1)^{n+1}/n` for `n ≥ 1`:
the logarithm of `(1 + z)^{|Λ|}` is `|Λ| log(1 + z)`. -/
theorem mayerValues_gasLogCoeff_zero (Λ : Finset Site) (n : ℕ) (hn : 1 ≤ n) :
    gasLogCoeff Λ 0 n = Λ.card * ((-1 : ℝ) ^ (n + 1) / n) := by
  have hn0 : n ≠ 0 := by omega
  rw [gasLogCoeff, ← PowerSeries.logOf_eq, mayerValues_latticeGasPoly_zero, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    mayerValues_logOf_pow _ (by simp), PowerSeries.logOf_one_add_X, map_nsmul,
    PowerSeries.coeff_log]
  simp [hn0]

/-- A box all of whose sides are at least `1` has a nonzero number of sites. -/
theorem mayerValues_box_card_ne_zero {L : Fin 3 → ℕ} (hL : (fun _ ↦ 1) ≤ L) :
    ((L 0 * L 1 * L 2 : ℕ) : ℝ) ≠ 0 := by
  have h0 : 1 ≤ L 0 := hL 0
  have h1 : 1 ≤ L 1 := hL 1
  have h2 : 1 ≤ L 2 := hL 2
  have : 1 ≤ L 0 * L 1 * L 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact_mod_cast (Nat.one_le_iff_ne_zero.1 this)

/-- At `K = 0` the per-site coefficient `N⁻¹ [zⁿ] log Ξ_B` of a box is eventually the constant
`(-1)^{n+1}/n`, hence converges to it. -/
theorem mayerValues_tendsto_gasLogCoeff_zero (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun L : Fin 3 → ℕ ↦ gasLogCoeff (box L) 0 n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 ((-1 : ℝ) ^ (n + 1) / n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
  rw [mayerValues_gasLogCoeff_zero _ n hn, card_box,
    mul_div_cancel_left₀ _ (mayerValues_box_card_ne_zero hL)]

/-- At zero coupling and zero field every configuration has Boltzmann weight `1`:
`Z_Λ(0, 0) = 2^{|Λ|}`. -/
theorem mayerValues_partitionFn_zero (Λ : Finset Site) :
    partitionFn Λ (fun _ ↦ 0) 0 = 2 ^ Λ.card := by
  simp [partitionFn, boltzmann]

/-- At zero coupling and zero field `N⁻¹ log Z_N = log 2` on every nonempty box, so the
finite-volume pressures converge to `log 2`. -/
theorem mayerValues_tendsto_logPartition_zero :
    Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) (fun _ ↦ 0) 0) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (Real.log 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
  rw [mayerValues_partitionFn_zero, Real.log_pow, card_box,
    mul_div_cancel_left₀ _ (mayerValues_box_card_ne_zero hL)]

end Ising3D
