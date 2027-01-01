import Ising.Shared.HighField.LatticeGas.MayerValuesZero
import Ising.Shared.HighField.LatticeGas.MayerValuesCluster
import Ising.Shared.HighField.LatticeGas.MayerValuesThree
import Ising.Shared.HighField.Scalar.Definitions

/-!
# Regression values of the high-field (Mayer) coefficients of the 3D Ising model

Exact values documenting that the definitions `mayerCoeff`, `isoPressure` and `hfScalar` mean
what they should.

* `mayerCoeff_one`: `b₁(K) = e^{-12K}` for every real `K`;
* `mayerCoeff_two`: `b₂(K) = 3 e^{-20K} - (7/2) e^{-24K}` for every real `K`;
* `mayerCoeff_three`: `b₃(K) = 15 e^{-28K} - 36 e^{-32K} + (64/3) e^{-36K}` for every real `K`;
* `mayerCoeff_zero_coupling`: `b_n(0) = (-1)^{n+1}/n` (independent spins);
* `isoPressure_zero`: `ψ(0) = log 2`;
* `not_summable_mayerCoeff_zero_coupling`: the family `b_n(0)` is not summable;
* `hfScalar_zero_coupling`: `F_0(z) = log (1 + z)` on the open unit disc.

The first three use the cluster formula `b_n(K) = Σ_{T ∈ normClusters n} [zⁿ] w(T)`: for
`n = 1` only the origin contributes; for `n = 2` the origin contributes `-e^{-24K}/2` and each
of the three nearest-neighbour pairs `{0, e_d}` contributes `e^{-20K} - e^{-24K}`; for `n = 3`
the origin contributes `e^{-36K}/3`, each nearest-neighbour pair `2 e^{-36K} - 2 e^{-32K}` and
each of the fifteen three-site paths `e^{-28K} - 2 e^{-32K} + e^{-36K}`. The values at `K = 0`
come from `Ξ_Λ(z) = (1 + z)^{|Λ|}` and `Z_Λ(0, 0) = 2^{|Λ|}`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- `b₁(K) = e^{-12K}`: one overturned spin breaks six bonds. -/
theorem mayerCoeff_one (K : ℝ) : mayerCoeff 1 K = Real.exp (-12 * K) := by
  rw [mayerValues_clusterSum, Finset.sum_eq_single_of_mem {0}
    (mayerValues_origin_mem_normClusters le_rfl) fun T hT hne ↦ ?_,
    mayerValues_coeff_one_bulkWeight_origin]
  refine coeff_gasClusterWeight_eq_zero_of_card _ K T 1 ?_
  by_contra hc
  exact hne (mayerValues_eq_origin_of_card_le_one hT (not_lt.1 hc))

/-- `b₂(K) = 3 e^{-20K} - (7/2) e^{-24K}`. -/
theorem mayerCoeff_two (K : ℝ) :
    mayerCoeff 2 K = 3 * Real.exp (-20 * K) - 7 / 2 * Real.exp (-24 * K) := by
  rw [mayerValues_clusterSum, mayerValues_clusterSum_two,
    mayerValues_coeff_two_bulkWeight_origin]
  simp only [mayerValues_coeff_two_bulkWeight_pair, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `b₃(K) = 15 e^{-28K} - 36 e^{-32K} + (64/3) e^{-36K}`. -/
theorem mayerCoeff_three (K : ℝ) :
    mayerCoeff 3 K =
      15 * Real.exp (-28 * K) - 36 * Real.exp (-32 * K) + 64 / 3 * Real.exp (-36 * K) := by
  rw [mayerValues_clusterSum, mayerValues_clusterSum_three,
    mayerValues_coeff_three_bulkWeight_origin]
  simp only [mayerValues_coeff_three_bulkWeight_pair, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- At `K = 0` the spins are independent: `b_n(0) = (-1)^{n+1}/n`. -/
theorem mayerCoeff_zero_coupling (n : ℕ) (hn : 1 ≤ n) :
    mayerCoeff n 0 = (-1 : ℝ) ^ (n + 1) / n :=
  (mayerValues_tendsto_gasLogCoeff_zero n hn).limUnder_eq

/-- `ψ(0) = log 2`. -/
theorem isoPressure_zero : isoPressure 0 = Real.log 2 :=
  mayerValues_tendsto_logPartition_zero.limUnder_eq

/-- At `K = 0` the high-field series is not absolutely convergent at the boundary point: the
family `b_n(0)` is not summable (it is the alternating harmonic series). -/
theorem not_summable_mayerCoeff_zero_coupling :
    ¬ Summable (fun n : ℕ ↦ mayerCoeff (n + 1) 0) := by
  intro h
  have h2 : (fun n : ℕ ↦ |mayerCoeff (n + 1) 0|) = fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    funext n
    rw [mayerCoeff_zero_coupling (n + 1) (by omega), abs_div, abs_pow, abs_neg, abs_one,
      one_pow, Nat.abs_cast, one_div]
  have h1 := h.abs
  rw [h2] at h1
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h1)

/-- `F_0(z) = log(1 + z)` on the unit disc. -/
theorem hfScalar_zero_coupling (z : ℂ) (hz : ‖z‖ < 1) : hfScalar 0 z = Complex.log (1 + z) := by
  unfold hfScalar
  rw [← (Complex.hasSum_taylorSeries_log hz).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(mayerCoeff_spec 0 le_rfl).2.1]
  · rw [mayerCoeff_zero_coupling n hn]
    push_cast
    ring

end Ising3D
