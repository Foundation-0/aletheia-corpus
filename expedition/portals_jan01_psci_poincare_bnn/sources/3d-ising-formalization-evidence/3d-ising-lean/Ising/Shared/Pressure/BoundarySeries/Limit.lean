import Ising.Shared.HighField.LatticeGas.MayerLimit
import Ising.Shared.Pressure.BoundarySeries.Roots

/-!
# Boundary series: the thermodynamic limit

A bound on `log Ξ_Λ(1)` minus a fixed finite combination of the coefficients of `log Ξ_Λ`,
proportional to `|Λ|` and uniform in the region `Λ`, passes to the limit over boxes:
`N⁻¹ log Ξ_B(1) → ψ(K) - 3K` and `N⁻¹ [zⁿ] log Ξ_B → b_n(K)`. Only finitely many coefficients
are involved, so no infinite sum is exchanged with the limit.

The file also records the finite-volume estimate in normalised form, for an arbitrary nonempty
region (`boundarySeries_finite_volume_error`) and for a box (`boundarySeries_box_error`).
-/

open Filter Topology

namespace Ising3D

/-- Reindexing `Σ_{n=1}^{N} f n = Σ_{n < N} f (n + 1)`. -/
theorem boundarySeries_sum_Icc_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm]

/-- **Boundary series in finite volume, normalised form.** For every nonempty finite region `Λ`
(in particular every box), every `K ≥ 0` and every `N ≥ 1`,
`| |Λ|⁻¹ log Ξ_Λ(1) - Σ_{n=1}^{N} |Λ|⁻¹ [zⁿ] log Ξ_Λ | ≤ (H_N + log 2) / N`,
uniformly in the region and in the coupling. Here `Ξ_Λ(1) = e^{-K |bonds Λ|} Z_Λ(K, 0)`. -/
theorem boundarySeries_finite_volume_error (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : ℝ)
    (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((latticeGasPoly Λ K).eval 1) / (Λ.card : ℝ) -
        ∑ n ∈ Finset.Icc 1 N, gasLogCoeff Λ K n / (Λ.card : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hv : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ.card_pos
  have h := boundarySeries_finite_volume Λ hΛ K hK M
  rw [boundarySeries_sum_Icc_eq_sum_range, boundarySeries_sum_Icc_eq_sum_range,
    ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hv, div_le_iff₀ hv, mul_comm]
  push_cast
  exact h

/-- **Boundary series for a finite box.** For a box with sides `L 0, L 1, L 2 ≥ 1` and
`N_B = L 0 · L 1 · L 2` sites, every `K ≥ 0` and every `N ≥ 1`,
`| N_B⁻¹ log Ξ_B(1) - Σ_{n=1}^{N} N_B⁻¹ [zⁿ] log Ξ_B | ≤ (H_N + log 2) / N`; the summands are the
finite-volume approximants of the Mayer coefficients `b_n(K)`. -/
theorem boundarySeries_box_error (L : Fin 3 → ℕ) (hL : ∀ i, 1 ≤ L i) (K : ℝ) (hK : 0 ≤ K)
    (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((latticeGasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        ∑ n ∈ Finset.Icc 1 N, gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hv : 0 < L 0 * L 1 * L 2 := by positivity
  have hne : (box L).Nonempty := Finset.card_pos.mp (by rw [card_box]; exact hv)
  have h := boundarySeries_finite_volume_error (box L) hne K hK N hN
  rwa [card_box] at h

/-- The normalised logarithm of the lattice-gas polynomial at the boundary point `z = 1` tends
to `ψ(K) - 3K` along boxes (`Z_B(K, 0) = e^{K |bonds|} Ξ_B(1)` and `|bonds| / N → 3`). -/
theorem boundarySeries_tendsto_log_eval_one (K : ℝ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        Real.log ((latticeGasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (isoPressure K - 3 * K)) := by
  have hlim := (tendsto_pressure (fun _ ↦ K) 0).sub
    (tendsto_card_bonds_box_div.const_mul K)
  rw [show pressure (fun _ ↦ K) 0 - K * 3 = isoPressure K - 3 * K by rw [isoPressure]; ring]
    at hlim
  refine hlim.congr fun L ↦ ?_
  have hZ := partitionFn_eq_latticeGasPoly (box L) K 0
  rw [zero_mul, add_zero, mul_zero, Real.exp_zero] at hZ
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' (eval_latticeGasPoly_pos _ K 1 zero_le_one).ne',
    Real.log_exp, add_div, mul_div_assoc]
  ring

/-- **Passage to the thermodynamic limit.** If, uniformly over nonempty regions `Λ`,
`|log Ξ_Λ(1) - Σ_{n < N} w_n [z^{n+1}] log Ξ_Λ - |Λ| a| ≤ |Λ| B`, then
`|ψ(K) - 3K - Σ_{n < N} w_n b_{n+1}(K) - a| ≤ B`. -/
theorem boundarySeries_limit_le (K : ℝ) (hK : 0 ≤ K) (w : ℕ → ℝ) (N : ℕ) (a B : ℝ)
    (h : ∀ Λ : Finset Site, Λ.Nonempty →
      |Real.log ((latticeGasPoly Λ K).eval 1) -
          ∑ n ∈ Finset.range N, w n * gasLogCoeff Λ K (n + 1) - Λ.card * a| ≤ Λ.card * B) :
    |isoPressure K - 3 * K - ∑ n ∈ Finset.range N, w n * mayerCoeff (n + 1) K - a| ≤ B := by
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log ((latticeGasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        ∑ n ∈ Finset.range N,
          w n * (gasLogCoeff (box L) K (n + 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - a) atTop
      (𝓝 (isoPressure K - 3 * K - ∑ n ∈ Finset.range N, w n * mayerCoeff (n + 1) K - a)) :=
    ((boundarySeries_tendsto_log_eval_one K).sub (tendsto_finsetSum _ fun n _ ↦
      (tendsto_mayerCoeff K hK (n + 1)).const_mul (w n))).sub_const a
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
  have h0 : 1 ≤ L 0 := hL 0
  have h1 : 1 ≤ L 1 := hL 1
  have h2 : 1 ≤ L 2 := hL 2
  have hv : 0 < L 0 * L 1 * L 2 := by positivity
  have hne : (box L).Nonempty := Finset.card_pos.mp (by rw [card_box]; exact hv)
  have hh := h (box L) hne
  rw [card_box] at hh
  have hvpos : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by exact_mod_cast hv
  have heq : Real.log ((latticeGasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
      ∑ n ∈ Finset.range N,
        w n * (gasLogCoeff (box L) K (n + 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - a =
      (Real.log ((latticeGasPoly (box L) K).eval 1) -
        ∑ n ∈ Finset.range N, w n * gasLogCoeff (box L) K (n + 1) -
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * a) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    rw [sub_div, sub_div, Finset.sum_div, mul_div_cancel_left₀ _ hvpos.ne']
    simp only [mul_div_assoc]
  rw [heq, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos, mul_comm B]
  exact hh

/-- The error bound of the boundary series tends to zero: `(H_N + log 2) / N → 0`. -/
theorem boundarySeries_tendsto_bound :
    Tendsto (fun N : ℕ ↦ ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1)) atTop
      (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro
  have h2 : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun N ↦ ?_
  rw [boundarySeries_sum_Icc_eq_sum_range]
  push_cast
  ring

end Ising3D
