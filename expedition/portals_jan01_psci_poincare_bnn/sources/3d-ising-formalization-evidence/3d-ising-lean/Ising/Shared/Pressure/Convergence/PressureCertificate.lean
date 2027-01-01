import Ising.Shared.Consequences.Correlations.LeeYang

/-!
# Pressure certificate from finitely many Mayer coefficients (CP1, CP2)

Isotropic case of the pressure certificate CP-v1 of the constructive pressure handoff of
2026-11-29 (`K₁ = K₂ = K₃ = K`, `S = 3K`, `J_n = b_n(K) = mayerCoeff n K`). For `K ≥ 0`,
`N ≥ 1` and `0 < z < 1` put

`P_N = Σ_{n=1}^{N} b_n(K) zⁿ`, `R_N = z^{N+1} / ((N+1)(1 - z))`, `H(z) = -(1/2) log z`.

* **CP1** (`pressure_certificate_bounds`): `3K + P_N - R_N ≤ ψ(K) ≤ 3K + P_N + R_N + H(z)`;
  the midpoint `3K + P_N + H(z)/2` has error at most `R_N + H(z)/2`
  (`pressure_certificate_midpoint`).
* **CP2** (`tendsto_mayerSeries_abel`): `ψ(K) = 3K + lim_{z ↑ 1} Σ_{n ≥ 1} b_n(K) zⁿ`.

Both follow from the Lee–Yang bound `|b_n| ≤ 1/n` and the field bracket
`P(K, h) - h ≤ ψ(K) ≤ P(K, h)` at `h = H(z)`, where `e^{-2h} = z`.
-/

open Filter Topology

namespace Ising3D

/-- For `K ≥ 0` and `0 < z < 1` the Mayer series (without its vanishing constant term) sums to
`P(K, h) - 3K - h` at `h = -(log z)/2`. -/
theorem boundarySeries_hasSum_mayerSeries (K : ℝ) (hK : 0 ≤ K) (z : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ mayerCoeff (n + 1) K * z ^ (n + 1))
      (pressure (fun _ ↦ K) (-(Real.log z) / 2) - 3 * K + Real.log z / 2) := by
  obtain ⟨-, h0, -, hsum⟩ := mayerCoeff_spec K hK
  have h2 := (hasSum_nat_add_iff' 1).2 (hsum z hz0 hz1)
  simpa only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] using h2

/-- **Field bracket in the fugacity variable.** For `K ≥ 0` and `0 < z < 1`,
`3K + Σ_{n ≥ 1} b_n zⁿ ≤ ψ(K) ≤ 3K + Σ_{n ≥ 1} b_n zⁿ - (1/2) log z`. -/
theorem boundarySeries_mayerSeries_bounds (K : ℝ) (hK : 0 ≤ K) (z : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    3 * K + ∑' n : ℕ, mayerCoeff (n + 1) K * z ^ (n + 1) ≤ isoPressure K ∧
      isoPressure K ≤
        3 * K + ∑' n : ℕ, mayerCoeff (n + 1) K * z ^ (n + 1) + -(1 / 2) * Real.log z := by
  rw [(boundarySeries_hasSum_mayerSeries K hK z hz0 hz1).tsum_eq]
  have hh : 0 ≤ -(Real.log z) / 2 := by linarith [Real.log_neg hz0 hz1]
  have h1 := pressure_field_sub_le K _ hh
  have h2 := isoPressure_le_pressure_field K _ hh
  constructor <;> linarith

/-- **Tail of the Mayer series.** For `K ≥ 0` and `0 < z < 1`,
`|Σ_{n ≥ 1} b_n zⁿ - Σ_{n=1}^{N} b_n zⁿ| ≤ z^{N+1} / ((N+1)(1 - z))`. -/
theorem boundarySeries_mayerSeries_tail (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (z : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    |∑' n : ℕ, mayerCoeff (n + 1) K * z ^ (n + 1) -
        ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * z ^ n| ≤
      z ^ (N + 1) / ((N + 1) * (1 - z)) := by
  set f : ℕ → ℝ := fun n ↦ mayerCoeff (n + 1) K * z ^ (n + 1) with hf
  have hfs : Summable f := (boundarySeries_hasSum_mayerSeries K hK z hz0 hz1).summable
  have hS : ∑ i ∈ Finset.range N, f i = ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * z ^ n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf, add_comm 1 i]
  have hsplit := hfs.sum_add_tsum_nat_add N
  have h1z : 0 < 1 - z := by linarith
  have hg : HasSum (fun i : ℕ ↦ (1 / ((N : ℝ) + 1) * z ^ (N + 1)) * z ^ i)
      ((1 / ((N : ℝ) + 1) * z ^ (N + 1)) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz0.le hz1).mul_left _
  have hle := tsum_of_norm_bounded (f := fun i ↦ f (i + N)) hg fun i ↦ by
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz0 _)]
    have h1 : |mayerCoeff (i + N + 1) K| ≤ 1 / ((N : ℝ) + 1) :=
      (abs_mayerCoeff_le K hK _ (by omega)).trans (by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    calc |mayerCoeff (i + N + 1) K| * z ^ (i + N + 1)
        ≤ 1 / ((N : ℝ) + 1) * z ^ (i + N + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / ((N : ℝ) + 1) * z ^ (N + 1) * z ^ i := by ring
  rw [Real.norm_eq_abs] at hle
  rw [← hsplit, hS, add_sub_cancel_left]
  refine hle.trans (le_of_eq ?_)
  field_simp

set_option linter.unusedVariables false in
/-- **CP1, finite enclosure.** For `K ≥ 0`, `N ≥ 1` and `0 < z < 1`, with
`P_N = Σ_{n=1}^{N} b_n(K) zⁿ`, `R_N = z^{N+1} / ((N+1)(1 - z))` and `H(z) = -(1/2) log z`:
`3K + P_N - R_N ≤ ψ(K) ≤ 3K + P_N + R_N + H(z)`. (The hypothesis `1 ≤ N` of the source
statement is not needed: for `N = 0` the sum is empty.) -/
theorem pressure_certificate_bounds (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) (z : ℝ)
    (hz0 : 0 < z) (hz1 : z < 1) :
    3 * K + ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * z ^ n -
        z ^ (N + 1) / ((N + 1) * (1 - z)) ≤ isoPressure K ∧
      isoPressure K ≤ 3 * K + ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * z ^ n +
        z ^ (N + 1) / ((N + 1) * (1 - z)) + -(1 / 2) * Real.log z := by
  have hb := boundarySeries_mayerSeries_bounds K hK z hz0 hz1
  have ht := abs_le.1 (boundarySeries_mayerSeries_tail K hK N z hz0 hz1)
  constructor <;> linarith [hb.1, hb.2, ht.1, ht.2]

/-- **CP1, midpoint form.** The midpoint `3K + P_N + H(z)/2` of the enclosure has absolute
error at most `R_N + H(z)/2`, uniformly in `K ≥ 0`; here `H(z)/2 = -(1/4) log z`. -/
theorem pressure_certificate_midpoint (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) (z : ℝ)
    (hz0 : 0 < z) (hz1 : z < 1) :
    |isoPressure K -
        (3 * K + ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * z ^ n + -(1 / 4) * Real.log z)| ≤
      z ^ (N + 1) / ((N + 1) * (1 - z)) + -(1 / 4) * Real.log z := by
  have h := pressure_certificate_bounds K hK N hN z hz0 hz1
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **CP2, Abel limit.** For `K ≥ 0`, `ψ(K) = 3K + lim_{z ↑ 1} Σ_{n ≥ 1} b_n(K) zⁿ`. -/
theorem tendsto_mayerSeries_abel (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun z : ℝ ↦ ∑' n : ℕ, mayerCoeff (n + 1) K * z ^ (n + 1)) (𝓝[<] 1)
      (𝓝 (isoPressure K - 3 * K)) := by
  have hlog : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev : ∀ᶠ z in 𝓝[<] (1 : ℝ), 0 < z ∧ z < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun z hz ↦ hz
  have hlow : Tendsto (fun z : ℝ ↦ isoPressure K - 3 * K - -(1 / 2) * Real.log z) (𝓝[<] 1)
      (𝓝 (isoPressure K - 3 * K)) := by
    have h := (tendsto_const_nhds (x := isoPressure K - 3 * K)).sub
      (hlog.const_mul (-(1 / 2)))
    rw [mul_zero, sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with z hz
    linarith [(boundarySeries_mayerSeries_bounds K hK z hz.1 hz.2).2]
  · filter_upwards [hev] with z hz
    linarith [(boundarySeries_mayerSeries_bounds K hK z hz.1 hz.2).1]

end Ising3D
