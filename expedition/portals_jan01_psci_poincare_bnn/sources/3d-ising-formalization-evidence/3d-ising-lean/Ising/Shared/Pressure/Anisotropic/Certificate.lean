import Ising.Shared.Pressure.Anisotropic.Mayer

/-!
# Pressure certificate from finitely many anisotropic Mayer coefficients (stages B7, B8)

The pressure certificate CP-v1 of the constructive pressure handoff of 2026-11-29 for all
coupling triples `K i ≥ 0` (`S = K 0 + K 1 + K 2`, `J_n = anisoBS_mayerCoeff n K`). For `N ≥ 1`
and `0 < z < 1` put

`P_N = Σ_{n=1}^{N} J_n(K) zⁿ`, `R_N = z^{N+1} / ((N+1)(1 - z))`, `H(z) = -(1/2) log z`.

* **B7 / CP1** (`anisoBS_certificate_bounds`): `S + P_N - R_N ≤ Ψ(K, 0) ≤ S + P_N + R_N + H(z)`;
  the midpoint `S + P_N + H(z)/2` has error at most `R_N + H(z)/2`
  (`anisoBS_certificate_midpoint`).
* **B8 / CP2** (`anisoBS_tendsto_abel`): `Ψ(K, 0) = S + lim_{z ↑ 1} Σ_n J_n(K) zⁿ`.

Both follow from the Lee–Yang bound `|J_n| ≤ 1/n` and the field bracket
`Ψ(K, h) - h ≤ Ψ(K, 0) ≤ Ψ(K, h)` at `h = H(z)`, where `e^{-2h} = z`.
-/

open Filter Topology

namespace Ising3D

/-- **Field bracket in the fugacity variable.** For `K i ≥ 0` and `0 < z < 1`,
`S + Σ_{n ≥ 1} J_n zⁿ ≤ Ψ(K, 0) ≤ S + Σ_{n ≥ 1} J_n zⁿ - (1/2) log z`. -/
theorem anisoBS_mayerSeries_bounds (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (z : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    (K 0 + K 1 + K 2) + ∑' n : ℕ, anisoBS_mayerCoeff (n + 1) K * z ^ (n + 1) ≤ pressure K 0 ∧
      pressure K 0 ≤ (K 0 + K 1 + K 2) +
        ∑' n : ℕ, anisoBS_mayerCoeff (n + 1) K * z ^ (n + 1) + -(1 / 2) * Real.log z := by
  rw [(anisoBS_hasSum_mayerSeries K hK z hz0 hz1).tsum_eq]
  have hh : 0 ≤ -(Real.log z) / 2 := by linarith [Real.log_neg hz0 hz1]
  have h1 := anisoBS_pressure_field_sub_le K _ hh
  have h2 := anisoBS_pressure_zero_le_pressure_field K (-(Real.log z) / 2)
  constructor <;> linarith

/-- **Tail of the Mayer series.** For `K i ≥ 0` and `0 < z < 1`,
`|Σ_{n ≥ 1} J_n zⁿ - Σ_{n=1}^{N} J_n zⁿ| ≤ z^{N+1} / ((N+1)(1 - z))`. -/
theorem anisoBS_mayerSeries_tail (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (z : ℝ)
    (hz0 : 0 < z) (hz1 : z < 1) :
    |∑' n : ℕ, anisoBS_mayerCoeff (n + 1) K * z ^ (n + 1) -
        ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K * z ^ n| ≤
      z ^ (N + 1) / ((N + 1) * (1 - z)) := by
  set f : ℕ → ℝ := fun n ↦ anisoBS_mayerCoeff (n + 1) K * z ^ (n + 1) with hf
  have hfs : Summable f := (anisoBS_hasSum_mayerSeries K hK z hz0 hz1).summable
  have hS : ∑ i ∈ Finset.range N, f i =
      ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K * z ^ n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf, add_comm 1 i]
  have hsplit := hfs.sum_add_tsum_nat_add N
  have h1z : 0 < 1 - z := by linarith
  have hg : HasSum (fun i : ℕ ↦ (1 / ((N : ℝ) + 1) * z ^ (N + 1)) * z ^ i)
      ((1 / ((N : ℝ) + 1) * z ^ (N + 1)) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz0.le hz1).mul_left _
  have hle := tsum_of_norm_bounded (f := fun i ↦ f (i + N)) hg fun i ↦ by
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz0 _)]
    have h1 : |anisoBS_mayerCoeff (i + N + 1) K| ≤ 1 / ((N : ℝ) + 1) :=
      (anisoBS_abs_mayerCoeff_le K hK _ (by omega)).trans (by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    calc |anisoBS_mayerCoeff (i + N + 1) K| * z ^ (i + N + 1)
        ≤ 1 / ((N : ℝ) + 1) * z ^ (i + N + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / ((N : ℝ) + 1) * z ^ (N + 1) * z ^ i := by ring
  rw [Real.norm_eq_abs] at hle
  rw [← hsplit, hS, add_sub_cancel_left]
  refine hle.trans (le_of_eq ?_)
  field_simp

set_option linter.unusedVariables false in
/-- **Stage B7 (CP-v1 CP1).** For `N ≥ 1`, `0 < z < 1`, with `P_N = Σ_{n ≤ N} J_n zⁿ`,
`R_N = z^{N+1}/((N+1)(1-z))`, `H(z) = -(1/2) log z`:
`S + P_N - R_N ≤ Ψ(K, 0) ≤ S + P_N + R_N + H(z)`. (The hypothesis `1 ≤ N` of the source
statement is not needed: for `N = 0` the sum is empty.) -/
theorem anisoBS_certificate_bounds (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K * z ^ n -
        z ^ (N + 1) / ((N + 1) * (1 - z)) ≤ pressure K 0 ∧
      pressure K 0 ≤ (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K * z ^ n +
        z ^ (N + 1) / ((N + 1) * (1 - z)) + -(1 / 2) * Real.log z := by
  have hb := anisoBS_mayerSeries_bounds K hK z hz0 hz1
  have ht := abs_le.1 (anisoBS_mayerSeries_tail K hK N z hz0 hz1)
  constructor <;> linarith [hb.1, hb.2, ht.1, ht.2]

/-- **CP1, midpoint form.** The midpoint `S + P_N + H(z)/2` of the enclosure has absolute error
at most `R_N + H(z)/2`, uniformly in `K ≥ 0`; here `H(z)/2 = -(1/4) log z`. -/
theorem anisoBS_certificate_midpoint (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    |pressure K 0 - ((K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K * z ^ n +
        -(1 / 4) * Real.log z)| ≤
      z ^ (N + 1) / ((N + 1) * (1 - z)) + -(1 / 4) * Real.log z := by
  have h := anisoBS_certificate_bounds K hK N hN z hz0 hz1
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **Stage B8 (CP-v1 CP2, Abel form).** `Ψ(K, 0) = S + lim_{z ↑ 1} Σ_n J_n zⁿ`. -/
theorem anisoBS_tendsto_abel (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    Tendsto (fun z : ℝ ↦ (K 0 + K 1 + K 2) + ∑' n : ℕ, anisoBS_mayerCoeff n K * z ^ n)
      (𝓝[<] 1) (𝓝 (pressure K 0)) := by
  have hlog : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev : ∀ᶠ z in 𝓝[<] (1 : ℝ), 0 < z ∧ z < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun z hz ↦ hz
  have hlow : Tendsto (fun z : ℝ ↦ pressure K 0 - -(1 / 2) * Real.log z) (𝓝[<] 1)
      (𝓝 (pressure K 0)) := by
    have h := (tendsto_const_nhds (x := pressure K 0)).sub (hlog.const_mul (-(1 / 2)))
    rw [mul_zero, sub_zero] at h
    exact h
  have hsum : ∀ z : ℝ, 0 < z → z < 1 → ∑' n : ℕ, anisoBS_mayerCoeff n K * z ^ n =
      pressure K (-(Real.log z) / 2) - (K 0 + K 1 + K 2) + Real.log z / 2 := fun z hz0 hz1 ↦
    ((anisoBS_mayerCoeff_spec K hK).2.2.2 z hz0 hz1).tsum_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with z hz
    rw [hsum z hz.1 hz.2]
    linarith [anisoBS_pressure_zero_le_pressure_field K (-(Real.log z) / 2)]
  · filter_upwards [hev] with z hz
    have hh : 0 ≤ -(Real.log z) / 2 := by linarith [Real.log_neg hz.1 hz.2]
    rw [hsum z hz.1 hz.2]
    linarith [anisoBS_pressure_field_sub_le K _ hh]

end Ising3D
