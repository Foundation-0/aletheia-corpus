import Ising.Shared.HighField.LatticeGas.MayerLimit
import Ising.Shared.Lattice.Graphs.FieldMonotone

/-!
# Lee–Yang statements C38, C39, C40 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- **C38** (Theorem R9-LY (a)): `|b_n(K)| ≤ 1/n` for all `K ≥ 0` and `n ≥ 1`. -/
theorem abs_mayerCoeff_le (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    |mayerCoeff n K| ≤ 1 / n := by
  exact abs_mayerCoeff_le_one_div K hK n hn

/-- **C39** (Theorem R9-LY (b)): for `h > 0`, `P(K, h) - h ≤ ψ(K) ≤ P(K, h)`. -/
theorem fieldPressureSeries_bounds (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    fieldPressureSeries K h - h ≤ isoPressure K ∧ isoPressure K ≤ fieldPressureSeries K h := by
  rw [fieldPressureSeries_eq_pressure K hK h hh]
  exact ⟨pressure_field_sub_le K h hh.le, isoPressure_le_pressure_field K h hh.le⟩

/-- **C40** (Theorem R9-LY (c), certified uniform error): for every `N ≥ 2` and `K ≥ 0`,
`|ψ(K) - 3K - S_N(K)| ≤ log N/(2N) + 1/((N+1) log N)`, where
`S_N = h_N + Σ_{n ≤ N} b_n e^{-2 h_N n}` and `h_N = log N/(2N)`. -/
theorem leeYang_uniform_error (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 2 ≤ N) :
    |isoPressure K - 3 * K -
        (Real.log N / (2 * N) + ∑ n ∈ Finset.Icc 1 N,
          mayerCoeff n K * Real.exp (-2 * (Real.log N / (2 * N)) * n))| ≤
      Real.log N / (2 * N) + 1 / ((N + 1) * Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  set L : ℝ := Real.log N with hLdef
  set h : ℝ := L / (2 * N) with hhdef
  have hh : 0 < h := div_pos hL (by linarith)
  set x : ℝ := Real.exp (-2 * h) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpow : ∀ n : ℕ, Real.exp (-2 * h * n) = x ^ n := by
    intro n
    rw [hxdef, ← Real.exp_natCast_mul]
    ring_nf
  have hb : ∀ m : ℕ, 1 ≤ m → |mayerCoeff m K| ≤ 1 / m := fun m hm ↦
    abs_mayerCoeff_le K hK m hm
  set f : ℕ → ℝ := fun n ↦ mayerCoeff (n + 1) K * Real.exp (-2 * h * ((n : ℝ) + 1))
    with hfdef
  have hf : ∀ n : ℕ, f n = mayerCoeff (n + 1) K * x ^ (n + 1) := by
    intro n
    rw [hfdef, ← hpow]
    push_cast
    ring_nf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ x ^ n)
      (summable_geometric_of_lt_one hx0.le hx1) fun n ↦ ?_
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
    have h1 : |mayerCoeff (n + 1) K| ≤ 1 := (hb (n + 1) (by omega)).trans (by
      rw [div_le_one (by positivity)]
      norm_cast
      omega)
    calc |mayerCoeff (n + 1) K| * x ^ (n + 1) ≤ 1 * x ^ n :=
          mul_le_mul h1 (pow_le_pow_of_le_one hx0.le hx1.le (by omega)) (by positivity)
            zero_le_one
      _ = x ^ n := one_mul _
  have hsplit := hfs.sum_add_tsum_nat_add N
  have hS : ∑ i ∈ Finset.range N, f i =
      ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * Real.exp (-2 * h * n) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfdef, add_comm 1 i]
    push_cast
    ring_nf
  set T : ℝ := ∑' i, f (i + N) with hTdef
  have hP : fieldPressureSeries K h = 3 * K + h +
      (∑ n ∈ Finset.Icc 1 N, mayerCoeff n K * Real.exp (-2 * h * n) + T) := by
    rw [← hS, hsplit]
    rfl
  have hB := fieldPressureSeries_bounds K hK h hh
  rw [hP] at hB
  have hT : |T| ≤ 1 / ((N + 1) * L) := by
    have hg : HasSum (fun i : ℕ ↦ (1 / ((N : ℝ) + 1) * x ^ (N + 1)) * x ^ i)
        ((1 / ((N : ℝ) + 1) * x ^ (N + 1)) * (1 - x)⁻¹) :=
      (hasSum_geometric_of_lt_one hx0.le hx1).mul_left _
    have hle := tsum_of_norm_bounded (f := fun i ↦ f (i + N)) hg fun i ↦ by
      rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
      have h1 : |mayerCoeff (i + N + 1) K| ≤ 1 / ((N : ℝ) + 1) := (hb _ (by omega)).trans (by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      calc |mayerCoeff (i + N + 1) K| * x ^ (i + N + 1)
          ≤ 1 / ((N : ℝ) + 1) * x ^ (i + N + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 / ((N : ℝ) + 1) * x ^ (N + 1) * x ^ i := by ring
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    have hxN : x ^ N = 1 / N := by
      rw [← hpow N, show -2 * h * (N : ℝ) = -L by rw [hhdef]; field_simp, Real.exp_neg,
        hLdef, Real.exp_log hNpos, one_div]
    have hxe : x * Real.exp (2 * h) = 1 := by
      rw [hxdef, ← Real.exp_add]
      simp
    have hx2 : x * (1 + 2 * h) ≤ 1 := by
      rw [← hxe]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * h)]) hx0.le
    have hx3 : x * (N + L) ≤ N := by
      have : 2 * h = L / N := by rw [hhdef]; field_simp
      rw [this] at hx2
      have := mul_le_mul_of_nonneg_left hx2 hNpos.le
      rw [show (N : ℝ) * (x * (1 + L / N)) = x * (N + L) by field_simp] at this
      linarith
    rw [pow_succ, hxN]
    have h1x : 0 < 1 - x := by linarith
    rw [show 1 / ((N : ℝ) + 1) * (1 / N * x) * (1 - x)⁻¹ = x / (((N : ℝ) + 1) * N * (1 - x))
      by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [abs_le] at hT ⊢
  constructor <;> linarith [hB.1, hB.2, hT.1, hT.2]

end Ising3D
