import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCore

/-!
# A discrete Grönwall inequality for the pinned cluster sums

Analytic input of the pinned-cluster bound of `combQL_kp_cluster` (`CombQLKPCluster.lean`).
For nonnegative sequences `u`, `v` with `u₀ = 1` and
`(m + 1) u_{m+1} ≤ Σ_{k ≤ m} (k + 1) v_k u_{m-k}` (the coefficientwise form of
`U' ≤ V' U` for `U = Σ u_n sⁿ`, `V = Σ v_k s^{k+1}`), the partial sums obey
`Σ_{n ≤ N} u_n ≤ exp (Σ_{k < N} v_k)` (`combQL_kpc_gronwall`). Proof: with the truncated
polynomials `U_N`, `V_N`, the function `s ↦ U_N(s) e^{-V_N(s)}` is antitone on `[0, 1]`.
-/

set_option autoImplicit false

namespace Ising3D

/-- **Discrete Grönwall inequality.** If `u, v ≥ 0`, `u₀ = 1` and
`(m + 1) u_{m+1} ≤ Σ_{k ≤ m} (k + 1) v_k u_{m-k}` for every `m`, then
`Σ_{n ≤ N} u_n ≤ exp (Σ_{k < N} v_k)` for every `N`. -/
theorem combQL_kpc_gronwall (u v : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (h0 : u 0 = 1)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * u (m + 1) ≤
      ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * v k * u (m - k))
    (N : ℕ) : ∑ n ∈ Finset.range (N + 1), u n ≤ Real.exp (∑ k ∈ Finset.range N, v k) := by
  set U : ℝ → ℝ := fun s ↦ ∑ n ∈ Finset.range (N + 1), u n * s ^ n with hU
  set V : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range N, v k * s ^ (k + 1) with hV
  set U' : ℝ → ℝ := fun s ↦ ∑ n ∈ Finset.range (N + 1), u n * ((n : ℝ) * s ^ (n - 1)) with hU'
  set V' : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range N, v k * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1))
    with hV'
  have hdU : ∀ s, HasDerivAt U (U' s) s := fun s ↦
    HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n s).const_mul (u n)
  have hdV : ∀ s, HasDerivAt V (V' s) s := fun s ↦
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow (k + 1) s).const_mul (v k)
  set F : ℝ → ℝ := fun s ↦ U s * Real.exp (-V s) with hF
  have hdF : ∀ s, HasDerivAt F (U' s * Real.exp (-V s) + U s * (Real.exp (-V s) * -V' s)) s :=
    fun s ↦ (hdU s).mul ((hdV s).neg.exp)
  have hkey : ∀ s, 0 < s → s * U' s ≤ s * (V' s * U s) := by
    intro s hs
    have h1 : s * U' s = ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1) * s ^ (m + 1) := by
      rw [hU', Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
    have h2 : ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1) * s ^ (m + 1) ≤
        s * ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1),
          (((k : ℝ) + 1) * v k * s ^ k) * (u (m - k) * s ^ (m - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.mul_sum]
      calc ((m : ℝ) + 1) * u (m + 1) * s ^ (m + 1) ≤
            (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * v k * u (m - k)) * s ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (hrec m) (pow_nonneg hs.le _)
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hp : s ^ (m + 1) = s * (s ^ k * s ^ (m - k)) := by
            rw [← pow_add, Nat.add_sub_cancel' hkm, pow_succ]
            ring
          rw [hp]
          ring
    have h3 : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1),
          (((k : ℝ) + 1) * v k * s ^ k) * (u (m - k) * s ^ (m - k)) ≤ V' s * U s := by
      rw [Finset.sum_range_diag_flip N (fun k j ↦ (((k : ℝ) + 1) * v k * s ^ k) *
        (u j * s ^ j)), hV', hU, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hfac : v k * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1)) = ((k : ℝ) + 1) * v k * s ^ k := by
        rw [Nat.add_sub_cancel]
        push_cast
        ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) fun j _ _ ↦ ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hv k)) (pow_nonneg hs.le _))
        (mul_nonneg (hu j) (pow_nonneg hs.le _))
    rw [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hs.le)
  have hanti : AntitoneOn F (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hdF s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdF s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hdF s).deriv]
    have h := hkey s hs.1
    have hle : U' s ≤ V' s * U s := le_of_mul_le_mul_left h hs.1
    have he := Real.exp_pos (-V s)
    nlinarith
  have hF1 := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  have hF0 : F 0 = 1 := by
    simp only [hF, hU, hV]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by simp]
    simp [h0]
  have hU1 : U 1 = ∑ n ∈ Finset.range (N + 1), u n := by simp [hU]
  have hV1 : V 1 = ∑ k ∈ Finset.range N, v k := by simp [hV]
  rw [hF0] at hF1
  simp only [hF, hU1, hV1] at hF1
  have he := Real.exp_pos (∑ k ∈ Finset.range N, v k)
  calc ∑ n ∈ Finset.range (N + 1), u n =
        (∑ n ∈ Finset.range (N + 1), u n) * Real.exp (-∑ k ∈ Finset.range N, v k) *
          Real.exp (∑ k ∈ Finset.range N, v k) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (∑ k ∈ Finset.range N, v k) := mul_le_mul_of_nonneg_right hF1 he.le
    _ = _ := one_mul _

end Ising3D
