import Ising.Shared.Pressure.ZeroField.Cycles

/-!
# Zero-field reductions, stage Z6: the loop/thermal bridge (LOOP-THERMAL-BRIDGE-v1)

* `zeroField_loop_bridge`: on the torus of side `L ≥ 3`, the nearest-neighbour correlation is
  `c = t + (1 - t²) ω / t` with `t = tanh K` and `ω = t W'(t) / (3N W(t))` the bond occupation
  density of the even-subgraph law.

Auxiliary statements: `zeroField_loop_eval` (the cycle polynomial evaluates to the enumerator),
`zeroField_loop_W_pos_of_nonneg` and `zeroField_loop_W_pos` (positivity of the enumerator),
`zeroField_loop_hasDerivAt_tanh` (`tanh' = 1 - tanh²`), `zeroField_loop_log_eq` (the pressure
written through the cycle polynomial).
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-- The cycle polynomial evaluates to the cycle enumerator: `W_poly(t) = W(t)`. -/
theorem zeroField_loop_eval (L : ℕ) [NeZero L] (t : ℝ) :
    (zeroField_Wpoly L).eval t = zeroField_W L t := by
  simp [zeroField_Wpoly, zeroField_W, Polynomial.eval_finsetSum]

/-- The cycle enumerator is positive on `t ≥ 0`: all terms are nonnegative and the zero cycle
contributes `t⁰ = 1`. -/
theorem zeroField_loop_W_pos_of_nonneg (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    0 < zeroField_W L t := by
  unfold zeroField_W
  refine Finset.sum_pos' (fun c _ ↦ pow_nonneg ht _) ⟨0, ?_, ?_⟩
  · simp
  · simp [zeroField_wt]

/-- The cycle enumerator is positive at `tanh K` for every real `K` (from (ZF1) and `Z_L > 0`). -/
theorem zeroField_loop_W_pos (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    0 < (zeroField_Wpoly L).eval (Real.tanh K) := by
  rw [zeroField_loop_eval]
  have hZ := zeroField_torusZ_pos L K
  rw [zeroField_torusZ_eq_W L hL K] at hZ
  have hc : 0 < (2 : ℝ) ^ (L ^ 3) * Real.cosh K ^ (3 * L ^ 3) :=
    mul_pos (by positivity) (pow_pos (Real.cosh_pos K) _)
  exact (pos_iff_pos_of_mul_pos hZ).1 hc

/-- The hyperbolic tangent has derivative `1 - tanh²`. -/
theorem zeroField_loop_hasDerivAt_tanh (K : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh K ^ 2) K := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have h := (Real.hasDerivAt_sinh K).div (Real.hasDerivAt_cosh K) hc
  have he : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have hv : 1 - Real.tanh K ^ 2 =
      (Real.cosh K * Real.cosh K - Real.sinh K * Real.sinh K) / Real.cosh K ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hv, he]
  exact h

/-- The log-partition density written through the cycle polynomial:
`log Z_L / N = (N log 2 + 3N log cosh K + log W(tanh K)) / N`. -/
theorem zeroField_loop_log_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    Real.log (zeroField_torusZ L K) / ((L : ℝ) ^ 3) =
      ((L : ℝ) ^ 3 * Real.log 2 + 3 * (L : ℝ) ^ 3 * Real.log (Real.cosh K) +
        Real.log ((zeroField_Wpoly L).eval (Real.tanh K))) / ((L : ℝ) ^ 3) := by
  have hW := zeroField_loop_W_pos L hL K
  rw [zeroField_torusZ_eq_W L hL K, ← zeroField_loop_eval,
    Real.log_mul (mul_pos (by positivity) (pow_pos (Real.cosh_pos K) _)).ne' hW.ne',
    Real.log_mul (by positivity) (pow_pos (Real.cosh_pos K) _).ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **(LOOP-THERMAL-BRIDGE (3))** `c_G = t + (1 - t²) ω/t` with `ω = t W'(t)/(3N W(t))`,
`K > 0`. -/
theorem zeroField_loop_bridge (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K : ℝ} (hK : 0 < K) :
    infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) =
      Real.tanh K + (1 - Real.tanh K ^ 2) / Real.tanh K *
        (Real.tanh K * (Polynomial.derivative (zeroField_Wpoly L)).eval (Real.tanh K) /
          (3 * (L : ℝ) ^ 3 * (zeroField_Wpoly L).eval (Real.tanh K))) := by
  have hW := zeroField_loop_W_pos L hL K
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK) hc
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
    positivity
  have h1 : HasDerivAt (fun K ↦ Real.log (Real.cosh K)) (Real.sinh K / Real.cosh K) K :=
    (Real.hasDerivAt_cosh K).log hc.ne'
  have h2 : HasDerivAt (fun K ↦ (zeroField_Wpoly L).eval (Real.tanh K))
      ((Polynomial.derivative (zeroField_Wpoly L)).eval (Real.tanh K) * (1 - Real.tanh K ^ 2)) K :=
    ((zeroField_Wpoly L).hasDerivAt (Real.tanh K)).comp K (zeroField_loop_hasDerivAt_tanh K)
  have h3 := h2.log hW.ne'
  have h4 := ((((hasDerivAt_const K ((L : ℝ) ^ 3 * Real.log 2)).add
    (h1.const_mul (3 * (L : ℝ) ^ 3))).add h3).div_const ((L : ℝ) ^ 3))
  have h5 : HasDerivAt (fun K ↦ Real.log (zeroField_torusZ L K) / ((L : ℝ) ^ 3)) _ K :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun K' ↦ zeroField_loop_log_eq L hL K')
  have h6 := (zeroField_torus_hasDerivAt L hL K).unique h5
  rw [← Real.tanh_eq_sinh_div_cosh] at h6
  have h7 : infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) =
      (0 + 3 * (L : ℝ) ^ 3 * Real.tanh K +
        (Polynomial.derivative (zeroField_Wpoly L)).eval (Real.tanh K) * (1 - Real.tanh K ^ 2) /
          (zeroField_Wpoly L).eval (Real.tanh K)) / (L : ℝ) ^ 3 / 3 := by
    rw [← h6]
    ring
  rw [h7]
  field_simp
  ring

end

end Ising3D
