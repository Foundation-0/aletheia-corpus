import Ising.Shared.HighField.Operator.LimitPrim
import Ising.Shared.HighField.Operator.FixedPoint
import Ising.Shared.HighField.Operator.Torus

/-!
# AOO construction, stage S9: convergence of the iterates and of the scalars

With the periodisation `P_L` and the comparison at local interactions:

* `aooLimit_comm_le`: for every `u` in the ball of radius `1/4`,
  `‖R_L(P_L u) - P_L(R u)‖_L → 0` and `c_L(P_L u) → c(u)` as `L → ∞` (approximate `u` by its
  truncations, which are local, and use the `L`-uniform Lipschitz bounds of `R_L`, `c_L`, `R`,
  `c` together with `‖P_L u‖_L ≤ ‖u‖`);
* `aooLimit_iterate_le`: by induction on `k`, `‖R_L^k(0) - P_L(R^k(0))‖_L → 0`;
* `aooLimit_aooCL_iterate_le`: `c_L(R_L^k(0)) → c(R^k(0))` for each fixed `k`;
* `aooLimit_aooCL_tendsto`: `c_L(U_{*,L}) → c(u_*)`, by the `L`-uniform iteration errors
  `2^{-(k+1)}` of both fixed points, for every complex activity `|z| ≤ 1/32`.
-/

open Filter Topology

namespace Ising3D

variable {w : ℝ} {z : ℂ}

/-- The triangle inequality for `‖·‖_L` along a chain of three differences. -/
theorem aooLimit_aooNormL_chain_le {L : ℕ} [NeZero L] (a b c d : Finset (AooTL L) → ℂ) :
    aooNormL L (a - d) ≤ aooNormL L (a - b) + aooNormL L (b - c) + aooNormL L (c - d) := by
  have h : a - d = (a - b) + (b - c) + (c - d) := by abel
  rw [h]
  exact (aooNormL_add_le L _ _).trans (add_le_add_left (aooNormL_add_le L _ _) _)

/-- **Commutation with the periodisation, asymptotically.** For `u` in the ball of radius
`1/4` and `ε > 0`, for all large `L`: `‖R_L(P_L u) - P_L(R u)‖_L ≤ ε` and
`|c_L(P_L u) - c(u)| ≤ ε`. -/
theorem aooLimit_comm_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      aooNormL L (aooRL L w z (aooLimitPer L u) - aooLimitPer L (aooR w z u)) ≤ ε ∧
        ‖aooCL L w z (aooLimitPer L u) - aooC w z u‖ ≤ ε := by
  obtain ⟨D, hD⟩ := ((tendsto_norm_sub_aooLimitTrunc u).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 21 / 43) (by norm_num)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  refine ⟨(1 + j) * D + 1, fun L _ hL ↦ ?_⟩
  have hL' : (1 + j) * D < L := by omega
  obtain ⟨v, hv⟩ : ∃ v : AooX, v = aooLimitTrunc D u := ⟨_, rfl⟩
  have hvloc : aooLimitLocal D v := hv ▸ aooLimitLocal_aooLimitTrunc D u
  have hv4 : ‖v‖ ≤ 1 / 4 := hv ▸ (norm_aooLimitTrunc_le D u).trans hu
  have huv : ‖u - v‖ < ε / 3 := hv ▸ hD
  have hvu : ‖v - u‖ < ε / 3 := by rwa [norm_sub_rev]
  have hρ0 : (0 : ℝ) ≤ (21 / 43 : ℝ) ^ j := by positivity
  have hv0 := norm_nonneg v
  have hρv : (21 / 43 : ℝ) ^ j * ‖v‖ ≤ ε / 12 := by nlinarith
  -- admissibility and norms of the periodisations
  have hPu := aooTorusInv_aooLimitPer L u
  have hPv := aooTorusInv_aooLimitPer L v
  have hPun : aooNormL L (aooLimitPer L u) ≤ 1 / 4 := (aooNormL_aooLimitPer_le L u).trans hu
  have hPvn : aooNormL L (aooLimitPer L v) ≤ 1 / 4 := (aooNormL_aooLimitPer_le L v).trans hv4
  have hPuv : aooNormL L (aooLimitPer L u - aooLimitPer L v) ≤ ‖u - v‖ := by
    rw [← aooLimitPer_sub]
    exact aooNormL_aooLimitPer_le L _
  constructor
  · have t1 := aooNormL_aooRL_sub_le (L := L) hw0 hw1 hz hPu hPun hPv hPvn
    have t2 := aooLimit_aooRL_aooLimitPer_le hw0 hw1 hz hvloc hv4 j hL'
    have t3 : aooNormL L (aooLimitPer L (aooR w z v) - aooLimitPer L (aooR w z u)) ≤
        1 / 2 * ‖v - u‖ := by
      rw [← aooLimitPer_sub]
      exact (aooNormL_aooLimitPer_le L _).trans (aooR_lipschitz hw0 hw1 hz hv4 hu)
    have h := aooLimit_aooNormL_chain_le (aooRL L w z (aooLimitPer L u))
      (aooRL L w z (aooLimitPer L v)) (aooLimitPer L (aooR w z v))
      (aooLimitPer L (aooR w z u))
    linarith
  · have t1 := norm_aooCL_sub_le (L := L) hw0 hw1 hz hPu hPun hPv hPvn
    have t2 := aooLimit_aooCL_aooLimitPer_le hw0 hw1 hz hvloc hv4 j hL'
    have t3 := aooC_lipschitz hw0 hw1 hz hv4 hu
    have h : aooCL L w z (aooLimitPer L u) - aooC w z u =
        (aooCL L w z (aooLimitPer L u) - aooCL L w z (aooLimitPer L v)) +
          (aooCL L w z (aooLimitPer L v) - aooC w z v) + (aooC w z v - aooC w z u) := by
      ring
    rw [h]
    refine (norm_add₃_le).trans ?_
    linarith

/-- **The iterates of the torus are close to the periodised iterates.** For each `k` and
`ε > 0`, for all large `L`: `‖R_L^k(0) - P_L(R^k(0))‖_L ≤ ε`. -/
theorem aooLimit_iterate_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      aooNormL L ((aooRL L w z)^[k] 0 - aooLimitPer L ((aooR w z)^[k] 0)) ≤ ε := by
  induction k with
  | zero =>
    intro ε hε
    refine ⟨0, fun L _ _ ↦ ?_⟩
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, aooLimitPer_zero, sub_self,
      aooNormL_zero]
    exact hε.le
  | succ k ih =>
    intro ε hε
    obtain ⟨L₁, h₁⟩ := ih ε hε
    obtain ⟨L₂, h₂⟩ := aooLimit_comm_le hw0 hw1 hz (norm_aooR_iterate_le hw0 hw1 hz k)
      (by positivity : (0 : ℝ) < ε / 2)
    refine ⟨max L₁ L₂, fun L _ hL ↦ ?_⟩
    have hk := h₁ L ((le_max_left _ _).trans hL)
    have hc := (h₂ L ((le_max_right _ _).trans hL)).1
    have hPn : aooNormL L (aooLimitPer L ((aooR w z)^[k] 0)) ≤ 1 / 4 :=
      (aooNormL_aooLimitPer_le L _).trans (norm_aooR_iterate_le hw0 hw1 hz k)
    have t1 := aooNormL_aooRL_sub_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z k)
      (aooNormL_aooRL_iterate_le hw0 hw1 hz k) (aooTorusInv_aooLimitPer L _) hPn
    have e : (aooRL L w z)^[k + 1] 0 - aooLimitPer L ((aooR w z)^[k + 1] 0) =
        (aooRL L w z ((aooRL L w z)^[k] 0) -
          aooRL L w z (aooLimitPer L ((aooR w z)^[k] 0))) +
        (aooRL L w z (aooLimitPer L ((aooR w z)^[k] 0)) -
          aooLimitPer L (aooR w z ((aooR w z)^[k] 0))) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      abel
    rw [e]
    refine (aooNormL_add_le L _ _).trans ?_
    linarith

/-- **The scalars of the iterates converge.** For each `k` and `ε > 0`, for all large `L`:
`|c_L(R_L^k(0)) - c(R^k(0))| ≤ ε`. -/
theorem aooLimit_aooCL_iterate_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ‖aooCL L w z ((aooRL L w z)^[k] 0) - aooC w z ((aooR w z)^[k] 0)‖ ≤ ε := by
  obtain ⟨L₁, h₁⟩ := aooLimit_iterate_le hw0 hw1 hz k (ε / 2) (by positivity)
  obtain ⟨L₂, h₂⟩ := aooLimit_comm_le hw0 hw1 hz (norm_aooR_iterate_le hw0 hw1 hz k)
    (by positivity : (0 : ℝ) < ε / 2)
  refine ⟨max L₁ L₂, fun L _ hL ↦ ?_⟩
  have hk := h₁ L ((le_max_left _ _).trans hL)
  have hc := (h₂ L ((le_max_right _ _).trans hL)).2
  have hPn : aooNormL L (aooLimitPer L ((aooR w z)^[k] 0)) ≤ 1 / 4 :=
    (aooNormL_aooLimitPer_le L _).trans (norm_aooR_iterate_le hw0 hw1 hz k)
  have t1 := norm_aooCL_sub_le (L := L) hw0 hw1 hz (aooTorusInv_aooRL_iterate w z k)
    (aooNormL_aooRL_iterate_le hw0 hw1 hz k) (aooTorusInv_aooLimitPer L _) hPn
  have e : aooCL L w z ((aooRL L w z)^[k] 0) - aooC w z ((aooR w z)^[k] 0) =
      (aooCL L w z ((aooRL L w z)^[k] 0) -
        aooCL L w z (aooLimitPer L ((aooR w z)^[k] 0))) +
      (aooCL L w z (aooLimitPer L ((aooR w z)^[k] 0)) - aooC w z ((aooR w z)^[k] 0)) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **[S9] Finite-to-infinite passage, complex activities**: for `w ∈ [0, 1]` and
`|z| ≤ 1/32`, `c_L(U_{*,L}) → c(u_*)` as `L → ∞`. -/
theorem aooLimit_aooCL_tendsto (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    Tendsto (fun L : ℕ ↦ aooCL (L + 1) w z (aooUStarL (L + 1) w z)) atTop
      (𝓝 (aooC w z (aooUStar w z))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  obtain ⟨L₀, h₀⟩ := aooLimit_aooCL_iterate_le hw0 hw1 hz k
    (by positivity : (0 : ℝ) < ε / 4)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have h1 := norm_aooCL_iterate_sub_le (L := L + 1) hw0 hw1 hz k
  have h2 := h₀ (L + 1) (by omega)
  have h3 := (aooC_lipschitz hw0 hw1 hz (norm_aooR_iterate_le hw0 hw1 hz k)
    (aooUStar_mem_closed hw0 hw1 hz)).trans (norm_aooR_iterate_sub_aooUStar_le hw0 hw1 hz k)
  have e : aooCL (L + 1) w z (aooUStarL (L + 1) w z) - aooC w z (aooUStar w z) =
      -(aooCL (L + 1) w z ((aooRL (L + 1) w z)^[k] 0) -
          aooCL (L + 1) w z (aooUStarL (L + 1) w z)) +
        (aooCL (L + 1) w z ((aooRL (L + 1) w z)^[k] 0) - aooC w z ((aooR w z)^[k] 0)) +
        (aooC w z ((aooR w z)^[k] 0) - aooC w z (aooUStar w z)) := by
    ring
  rw [dist_eq_norm, e]
  refine lt_of_le_of_lt (norm_add₃_le) ?_
  rw [norm_neg]
  linarith

end Ising3D
