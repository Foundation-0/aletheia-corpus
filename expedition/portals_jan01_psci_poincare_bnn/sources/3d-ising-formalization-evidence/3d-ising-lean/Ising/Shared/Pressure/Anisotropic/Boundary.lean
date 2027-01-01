import Ising.Shared.Pressure.Anisotropic.Mayer

/-!
# The boundary series of the anisotropic lattice (stages B5, B5', B6)

For couplings `K i ≥ 0`, with `S = K 0 + K 1 + K 2` and the anisotropic Mayer coefficients
`J_n(K) = anisoBS_mayerCoeff n K`:

* **B5** `anisoBS_partialSum_error`: `|Ψ(K, 0) - S - Σ_{n=1}^{N} J_n(K)| ≤ (H_N + log 2)/N`;
* **B5'** `anisoBS_tendsto_partialSum`: `Ψ(K, 0) = S + lim_N Σ_{n=1}^{N} J_n(K)` (ordered
  partial sums; the convergence is conditional in general);
* **B6** `anisoBS_taper_error`: the centered linear taper has error `< 4/(N + 1)`
  (sharp form `anisoBS_taper_error_sharp`: `≤ 2/m + 2/(m + 1/2)`, `m = N + 1`).

The finite-volume estimates hold uniformly over nonempty regions (`AnisoBSFinite.lean` applied
to the Lee–Yang polynomial `Ξ_Λ`); they involve finitely many coefficients, so they pass to the
limit over boxes (`anisoBS_limit_le`): `N⁻¹ log Ξ_B(1) → Ψ(K, 0) - S` and
`N⁻¹ [zⁿ] log Ξ_B → J_n(K)`.
-/

open Filter Topology

namespace Ising3D

/-- The normalised logarithm of the anisotropic lattice-gas polynomial at the boundary point
`z = 1` tends to `Ψ(K, 0) - S` along boxes (`Z_B(K, 0) = e^{Σ_b K_b} Ξ_B(1)` and the bond energy
per site tends to `S`). -/
theorem anisoBS_tendsto_log_eval_one (K : Fin 3 → ℝ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        Real.log ((anisoBS_gasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (pressure K 0 - (K 0 + K 1 + K 2))) := by
  have hlim := (tendsto_pressure K 0).sub (anisoBS_tendsto_sum_bonds_box_div K)
  refine hlim.congr fun L ↦ ?_
  have hZ := anisoBS_partitionFn_eq_gasPoly (box L) K 0
  rw [zero_mul, add_zero, mul_zero, Real.exp_zero] at hZ
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' (anisoBS_gasPoly_eval_pos _ K zero_le_one).ne',
    Real.log_exp, add_div]
  ring

/-- **Passage to the thermodynamic limit.** If, uniformly over nonempty regions `Λ`,
`|log Ξ_Λ(1) - Σ_{n < N} w_n [z^{n+1}] log Ξ_Λ - |Λ| a| ≤ |Λ| B`, then
`|Ψ(K, 0) - S - Σ_{n < N} w_n J_{n+1}(K) - a| ≤ B`. -/
theorem anisoBS_limit_le (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (w : ℕ → ℝ) (N : ℕ) (a B : ℝ)
    (h : ∀ Λ : Finset Site, Λ.Nonempty →
      |Real.log ((anisoBS_gasPoly Λ K).eval 1) -
          ∑ n ∈ Finset.range N, w n * anisoBS_gasLogCoeff Λ K (n + 1) - Λ.card * a| ≤
        Λ.card * B) :
    |pressure K 0 - (K 0 + K 1 + K 2) -
        ∑ n ∈ Finset.range N, w n * anisoBS_mayerCoeff (n + 1) K - a| ≤ B := by
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log ((anisoBS_gasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        ∑ n ∈ Finset.range N,
          w n * (anisoBS_gasLogCoeff (box L) K (n + 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - a)
      atTop
      (𝓝 (pressure K 0 - (K 0 + K 1 + K 2) -
        ∑ n ∈ Finset.range N, w n * anisoBS_mayerCoeff (n + 1) K - a)) :=
    ((anisoBS_tendsto_log_eval_one K).sub (tendsto_finsetSum _ fun n _ ↦
      (anisoBS_tendsto_mayerCoeff K hK (n + 1)).const_mul (w n))).sub_const a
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
  have heq : Real.log ((anisoBS_gasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
      ∑ n ∈ Finset.range N,
        w n * (anisoBS_gasLogCoeff (box L) K (n + 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) - a =
      (Real.log ((anisoBS_gasPoly (box L) K).eval 1) -
        ∑ n ∈ Finset.range N, w n * anisoBS_gasLogCoeff (box L) K (n + 1) -
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * a) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    rw [sub_div, sub_div, Finset.sum_div, mul_div_cancel_left₀ _ hvpos.ne']
    simp only [mul_div_assoc]
  rw [heq, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos, mul_comm B]
  exact hh

/-- **Boundary series in finite volume (anisotropic lattice).** For a nonempty region `Λ`,
`K i ≥ 0` and `N = M + 1 ≥ 1`:
`|log Ξ_Λ(1) - Σ_{n=1}^{N} [zⁿ] log Ξ_Λ| ≤ |Λ| (H_N + log 2) / N`. -/
theorem anisoBS_finite_volume (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : Fin 3 → ℝ)
    (hK : ∀ i, 0 ≤ K i) (M : ℕ) :
    |Real.log ((anisoBS_gasPoly Λ K).eval 1) -
        ∑ n ∈ Finset.range (M + 1), anisoBS_gasLogCoeff Λ K (n + 1)| ≤
      Λ.card * (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1)) :=
  anisoBS_poly_boundary_sum (anisoBS_gasPoly_isLeeYangPoly Λ K hK) hΛ.card_pos M

/-- **Centered taper in finite volume (anisotropic lattice).** For a nonempty region `Λ`,
`K i ≥ 0` and `m = N + 1 ≥ 2`:
`|log Ξ_Λ(1) - Σ_{n=1}^{m-1} (1 - n/m) [zⁿ] log Ξ_Λ - |Λ|/(2m)| ≤ |Λ| (2/m + 2/(m + 1/2))`. -/
theorem anisoBS_taper_finite_volume (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : Fin 3 → ℝ)
    (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((anisoBS_gasPoly Λ K).eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * anisoBS_gasLogCoeff Λ K (n + 1) -
        Λ.card * (1 / (2 * ((N : ℝ) + 1)))| ≤
      Λ.card * (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2)) :=
  anisoBS_poly_taper_sum (anisoBS_gasPoly_isLeeYangPoly Λ K hK) hΛ.card_pos N hN

/-- **Boundary series for a finite box (anisotropic lattice).** For a box with sides
`L 0, L 1, L 2 ≥ 1` and `N_B = L 0 · L 1 · L 2` sites, `K i ≥ 0` and every `N ≥ 1`,
`| N_B⁻¹ log Ξ_B(1) - Σ_{n=1}^{N} N_B⁻¹ [zⁿ] log Ξ_B | ≤ (H_N + log 2) / N`; the summands are
the finite-volume approximants of the Mayer coefficients `J_n(K)`. -/
theorem anisoBS_box_error (L : Fin 3 → ℕ) (hL : ∀ i, 1 ≤ L i) (K : Fin 3 → ℝ)
    (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((anisoBS_gasPoly (box L) K).eval 1) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        ∑ n ∈ Finset.Icc 1 N,
          anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hv : 1 ≤ L 0 * L 1 * L 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := anisoBS_poly_boundary_error (anisoBS_gasPoly_isLeeYangPoly (box L) K hK)
    (by rw [card_box]; exact hv) N hN
  rwa [card_box] at h

/-- **Stage B5 (BS, anisotropic lattice, error bound).**
`|Ψ(K, 0) - S - Σ_{n=1}^{N} J_n(K)| ≤ (H_N + log 2)/N`, uniformly in `K ≥ 0`. -/
theorem anisoBS_partialSum_error (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N) :
    |pressure K 0 - (K 0 + K 1 + K 2) - ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := anisoBS_limit_le K hK (fun _ ↦ 1) (M + 1) 0
    (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1))
    (fun Λ hΛ ↦ by simpa using anisoBS_finite_volume Λ hΛ K hK M)
  rw [boundarySeries_sum_Icc_eq_sum_range, boundarySeries_sum_Icc_eq_sum_range]
  simpa using h

/-- **Stage B5' (BS, ordinary endpoint convergence).**
`Ψ(K, 0) = S + Σ_{n ≥ 1} J_n(K)` in the sense of ordered partial sums. -/
theorem anisoBS_tendsto_partialSum (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    Tendsto (fun N : ℕ ↦ (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K) atTop
      (𝓝 (pressure K 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    boundarySeries_tendsto_bound
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_sub_comm, ← sub_sub]
  exact anisoBS_partialSum_error K hK N hN

/-- **Centered linear taper, sharp form (anisotropic lattice).** For `K i ≥ 0` and
`m = N + 1 ≥ 2`, the centered taper `T̂_m = Σ_{n=1}^{m-1} (1 - n/m) J_n(K) + 1/(2m)` of the
boundary series satisfies `|Ψ(K, 0) - S - T̂_m| ≤ 2/m + 2/(m + 1/2)`. -/
theorem anisoBS_taper_error_sharp (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N) :
    |pressure K 0 - (K 0 + K 1 + K 2) -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * anisoBS_mayerCoeff n K +
          1 / (2 * (N + 1)))| ≤
      2 / (N + 1) + 2 / (N + 3 / 2) := by
  have h := anisoBS_limit_le K hK (fun n ↦ 1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) N
    (1 / (2 * ((N : ℝ) + 1))) (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2))
    (fun Λ hΛ ↦ anisoBS_taper_finite_volume Λ hΛ K hK N hN)
  rw [boundarySeries_sum_Icc_eq_sum_range, ← sub_sub]
  push_cast
  exact h

/-- **Stage B6 (BS centered taper, anisotropic lattice).** Error `< 4/(N+1)`. -/
theorem anisoBS_taper_error (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ) (hN : 1 ≤ N) :
    |pressure K 0 - (K 0 + K 1 + K 2) -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * anisoBS_mayerCoeff n K +
          1 / (2 * (N + 1)))| < 4 / (N + 1) := by
  refine lt_of_le_of_lt (anisoBS_taper_error_sharp K hK N hN) ?_
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (2 : ℝ) / (N + 3 / 2) < 2 / (N + 1) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  have h2 : (4 : ℝ) / (N + 1) = 2 / (N + 1) + 2 / (N + 1) := by ring
  linarith

/-- **Uncentered linear taper (anisotropic lattice).** For `K i ≥ 0` and `N ≥ 1`, with
`m = N + 1`: `|Ψ(K, 0) - S - Σ_{n=1}^{N} (1 - n/m) J_n(K)| < 9/(2m)`. -/
theorem anisoBS_taper_uncentered_error (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) (N : ℕ)
    (hN : 1 ≤ N) :
    |pressure K 0 - (K 0 + K 1 + K 2) -
        ∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * anisoBS_mayerCoeff n K| <
      9 / (2 * (N + 1)) := by
  have h := abs_lt.1 (anisoBS_taper_error K hK N hN)
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : (0 : ℝ) < 1 / (2 * (N + 1)) := by positivity
  have h2 : (9 : ℝ) / (2 * (N + 1)) = 4 / (N + 1) + 1 / (2 * (N + 1)) := by
    field_simp
    ring
  rw [abs_lt, h2]
  constructor <;> linarith [h.1, h.2]

end Ising3D
