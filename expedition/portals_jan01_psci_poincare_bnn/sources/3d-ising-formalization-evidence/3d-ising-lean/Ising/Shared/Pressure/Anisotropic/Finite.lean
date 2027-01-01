import Ising.Shared.Pressure.Anisotropic.Roots

/-!
# The boundary series of a Lee–Yang polynomial (finite volume)

For a Lee–Yang polynomial `P` of size `v ≥ 1` (`anisoBS_IsLeeYangPoly P v`: constant term `1`,
nonnegative coefficients, palindromic of degree `v`, zero-free in the open unit disc) and every
`N ≥ 1`, with `a_n = [zⁿ] log P`:

* (ordinary sum, `anisoBS_poly_boundary_error`)
  `| v⁻¹ log P(1) - Σ_{n=1}^{N} v⁻¹ a_n | ≤ (H_N + log 2) / N`;
* (centered linear taper, `anisoBS_poly_taper_error`), with `m = N + 1`,
  `| v⁻¹ log P(1) - (Σ_{n=1}^{N} (1 - n/m) v⁻¹ a_n + 1/(2m)) | ≤ 2/m + 2/(m + 1/2)`.

The proofs are those of `BoundarySeriesRoots.lean` and `BoundarySeriesTaper.lean`: the zeros lie
on the unit circle, positivity of the coefficients bounds the averaged Poisson kernel of the
zeros by `1`, hence the chord-counting estimate, and the decreasing-kernel domination lemmas of
`BoundarySeriesDomination.lean` (which are statements about points of the unit circle) apply.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The chord-counting estimate for the inverse zeros of a polynomial with nonnegative
coefficients: at most `v t` of the `v` chords `‖1 - c_i‖` are `≤ t`. -/
theorem anisoBS_poly_count_le {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X))
    (hnn : ∀ k, 0 ≤ P.coeff k) (t : ℝ) (ht : 0 < t) :
    (((Finset.univ : Finset (Fin v)).filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤
      (Finset.univ : Finset (Fin v)).card * t :=
  boundarySeries_count_le Finset.univ c (fun i _ ↦ hc i) (fun ρ h0 h1 ↦ by
    rw [Finset.card_univ, Fintype.card_fin]
    exact anisoBS_poly_poisson_le hc hfac hnn h0 h1) t ht

/-- **Boundary series of a Lee–Yang polynomial.** For a Lee–Yang polynomial `P` of size
`v ≥ 1` and `N = M + 1 ≥ 1`:
`|log P(1) - Σ_{n=1}^{N} [zⁿ] log P| ≤ v (H_N + log 2) / N`. -/
theorem anisoBS_poly_boundary_sum {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    (hv : 1 ≤ v) (M : ℕ) :
    |Real.log (P.eval 1) - ∑ n ∈ Finset.range (M + 1), anisoBS_logCoeff P (n + 1)| ≤
      v * (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1)) := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots hP
  have hpos : 0 < P.eval 1 := anisoBS_poly_eval_pos_of_isLeeYangPoly hP zero_le_one
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  have hcard : (Finset.univ : Finset (Fin v)).card = v := by simp
  have hmain := boundarySeries_abs_sum_le Finset.univ Finset.univ_nonempty c (fun i _ ↦ hc i)
    (fun i _ ↦ anisoBS_poly_roots_ne_one hfac hpos.ne' i)
    (anisoBS_poly_count_le hc hfac hP.2.1) M
  rw [hcard] at hmain
  refine le_of_eq_of_le (congrArg abs ?_) hmain
  rw [Finset.sum_add_distrib, ← anisoBS_poly_log_eval_one hfac hpos, Finset.sum_comm,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [anisoBS_poly_logCoeff_eq hfac (n + 1) (by omega), ← Finset.sum_div]
  push_cast
  ring

/-- **Centered taper of a Lee–Yang polynomial.** For a Lee–Yang polynomial `P` of size `v ≥ 1`
and `m = N + 1 ≥ 2`:
`|log P(1) - Σ_{n=1}^{m-1} (1 - n/m) [zⁿ] log P - v/(2m)| ≤ v (2/m + 2/(m + 1/2))`. -/
theorem anisoBS_poly_taper_sum {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    (hv : 1 ≤ v) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log (P.eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * anisoBS_logCoeff P (n + 1) -
        v * (1 / (2 * ((N : ℝ) + 1)))| ≤
      v * (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2)) := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots hP
  have hpos : 0 < P.eval 1 := anisoBS_poly_eval_pos_of_isLeeYangPoly hP zero_le_one
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  have hcard : (Finset.univ : Finset (Fin v)).card = v := by simp
  have hc1 : ∀ i, c i ≠ 1 := anisoBS_poly_roots_ne_one hfac hpos.ne'
  obtain ⟨hI, hval⟩ := boundarySeries_taperMajorant_integral N
  have hdom := boundarySeries_sum_le_integral Finset.univ Finset.univ_nonempty
    (fun i ↦ ‖1 - c i‖) (fun i _ ↦ norm_pos_iff.2 (sub_ne_zero.2 (hc1 i).symm))
    (anisoBS_poly_count_le hc hfac hP.2.1)
    (boundarySeriesTaperMajorant N) (boundarySeries_taperMajorant_antitone N) hI
  rw [hcard, hval] at hdom
  have hsum : ∑ i, boundarySeriesTaperKernel N (c i) =
      Real.log (P.eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * anisoBS_logCoeff P (n + 1) -
        v * (1 / (2 * ((N : ℝ) + 1))) := by
    simp only [boundarySeriesTaperKernel]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← anisoBS_poly_log_eval_one hfac hpos,
      Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [anisoBS_poly_logCoeff_eq hfac (n + 1) (by omega), ← Finset.mul_sum,
      ← Finset.sum_div]
    push_cast
    ring
  rw [← hsum]
  calc |∑ i, boundarySeriesTaperKernel N (c i)|
      ≤ ∑ i, |boundarySeriesTaperKernel N (c i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, boundarySeriesTaperMajorant N ‖1 - c i‖ := Finset.sum_le_sum fun i _ ↦
        boundarySeries_abs_taperKernel_le_majorant (hc i) (hc1 i) N hN
    _ ≤ v * (3 / ((N : ℝ) + 1) + N / (((N : ℝ) + 1) ^ 2 - 1 / 4)) := hdom
    _ ≤ v * (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2)) :=
        mul_le_mul_of_nonneg_left (boundarySeries_taper_const_le N) (Nat.cast_nonneg _)

/-- **Boundary series of a Lee–Yang polynomial, normalised form.** For a Lee–Yang polynomial
`P` of size `v ≥ 1` and every `N ≥ 1`,
`| v⁻¹ log P(1) - Σ_{n=1}^{N} v⁻¹ [zⁿ] log P | ≤ (H_N + log 2) / N`. -/
theorem anisoBS_poly_boundary_error {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    (hv : 1 ≤ v) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log (P.eval 1) / (v : ℝ) - ∑ n ∈ Finset.Icc 1 N, anisoBS_logCoeff P n / (v : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have h := anisoBS_poly_boundary_sum hP hv M
  rw [boundarySeries_sum_Icc_eq_sum_range, boundarySeries_sum_Icc_eq_sum_range,
    ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos, mul_comm]
  push_cast
  exact h

/-- **Centered taper of a Lee–Yang polynomial, normalised form.** For a Lee–Yang polynomial
`P` of size `v ≥ 1` and every `N ≥ 1`, with `m = N + 1`:
`| v⁻¹ log P(1) - (Σ_{n=1}^{N} (1 - n/m) v⁻¹ [zⁿ] log P + 1/(2m)) | ≤ 2/m + 2/(m + 1/2)`. -/
theorem anisoBS_poly_taper_error {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    (hv : 1 ≤ v) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log (P.eval 1) / (v : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * (anisoBS_logCoeff P n / (v : ℝ)) +
          1 / (2 * (N + 1)))| ≤
      2 / (N + 1) + 2 / (N + 3 / 2) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have h := anisoBS_poly_taper_sum hP hv N hN
  have heq : Real.log (P.eval 1) / (v : ℝ) -
      (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * (anisoBS_logCoeff P n / (v : ℝ)) +
        1 / (2 * (N + 1))) =
      (Real.log (P.eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * anisoBS_logCoeff P (n + 1) -
        v * (1 / (2 * ((N : ℝ) + 1)))) / v := by
    rw [boundarySeries_sum_Icc_eq_sum_range, sub_div, sub_div, Finset.sum_div,
      mul_div_cancel_left₀ _ hvpos.ne', ← sub_sub]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    ring
  rw [heq, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
  exact h.trans_eq (mul_comm _ _)

end Ising3D
