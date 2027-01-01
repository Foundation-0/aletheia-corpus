import Ising.Shared.Pressure.BoundarySeries.TaperKernel
import Ising.Shared.Pressure.BoundarySeries.Limit

/-!
# Boundary series: the centered linear taper

For `m ≥ 2` let `T_m = Σ_{n=1}^{m-1} (1 - n/m) b_n(K)` be the linearly tapered partial sum of
the high-field series at the boundary point, and `T̂_m = T_m + 1/(2m)` its centered version.
Then, uniformly in `K ≥ 0` (theorem BS, centered taper, of the constructive pressure handoff of
2026-11-29),

`|ψ(K) - 3K - T̂_m| ≤ 2/m + 2/(m + 1/2) < 4/m`, and `|ψ(K) - 3K - T_m| < 9/(2m)`.

The statements are written with `m = N + 1`, `N ≥ 1`, so that exactly the first `N` Mayer
coefficients enter.

Proof: in finite volume `log Ξ_Λ(1) - Σ_n (1 - n/m) [zⁿ] log Ξ_Λ - |Λ|/(2m)` is the sum of the
taper kernel `K_m` over the zeros; `|K_m|` is dominated by a function of the chord `‖1 - c‖`
that is decreasing (`log (1/(m x)) + 2` for `x ≤ 1/m`, `1/((m² - 1/4) x²)` beyond), and the
decreasing-kernel domination lemma bounds the sum by `|Λ|` times its integral over `[0, 1]`,
which is `3/m + (m - 1)/(m² - 1/4) ≤ 2/m + 2/(m + 1/2)`.
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- The decreasing majorant of the taper kernel in the chord variable `x`, with `m = N + 1`:
`log (1 / (m x)) + 2` for `x ≤ 1/m` and `1 / ((m² - 1/4) x²)` for `x > 1/m`. -/
noncomputable def boundarySeriesTaperMajorant (N : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / ((N : ℝ) + 1) then Real.log (1 / (((N : ℝ) + 1) * x)) + 2
  else 1 / ((((N : ℝ) + 1) ^ 2 - 1 / 4) * x ^ 2)

/-- The taper kernel is dominated by the majorant evaluated at the chord `‖1 - z‖`. -/
theorem boundarySeries_abs_taperKernel_le_majorant {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    |boundarySeriesTaperKernel N z| ≤ boundarySeriesTaperMajorant N ‖1 - z‖ := by
  unfold boundarySeriesTaperMajorant
  split_ifs with h
  · exact boundarySeries_abs_taperKernel_le_near hz hz1 N hN h
  · exact boundarySeries_abs_taperKernel_le_far hz hz1 N

/-- The majorant is decreasing on `(0, ∞)` (at `x = 1/m` it drops from `2` to at most
`m² / (m² - 1/4) ≤ 4/3`). -/
theorem boundarySeries_taperMajorant_antitone (N : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    boundarySeriesTaperMajorant N y ≤ boundarySeriesTaperMajorant N x := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set m : ℝ := (N : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hy : 0 < y := hx.trans_le hxy
  have hc : 0 < m ^ 2 - 1 / 4 := by nlinarith
  unfold boundarySeriesTaperMajorant
  rw [← hm]
  by_cases h1 : y ≤ 1 / m
  · have h2 : x ≤ 1 / m := hxy.trans h1
    simp only [h1, h2, ↓reduceIte]
    have hle : 1 / (m * y) ≤ 1 / (m * x) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hxy hm0.le)
    linarith [Real.log_le_log (by positivity) hle]
  · by_cases h2 : x ≤ 1 / m
    · simp only [h1, h2, ↓reduceIte]
      have hmy : 1 < m * y := by
        have := not_le.mp h1
        rwa [div_lt_iff₀ hm0, mul_comm] at this
      have hmx : m * x ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h2 hm0.le
        rwa [mul_one_div, div_self hm0.ne'] at this
      have h3 : 1 / ((m ^ 2 - 1 / 4) * y ^ 2) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : 3 / 4 * m ^ 2 ≤ m ^ 2 - 1 / 4 := by nlinarith
        have h6 : 1 < (m * y) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg y)]
      have h4 : 0 ≤ Real.log (1 / (m * x)) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
      linarith
    · simp only [h1, h2, ↓reduceIte]
      have hx2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx2 hc.le)

/-- The majorant is integrable on `[0, 1]` with
`∫₀¹ = 3/m + (m - 1)/(m² - 1/4)`, `m = N + 1`. -/
theorem boundarySeries_taperMajorant_integral (N : ℕ) :
    IntervalIntegrable (boundarySeriesTaperMajorant N) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, boundarySeriesTaperMajorant N x =
        3 / ((N : ℝ) + 1) + N / (((N : ℝ) + 1) ^ 2 - 1 / 4) := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set m : ℝ := (N : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hc : 0 < m ^ 2 - 1 / 4 := by nlinarith
  have hδ0 : 0 < 1 / m := by positivity
  have hδ1 : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1
  -- the near piece
  have hnear : Set.EqOn (fun x : ℝ ↦ (2 - Real.log m) - Real.log x)
      (boundarySeriesTaperMajorant N) (Set.uIoc 0 (1 / m)) := by
    intro x hx
    rw [Set.uIoc_of_le hδ0.le] at hx
    simp only [boundarySeriesTaperMajorant, ← hm, hx.2, ↓reduceIte]
    rw [one_div, Real.log_inv, Real.log_mul hm0.ne' hx.1.ne']
    ring
  have hI1 : IntervalIntegrable (fun x : ℝ ↦ (2 - Real.log m) - Real.log x) volume 0 (1 / m) :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  have hint1 : ∫ x in (0 : ℝ)..1 / m, boundarySeriesTaperMajorant N x = 3 / m := by
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall hnear),
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log]
    simp only [sub_zero, smul_eq_mul, zero_mul, add_zero, one_div, Real.log_inv]
    ring
  -- the far piece
  have hfar : Set.EqOn (fun x : ℝ ↦ 1 / ((m ^ 2 - 1 / 4) * x ^ 2))
      (boundarySeriesTaperMajorant N) (Set.uIoc (1 / m) 1) := by
    intro x hx
    rw [Set.uIoc_of_le hδ1] at hx
    simp only [boundarySeriesTaperMajorant, ← hm, not_le.mpr hx.1, ↓reduceIte]
  have hd : ∀ x ∈ Set.uIcc (1 / m) 1, HasDerivAt (fun x : ℝ ↦ -((m ^ 2 - 1 / 4) * x)⁻¹)
      (1 / ((m ^ 2 - 1 / 4) * x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hδ1] at hx
    have hx0 : x ≠ 0 := (hδ0.trans_le hx.1).ne'
    have hc0 := hc.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (m ^ 2 - 1 / 4) * x) ((m ^ 2 - 1 / 4) * 1) x :=
      (hasDerivAt_id' x).const_mul _
    have h2 := (h1.fun_inv (mul_ne_zero hc0 hx0)).neg
    convert h2 using 1
    field_simp
  have hI2 : IntervalIntegrable (fun x : ℝ ↦ 1 / ((m ^ 2 - 1 / 4) * x ^ 2)) volume (1 / m) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : Continuous fun x : ℝ ↦ (m ^ 2 - 1 / 4) * x ^ 2 := by fun_prop
    refine continuousOn_const.div h1.continuousOn fun x hx ↦ ?_
    rw [Set.uIcc_of_le hδ1] at hx
    have hx0 : 0 < x := hδ0.trans_le hx.1
    exact (mul_pos hc (pow_pos hx0 2)).ne'
  have hint2 : ∫ x in (1 / m)..1, boundarySeriesTaperMajorant N x = N / (m ^ 2 - 1 / 4) := by
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall hfar),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI2]
    have hN : (N : ℝ) = m - 1 := by rw [hm]; ring
    have hc0 := hc.ne'
    rw [hN]
    field_simp
    ring
  have hJ1 := hI1.congr hnear
  have hJ2 := hI2.congr hfar
  refine ⟨hJ1.trans hJ2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hJ1 hJ2, hint1, hint2]

/-- `3/m + (m - 1)/(m² - 1/4) ≤ 2/m + 2/(m + 1/2)` for `m = N + 1`. -/
theorem boundarySeries_taper_const_le (N : ℕ) :
    3 / ((N : ℝ) + 1) + N / (((N : ℝ) + 1) ^ 2 - 1 / 4) ≤
      2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2) := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hc : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 - 1 / 4 := by nlinarith
  have h3 : (0 : ℝ) < (N : ℝ) + 3 / 2 := by linarith
  have e1 : 2 / ((N : ℝ) + 3 / 2) = (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2 - 1 / 4) := by
    rw [div_eq_div_iff h3.ne' hc.ne']
    ring
  have e2 : 1 / ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2 - 1 / 4) := by
    rw [div_le_div_iff₀ hm0 hc]
    nlinarith
  have e3 : 3 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
  have e4 : (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2 - 1 / 4) =
      ((N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2 - 1 / 4) + N / (((N : ℝ) + 1) ^ 2 - 1 / 4) := by
    ring
  rw [e1, e3, e4]
  linarith

/-- **Centered taper in finite volume.** For a nonempty region `Λ`, `K ≥ 0` and
`m = N + 1 ≥ 2`:
`|log Ξ_Λ(1) - Σ_{n=1}^{m-1} (1 - n/m) [zⁿ] log Ξ_Λ - |Λ|/(2m)| ≤ |Λ| (2/m + 2/(m + 1/2))`. -/
theorem boundarySeries_taper_finite_volume (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : ℝ)
    (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((latticeGasPoly Λ K).eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * gasLogCoeff Λ K (n + 1) -
        Λ.card * (1 / (2 * ((N : ℝ) + 1)))| ≤
      Λ.card * (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2)) := by
  obtain ⟨v, c, hv, hc, hfac⟩ := boundarySeries_exists_roots Λ K hK
  subst hv
  have : Nonempty (Fin Λ.card) := ⟨⟨0, hΛ.card_pos⟩⟩
  have hcard : (Finset.univ : Finset (Fin Λ.card)).card = Λ.card := by simp
  have hc1 : ∀ i, c i ≠ 1 := boundarySeries_roots_ne_one hfac
  have hcount : ∀ t : ℝ, 0 < t →
      (((Finset.univ : Finset (Fin Λ.card)).filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤
        (Finset.univ : Finset (Fin Λ.card)).card * t :=
    boundarySeries_count_le Finset.univ c (fun i _ ↦ hc i) fun ρ h0 h1 ↦ by
      rw [hcard]
      exact boundarySeries_poisson_le hc hfac h0 h1
  obtain ⟨hI, hval⟩ := boundarySeries_taperMajorant_integral N
  have hdom := boundarySeries_sum_le_integral Finset.univ Finset.univ_nonempty
    (fun i ↦ ‖1 - c i‖) (fun i _ ↦ norm_pos_iff.2 (sub_ne_zero.2 (hc1 i).symm)) hcount
    (boundarySeriesTaperMajorant N) (boundarySeries_taperMajorant_antitone N) hI
  rw [hcard, hval] at hdom
  have hsum : ∑ i, boundarySeriesTaperKernel N (c i) =
      Real.log ((latticeGasPoly Λ K).eval 1) -
        ∑ n ∈ Finset.range N,
          (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * gasLogCoeff Λ K (n + 1) -
        Λ.card * (1 / (2 * ((N : ℝ) + 1))) := by
    simp only [boundarySeriesTaperKernel]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← boundarySeries_log_eval_one hfac,
      Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [boundarySeries_gasLogCoeff_eq hfac (n + 1) (by omega), ← Finset.mul_sum,
      ← Finset.sum_div]
    push_cast
    ring
  rw [← hsum]
  calc |∑ i, boundarySeriesTaperKernel N (c i)|
      ≤ ∑ i, |boundarySeriesTaperKernel N (c i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, boundarySeriesTaperMajorant N ‖1 - c i‖ := Finset.sum_le_sum fun i _ ↦
        boundarySeries_abs_taperKernel_le_majorant (hc i) (hc1 i) N hN
    _ ≤ Λ.card * (3 / ((N : ℝ) + 1) + N / (((N : ℝ) + 1) ^ 2 - 1 / 4)) := hdom
    _ ≤ Λ.card * (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2)) :=
        mul_le_mul_of_nonneg_left (boundarySeries_taper_const_le N) (Nat.cast_nonneg _)

/-- **Centered linear taper, sharp form.** For `K ≥ 0` and `m = N + 1 ≥ 2`, the centered taper
`T̂_m = Σ_{n=1}^{m-1} (1 - n/m) b_n(K) + 1/(2m)` of the boundary series satisfies
`|ψ(K) - 3K - T̂_m| ≤ 2/m + 2/(m + 1/2)`. -/
theorem mayerCoeff_taper_error_sharp (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |isoPressure K - 3 * K -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * mayerCoeff n K + 1 / (2 * (N + 1)))| ≤
      2 / (N + 1) + 2 / (N + 3 / 2) := by
  have h := boundarySeries_limit_le K hK (fun n ↦ 1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) N
    (1 / (2 * ((N : ℝ) + 1))) (2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 3 / 2))
    (fun Λ hΛ ↦ boundarySeries_taper_finite_volume Λ hΛ K hK N hN)
  rw [boundarySeries_sum_Icc_eq_sum_range, ← sub_sub]
  push_cast
  exact h

/-- **Centered linear taper.** For `K ≥ 0` and `N ≥ 1`, with `m = N + 1`: the centered linear
taper `Σ_{n=1}^{N} (1 - n/m) b_n(K) + 1/(2m)` of the first `N` Mayer coefficients approximates
`ψ(K) - 3K` with error `< 4/m = 4/(N + 1)`, uniformly in `K`. -/
theorem mayerCoeff_taper_error (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |isoPressure K - 3 * K -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * mayerCoeff n K + 1 / (2 * (N + 1)))| <
      4 / (N + 1) := by
  refine lt_of_le_of_lt (mayerCoeff_taper_error_sharp K hK N hN) ?_
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (2 : ℝ) / (N + 3 / 2) < 2 / (N + 1) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  have h2 : (4 : ℝ) / (N + 1) = 2 / (N + 1) + 2 / (N + 1) := by ring
  linarith

/-- **Uncentered linear taper.** For `K ≥ 0` and `N ≥ 1`, with `m = N + 1`:
`|ψ(K) - 3K - Σ_{n=1}^{N} (1 - n/m) b_n(K)| < 9/(2m)`. -/
theorem mayerCoeff_taper_uncentered_error (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |isoPressure K - 3 * K -
        ∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) * mayerCoeff n K| <
      9 / (2 * (N + 1)) := by
  have h := abs_lt.1 (mayerCoeff_taper_error K hK N hN)
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : (0 : ℝ) < 1 / (2 * (N + 1)) := by positivity
  have h2 : (9 : ℝ) / (2 * (N + 1)) = 4 / (N + 1) + 1 / (2 * (N + 1)) := by
    field_simp
    ring
  rw [abs_lt, h2]
  constructor <;> linarith [h.1, h.2]

end Ising3D
