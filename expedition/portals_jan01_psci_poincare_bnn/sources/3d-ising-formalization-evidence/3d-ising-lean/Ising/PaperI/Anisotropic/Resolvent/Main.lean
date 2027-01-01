import Ising.PaperI.Anisotropic.Resolvent.Slope
import Ising.PaperI.Anisotropic.Resolvent.Multi

/-!
# The resolvent argument of Lemma `aniso:rationality`: the strips

Combined manuscript, proof of Lemma `aniso:rationality`, third paragraph: "We next identify
this affine slope with the corresponding coefficient of `Λ_{L,M}` ... the stabilized
longitudinal slope coincides exactly with the corresponding coefficient of `Λ_{L,M}`."

The library proves the lemma by a purely formal route (`combT_transverse_stabilization`, with
`Λ` the formal series `log stripRatio`). This stage formalises the paper's analytic argument:
the transfer matrix `T(p)` of the `W × W'` cross-section (`combRZ_T`) is a small perturbation of
the rank-one projection `|∅⟩⟨∅|` on a closed polydisc, the perturbation lemmas of
`CombRZSpectral` give the eigenvalue `λ(p)` (`combRZ_stripEig`), the Riesz projection, the
amplitude `a(p)` and `log Z_N = N Λ + log a + E_N` with `|E_N| ≤ (2/7)^N`, and Cauchy's estimate
identifies the Taylor coefficients of the analytic function `Λ = Log λ` with the stabilised
slopes of the coefficients of `log Z_N`.

Main statements (all complete relative to the locked statements of the `CombRZ*` files):

* `combRZ_strip_slope` (R4): on a polydisc `|p_i| ≤ ε`, **line form**: for every `p` and every
  degree `d`, `[t^d] E_N(t p) → 0` and `[t^d] Λ(t p) = Σ_{|n| = d} s_n p^n`;
  **multi-index form**: `Λ(p) = Σ_n s_n p^n`, the sum over all monomials, absolutely
  convergent; here `s_n = [x^n] log Z_{n₀+1} - [x^n] log Z_{n₀}` is the stabilised slope.
* `combRZ_resolvent_clause`: the summary of the whole paragraph for the strip.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- **The power series of `Λ` (multi-index form).** There is `ε > 0` such that for every `p`
with `|p_i| ≤ ε` the series `Σ_n s_n p^n` over all monomials `n` converges to
`Λ_{W,W'}(p) = Log λ_{W,W'}(p)`, where
`s_n = [x^n] log Z_{n₀ + 1} - [x^n] log Z_{n₀}` is the stabilised longitudinal slope of the
coefficient of `x^n` in `log Z_N` (`Z_N` the partition polynomial of the `N × W × W'` box). Thus
the coefficient of every monomial in the power series expansion of the analytic function `Λ` is
the stabilised slope. -/
theorem combRZ_stripLog_hasSum (W W' : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 3 → ℂ, (∀ i, ‖p i‖ ≤ ε) →
      HasSum (fun n : Fin 3 →₀ ℕ ↦
        ((MvPowerSeries.coeff n (htLog (box ![n 0 + 1, W, W'])) -
          MvPowerSeries.coeff n (htLog (box ![n 0, W, W'])) : ℚ) : ℂ) * ∏ i, p i ^ n i)
        (combRZ_stripLog W W' p) := by
  obtain ⟨ε₀, hε₀, hgood⟩ := combRZ_exists_radius W W'
  refine ⟨min ε₀ (1 / 10) / 2, by positivity, fun p hp ↦ ?_⟩
  have hq : ∀ i, ‖((2 : ℂ) • p) i‖ ≤ min ε₀ (1 / 10) := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]
    linarith [hp i]
  have hq_good : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • (2 : ℂ) • p) := fun t ht ↦
    combRZ_good_smul W W' ε₀ hgood _ (fun i ↦ (hq i).trans (min_le_left _ _)) t ht.le
  have h := combRZ_hasSum_of_lineCoeff W W' (combRZ_stripLog W W') ((2 : ℂ) • p)
    (fun i ↦ (hq i).trans (min_le_right _ _))
    (combRZ_differentiableOn_stripLog_line W W' _ hq_good)
    (fun d ↦ (combRZ_strip_slope_line W W' _ hq_good d).2) (1 / 2) (by norm_num)
  have hpq : ((1 : ℂ) / 2) • (2 : ℂ) • p = p := by
    rw [smul_smul]
    norm_num
  rw [hpq] at h
  simp_rw [coeff_log_stripRatio] at h
  exact h

/-- **The stabilised slope is the coefficient of `Λ` (R4).** For the `W × W'` cross-section
there is `ε > 0` such that for every `p = (x, y, z)` with `|p_i| ≤ ε`:

* `p` is good: `‖T(p) - |∅⟩⟨∅|‖ ≤ 1/64`, so that R1-R3 (`combRZ_perturbation`,
  `combRZ_riesz_projection`, `combRZ_log_identity`) apply to `T(p)`;
* `Z_N(p) = ⟨∅|T(p)^N|∅⟩` and `exp (N Λ + log a + E_N) = Z_N` with `|E_N| ≤ (2/7)^N`, where
  `Z_N` is the value at `p` of `stripVec W W' N ∅`;
* `Λ`, `log a` and `E_N` are holomorphic along the line `t ↦ t p`, `|t| < 1`;
* **line form**: for every `d`, the `d`-th Taylor coefficient of `t ↦ E_N(t p)` tends to `0` as
  `N → ∞`, and the `d`-th Taylor coefficient of `t ↦ Λ(t p)` is `Σ_{|n| = d} s_n p^n`;
* **multi-index form**: `Σ_n s_n p^n = Λ(p)`, the sum over all monomials.

Here `s_n` is the coefficient of `x^n` in the formal series `log stripRatio`, which by
`coeff_log_stripRatio` is the stabilised longitudinal slope
`[x^n] log Z_{n₀+1} - [x^n] log Z_{n₀}`. -/
theorem combRZ_strip_slope (W W' : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 3 → ℂ, (∀ i, ‖p i‖ ≤ ε) →
      combRZ_good W W' p ∧
      (∀ N : ℕ, (combRZ_T W W' p ^ N) (combRZ_vac W W') (combRZ_vac W W') =
        MvPolynomial.aeval p (stripVec W W' N ∅)) ∧
      (∀ N : ℕ, Complex.exp (N * combRZ_stripLog W W' p + combRZ_stripLogAmp W W' p +
          combRZ_stripErr W W' N p) = MvPolynomial.aeval p (stripVec W W' N ∅) ∧
        ‖combRZ_stripErr W W' N p‖ ≤ (2 / 7) ^ N) ∧
      DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripLog W W' (t • p)) (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) (Metric.ball 0 1) ∧
      (∀ N : ℕ,
        DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripErr W W' N (t • p)) (Metric.ball 0 1)) ∧
      (∀ d : ℕ, Tendsto (fun N ↦ combRZ_lineCoeff (combRZ_stripErr W W' N) p d) atTop (𝓝 0)) ∧
      (∀ d : ℕ, combRZ_lineCoeff (combRZ_stripLog W W') p d =
        combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d) ∧
      HasSum (fun n : Fin 3 →₀ ℕ ↦
        ((MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) : ℚ) : ℂ) *
          ∏ i, p i ^ n i) (combRZ_stripLog W W' p) := by
  obtain ⟨ε₀, hε₀, hgood⟩ := combRZ_exists_radius W W'
  obtain ⟨ε₁, hε₁, hsum⟩ := combRZ_stripLog_hasSum W W'
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun p hp ↦ ?_⟩
  have hp0 : ∀ i, ‖p i‖ ≤ ε₀ := fun i ↦ (hp i).trans (min_le_left _ _)
  have hp1 : ∀ i, ‖p i‖ ≤ ε₁ := fun i ↦ (hp i).trans (min_le_right _ _)
  have hline : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p) := fun t ht ↦
    combRZ_good_smul W W' ε₀ hgood p hp0 t ht.le
  have hs := hsum p hp1
  simp_rw [← coeff_log_stripRatio] at hs
  exact ⟨hgood p hp0, fun N ↦ combRZ_T_pow_apply W W' p N (combRZ_vac W W'),
    fun N ↦ ⟨combRZ_exp_strip W W' p (hgood p hp0) N,
      (combRZ_log_identity (combRZ_vac W W') _ (hgood p hp0) N).2.2.2.2.2⟩,
    combRZ_differentiableOn_stripLog_line W W' p hline,
    combRZ_differentiableOn_stripLogAmp_line W W' p hline,
    fun N ↦ combRZ_differentiableOn_stripErr_line W W' p hline N,
    fun d ↦ (combRZ_strip_slope_line W W' p hline d).1,
    fun d ↦ (combRZ_strip_slope_line W W' p hline d).2, hs⟩

/-- **The resolvent paragraph of the proof of Lemma `aniso:rationality` (summary).** Let `T(p)`
be the complex transfer matrix of the `W × W'` cross-section (`combRZ_T`), `∅` the empty state,
`Z_N(p)` the value at `p = (x, y, z)` of the partition polynomial `stripVec W W' N ∅` of the
strip of length `N`, `Π(p)` the Riesz projection `(2πi)⁻¹ ∮_{|ξ - 1| = 1/4} (ξ - T(p))⁻¹ dξ`,
`λ(p) = tr (T Π)`, `a(p) = ⟨∅|Π|∅⟩`, `Λ = Log λ` and `E_N = Log (Z_N / (a λ^N))`. Then
`T(0) = |∅⟩⟨∅|`, and there is `ε > 0` such that for every `p` with `|p_i| ≤ ε`:

1. `Z_N = ⟨∅|T^N|∅⟩`;
2. the spectrum of `T` lies in `{|ξ - 1| < 1/8} ∪ {|ξ| < 1/8}`; the characteristic polynomial
   has exactly one root in the first disc; it is `λ`, and it is a simple root;
3. for `|ξ - 1| ≥ 1/8` and `|ξ| ≥ 1/8` (in particular on the circles `|ξ - 1| = 1/4` and
   `|ξ| = 1/4`), `ξ - T` is invertible and `‖(ξ - T)⁻¹‖ ≤ 16` in the `ℓ∞` operator norm;
4. `Π² = Π`, `Π T = T Π = λ Π`, `tr Π = 1`, `|a - 1| < 1/2`, `‖T^N (1 - Π)‖ ≤ 2 · 4^{-N}`, and
   `T^N (1 - Π) = (2πi)⁻¹ ∮_{|ξ| = 1/4} ξ^N (ξ - T)⁻¹ dξ` (the second resolvent integral);
5. `|λ| ≥ 7/8`, `exp (N Λ + Log a + E_N) = Z_N` and `|E_N| ≤ (2/7)^N`;
6. (line form) for every degree `d`, the `d`-th Taylor coefficient at `t = 0` of
   `t ↦ E_N(t p)` tends to `0` as `N → ∞`, and the `d`-th Taylor coefficient of `t ↦ Λ(t p)`
   is `Σ_{|n| = d} s_n p^n`;
7. (multi-index form) `Λ(p) = Σ_n s_n p^n`, the sum over all monomials;

where `s_n = [x^n] log Z_{n₀+1} - [x^n] log Z_{n₀}` (formal logarithms, `n₀` the exponent of the
longitudinal variable) is the stabilised longitudinal slope of the coefficient of `x^n` in
`log Z_N`: the stabilised slope is the coefficient of `Λ`. The paper's constants are `C = 2` and
`C' = 1`; "sufficiently small polydisc" is `‖T(p) - |∅⟩⟨∅|‖ ≤ 1/64` (and `|p_i| ≤ 1/20` for
item 7). -/
theorem combRZ_resolvent_clause (W W' : ℕ) :
    combRZ_T W W' 0 = Matrix.single (combRZ_vac W W') (combRZ_vac W W') 1 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin 3 → ℂ, (∀ i, ‖p i‖ ≤ ε) →
      (∀ N : ℕ, (combRZ_T W W' p ^ N) (combRZ_vac W W') (combRZ_vac W W') =
        MvPolynomial.aeval p (stripVec W W' N ∅)) ∧
      (spectrum ℂ (combRZ_T W W' p) ⊆ Metric.ball 1 (1 / 8) ∪ Metric.ball 0 (1 / 8) ∧
        (∃! lam : ℂ, ‖lam - 1‖ < 1 / 8 ∧ (combRZ_T W W' p).charpoly.IsRoot lam) ∧
        ‖combRZ_stripEig W W' p - 1‖ < 1 / 8 ∧
        (combRZ_T W W' p).charpoly.rootMultiplicity (combRZ_stripEig W W' p) = 1) ∧
      (∀ ξ : ℂ, 1 / 8 ≤ ‖ξ - 1‖ → 1 / 8 ≤ ‖ξ‖ →
        IsUnit (ξ • (1 : Matrix (combRZ_idx W W') (combRZ_idx W W') ℂ) - combRZ_T W W' p) ∧
          combRZ_opNorm (combRZ_res (combRZ_T W W' p) ξ) ≤ 16) ∧
      (combRZ_riesz (combRZ_T W W' p) * combRZ_riesz (combRZ_T W W' p) =
          combRZ_riesz (combRZ_T W W' p) ∧
        combRZ_riesz (combRZ_T W W' p) * combRZ_T W W' p =
          combRZ_stripEig W W' p • combRZ_riesz (combRZ_T W W' p) ∧
        combRZ_T W W' p * combRZ_riesz (combRZ_T W W' p) =
          combRZ_stripEig W W' p • combRZ_riesz (combRZ_T W W' p) ∧
        Matrix.trace (combRZ_riesz (combRZ_T W W' p)) = 1 ∧
        ‖combRZ_amp (combRZ_T W W' p) (combRZ_vac W W') - 1‖ < 1 / 2 ∧
        (∀ N : ℕ, combRZ_opNorm (combRZ_T W W' p ^ N * (1 - combRZ_riesz (combRZ_T W W' p))) ≤
          2 * (1 / 4) ^ N) ∧
        ∀ (N : ℕ) (S' S : combRZ_idx W W'),
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              ∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res (combRZ_T W W' p) ξ S' S =
            (combRZ_T W W' p ^ N * (1 - combRZ_riesz (combRZ_T W W' p))) S' S) ∧
      (7 / 8 ≤ ‖combRZ_stripEig W W' p‖ ∧
        ∀ N : ℕ, Complex.exp (N * combRZ_stripLog W W' p + combRZ_stripLogAmp W W' p +
            combRZ_stripErr W W' N p) = MvPolynomial.aeval p (stripVec W W' N ∅) ∧
          ‖combRZ_stripErr W W' N p‖ ≤ (2 / 7) ^ N) ∧
      (∀ d : ℕ, Tendsto (fun N ↦ combRZ_lineCoeff (combRZ_stripErr W W' N) p d) atTop (𝓝 0) ∧
        combRZ_lineCoeff (combRZ_stripLog W W') p d =
          ∑ n ∈ Finset.univ.finsuppAntidiag d,
            ((MvPowerSeries.coeff n (htLog (box ![n 0 + 1, W, W'])) -
              MvPowerSeries.coeff n (htLog (box ![n 0, W, W'])) : ℚ) : ℂ) * ∏ i, p i ^ n i) ∧
      HasSum (fun n : Fin 3 →₀ ℕ ↦
        ((MvPowerSeries.coeff n (htLog (box ![n 0 + 1, W, W'])) -
          MvPowerSeries.coeff n (htLog (box ![n 0, W, W'])) : ℚ) : ℂ) * ∏ i, p i ^ n i)
        (combRZ_stripLog W W' p) := by
  refine ⟨combRZ_T_zero W W', ?_⟩
  obtain ⟨ε, hε, h⟩ := combRZ_strip_slope W W'
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  obtain ⟨hg, hZ, hexp, -, -, -, hE, hΛ, hs⟩ := h p hp
  obtain ⟨hres, hspec, huniq, hsimple⟩ := combRZ_perturbation (combRZ_vac W W') _ hg
  obtain ⟨hPP, hPT, hTP, htr, hl, hroot, ha, hdecay⟩ :=
    combRZ_riesz_projection (combRZ_vac W W') _ hg
  have hslope : ∀ d : ℕ, combRZ_lineCoeff (combRZ_stripLog W W') p d =
      ∑ n ∈ Finset.univ.finsuppAntidiag d,
        ((MvPowerSeries.coeff n (htLog (box ![n 0 + 1, W, W'])) -
          MvPowerSeries.coeff n (htLog (box ![n 0, W, W'])) : ℚ) : ℂ) * ∏ i, p i ^ n i := by
    intro d
    rw [hΛ d, combRZ_homEval]
    simp_rw [coeff_log_stripRatio]
  simp_rw [coeff_log_stripRatio] at hs
  exact ⟨hZ, ⟨hspec, huniq, hl, (hsimple _ hl hroot).2⟩, hres,
    ⟨hPP, hPT, hTP, htr, ha, hdecay,
      fun N S' S ↦ combRZ_second_resolvent_integral (combRZ_vac W W') _ hg N S' S⟩,
    ⟨(combRZ_log_identity (combRZ_vac W W') _ hg 0).1, hexp⟩,
    fun d ↦ ⟨hE d, hslope d⟩, hs⟩

end Ising3D
