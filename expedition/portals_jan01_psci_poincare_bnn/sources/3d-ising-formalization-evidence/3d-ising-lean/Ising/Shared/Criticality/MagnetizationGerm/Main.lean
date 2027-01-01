import Ising.Shared.Criticality.PlusStates.Main
import Ising.Shared.Criticality.Susceptibility.GermMain
import Ising.Shared.Criticality.MagnetizationGerm.Ratio
import Ising.Shared.Criticality.MagnetizationGerm.Bound

/-!
# The low-temperature germ of the magnetization has integer coefficients (interface statement)

`magGerm_exists`: near `u = 0⁺`, `u = e^{-4β}`, the spontaneous magnetization is the sum of a
power series in `u` with integer coefficients and positive radius of convergence. This file
holds the statement used by the rest of the development.
-/

namespace Ising3D

/-- **Integrality of the low-temperature germ of the magnetization.** There are integers
`c k` and `r > 0` with `|c k| r ^ k ≤ 2` for all `k` such that
`M(u) = Σ_k c k u ^ k` for `0 < u < r` (plus-boundary magnetizations of cubes are ratios of
integer polynomials in `u` with constant term `1`, uniformly bounded on a complex disc by a
contour expansion; the limit is taken with Montel's theorem). -/
theorem magGerm_exists : ∃ c : ℕ → ℤ, ∃ r : ℝ, 0 < r ∧ (∀ k, |(c k : ℝ)| * r ^ k ≤ 2) ∧
    ∀ u ∈ Set.Ioo (0 : ℝ) r, HasSum (fun k ↦ (c k : ℝ) * u ^ k) (magnetizationOfActivity u) := by
  set r : ℝ := min (Real.exp (-184)) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (Real.exp_pos _) (by norm_num)
  set f : ℕ → ℂ → ℂ := fun M z ↦ ((magGermZp M).map (Int.castRingHom ℂ)).eval z /
    ((magGermZ M).map (Int.castRingHom ℂ)).eval z with hf
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp (-184)) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hdiff : ∀ M, DifferentiableOn ℂ (f M) (Metric.ball 0 r) := by
    intro M
    refine (Polynomial.differentiable _).differentiableOn.div
      (Polynomial.differentiable _).differentiableOn fun z hz ↦ (magGerm_uniform M (hball hz)).1
  -- Montel: a subsequence converges on the disc, with convergent Taylor coefficients
  obtain ⟨a, φ, hφ, ha, hcoef, hconv⟩ := suscGerm_exists_subseq_tendsto hr0 f hdiff
    (fun M z hz ↦ (magGerm_uniform M (hball hz)).2)
  -- the limit coefficients are integers
  have hint : ∀ k, ∃ m : ℤ, a k = m := fun k ↦
    suscGerm_int_of_tendsto (fun n ↦ suscGerm_taylorCoeff_int _ _ (magGermZ_coeff_zero (φ n)) k)
      (hcoef k)
  choose c hc using hint
  refine ⟨c, r, hr0, fun k ↦ ?_, fun u hu ↦ ?_⟩
  · have h := ha k
    rw [hc k, Complex.norm_intCast] at h
    exact h
  · obtain ⟨hu0, hu1⟩ := hu
    have hu1' : u ≤ 1 := by linarith [min_le_right (Real.exp (-184)) (1 / 2 : ℝ)]
    have hz : (u : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      exact hu1
    obtain ⟨hsum, hT⟩ := hconv (u : ℂ) hz
    have hexp : Real.exp (-4 * (-Real.log u / 4)) = u := by
      rw [show -4 * (-Real.log u / 4) = Real.log u by ring, Real.exp_log hu0]
    have key : ∀ p : Polynomial ℤ, (p.map (Int.castRingHom ℂ)).eval (u : ℂ) =
        (((p.map (Int.castRingHom ℝ)).eval u : ℝ) : ℂ) := by
      intro p
      have e : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
        RingHom.ext_int _ _
      rw [e, ← Polynomial.map_map, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe,
        Polynomial.eval₂_at_apply, Complex.ofRealHom_eq_coe]
    -- at real points the functions are the plus magnetizations of the cubes
    have hval : ∀ M, f M (u : ℂ) = ((adcsPlusMag (-Real.log u / 4) M : ℝ) : ℂ) := by
      intro M
      rw [magGerm_adcsPlusMag_eq, hexp, hf]
      dsimp only
      rw [key, key, Complex.ofReal_div]
    have hlim : Filter.Tendsto (fun n ↦ f (φ n) (u : ℂ)) Filter.atTop
        (nhds ((magnetizationOfActivity u : ℝ) : ℂ)) := by
      simp_rw [hval]
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_adcsPlusMag_activity hu0 hu1')).comp hφ.tendsto_atTop
    have heq : ((magnetizationOfActivity u : ℝ) : ℂ) = ∑' k, a k * (u : ℂ) ^ k :=
      tendsto_nhds_unique hlim hT
    have hs := ((Complex.hasSum_iff _ _).1 hsum.hasSum).1
    rw [← heq, Complex.ofReal_re] at hs
    convert hs using 2 with k
    rw [hc k, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.intCast_re]

end Ising3D
