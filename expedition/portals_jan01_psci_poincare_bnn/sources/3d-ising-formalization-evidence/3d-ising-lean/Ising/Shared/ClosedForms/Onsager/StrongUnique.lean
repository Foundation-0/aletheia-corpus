import Ising.Shared.ClosedForms.Onsager.AnalyticUnique

/-!
# Uniqueness of coefficients from values on a positive box

`onsager_st_coeff_eq_zero_pos`: if `Σ_e c_e t^e = 0` (as an unconditional sum) for all real `t`
in the open positive box `0 < t_d < r`, then all coefficients `c_e ∈ ℂ` vanish. This is the
version of `onsager_an_coeff_eq_zero` for a box `(0, r)^n` that does not contain the origin.

The proof follows `onsager_an_coeff_eq_zero`: the scaling `t ↦ x t` with `0 < x < 1` gives the
one-variable series `Σ_N H_N(t) x^N = 0` with homogeneous parts `H_N(t) = Σ_{|e| = N} c_e t^e`.
In one variable (`onsager_st_coeff_eq_zero_one`) the sum of the power series is analytic at `0`
and vanishes on `(0, 1)`, so by the principle of isolated zeros
(`HasFPowerSeriesAt.locally_ne_zero`) all its coefficients vanish. Hence `H_N = 0` on the
positive box, and a polynomial vanishing on a product of infinite sets is zero
(`MvPolynomial.funext_set`).
-/

open Finset Filter Topology

namespace Ising3D

/-- One variable, positive half: if `Σ_n b_n x^n = 0` for all real `x` with `0 < x < 1`, then
every complex coefficient `b_n` vanishes. -/
theorem onsager_st_coeff_eq_zero_one (b : ℕ → ℂ)
    (h : ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n ↦ b n * (x : ℂ) ^ n) 0) : b = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ := fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)
  have hs : Summable fun n ↦ ‖b n‖ * (1 / 2 : ℝ) ^ n := by
    have h1 := (summable_norm_iff.mpr (h (1 / 2) (by norm_num) (by norm_num)).summable)
    refine h1.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (∑' n, ‖b n‖ * (1 / 2 : ℝ) ^ n) fun n ↦ ?_
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    exact hs.le_tsum n fun _ _ ↦ by positivity
  have hp := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).hasFPowerSeriesAt
  have hval : ∀ x : ℝ, 0 < x → x < 1 → p.sum x = 0 := by
    intro x hx0 hx1
    refine HasSum.tsum_eq ((h x hx0 hx1).congr_fun fun n ↦ ?_)
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Complex.real_smul, Complex.ofReal_pow, mul_comm]
  have h0 : p = 0 := by
    by_contra hne
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), p.sum z ≠ 0 :=
      (hp.locally_ne_zero hne).filter_mono (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hzero : ∀ᶠ z in 𝓝[>] (0 : ℝ), p.sum z = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
      exact hval z hz.1 hz.2
    obtain ⟨z, hz1, hz2⟩ := (hev.and hzero).exists
    exact hz1 hz2
  funext n
  have h1 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℂ ↦ q n fun _ ↦ 1) h0
  simpa [p] using h1

/-- **Uniqueness of coefficients on a positive box.** If `Σ_e c_e t^e` sums (unconditionally) to
`0` for every real `t` with `0 < t_d < r` for all `d`, then all the coefficients `c_e`
vanish. -/
theorem onsager_st_coeff_eq_zero_pos {n : ℕ} (c : (Fin n →₀ ℕ) → ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ t : Fin n → ℝ, (∀ d, 0 < t d ∧ t d < r) →
      HasSum (fun e ↦ c e * ∏ d, (t d : ℂ) ^ e d) 0) :
    c = 0 := by
  have hmem : ∀ (N : ℕ) (e : Fin n →₀ ℕ), e ∈ (univ : Finset (Fin n)).finsuppAntidiag N ↔
      e.degree = N := fun N e ↦ by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hH : ∀ t : Fin n → ℝ, (∀ d, 0 < t d ∧ t d < r) → ∀ N : ℕ,
      ∑ e ∈ (univ : Finset (Fin n)).finsuppAntidiag N, c e * ∏ d, (t d : ℂ) ^ e d = 0 := by
    intro t ht
    have key : ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun N ↦
        (∑ e ∈ (univ : Finset (Fin n)).finsuppAntidiag N, c e * ∏ d, (t d : ℂ) ^ e d) *
          (x : ℂ) ^ N) 0 := by
      intro x hx0 hx1
      have hxt : ∀ d, 0 < x * t d ∧ x * t d < r := fun d ↦
        ⟨mul_pos hx0 (ht d).1, (mul_lt_of_lt_one_left (ht d).1 hx1).trans (ht d).2⟩
      have h2 : HasSum (fun e ↦ (c e * ∏ d, (t d : ℂ) ^ e d) * (x : ℂ) ^ e.degree) 0 := by
        refine (h (fun d ↦ x * t d) hxt).congr_fun fun e ↦ ?_
        simp only [Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
        ring
      refine (h2.tsum_fiberwise Finsupp.degree).congr_fun fun N ↦ ?_
      symm
      refine (_root_.tsum_subtype (Finsupp.degree ⁻¹' {N})
        fun e ↦ (c e * ∏ d, (t d : ℂ) ^ e d) * (x : ℂ) ^ e.degree).trans ?_
      rw [Finset.sum_mul, tsum_eq_sum (s := (univ : Finset (Fin n)).finsuppAntidiag N)]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Set.indicator_of_mem (by simpa [hmem] using he), (hmem N e).mp he]
      · intro e he
        exact Set.indicator_of_notMem (by simpa [hmem] using he) _
    intro N
    exact congrFun (onsager_st_coeff_eq_zero_one _ key) N
  funext e
  let Q : MvPolynomial (Fin n) ℂ :=
    ∑ e' ∈ (univ : Finset (Fin n)).finsuppAntidiag e.degree, MvPolynomial.monomial e' (c e')
  have hQ : Q = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Complex.ofReal '' Set.Ioo 0 r)
      (fun _ ↦ (Set.Ioo_infinite hr).image Complex.ofReal_injective.injOn) ?_
    intro z hz
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_image, Set.mem_Ioo, forall_const] at hz
    choose t ht htz using hz
    have hz' : z = fun d ↦ (t d : ℂ) := funext fun d ↦ (htz d).symm
    rw [map_zero, hz', ← hH t ht e.degree]
    simp only [Q, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  have h1 := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff e) hQ
  simpa [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hmem] using h1

end Ising3D
