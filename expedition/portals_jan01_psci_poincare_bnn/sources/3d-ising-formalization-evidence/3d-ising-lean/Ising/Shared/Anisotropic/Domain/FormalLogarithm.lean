import Ising.Shared.Anisotropic.Domain.SlopeDefinitions
import Ising.Shared.Anisotropic.Domain.DomainRoots

/-!
# A holomorphic logarithm on a complex line and the formal logarithm

Combined manuscript, proof of Lemma `aniso:rationality`: "`log Z_{N,L,M} = N Λ + log a + E_N`
..., where the logarithms are taken with their branches at the origin". The left-hand side is
used coefficientwise: its Taylor coefficients are the coefficients of the formal logarithm
`htLog` of the partition polynomial. This file contains that identification, restricted to
complex lines through the origin (one complex variable).

`combRZ_lineCoeff_log`: let `Z` be an integer polynomial in `(x, y, z)` with constant
coefficient `1`, `p ∈ ℂ³`, and `f` holomorphic on a disc `|t| < r` with `f 0 = 0` and
`exp (f t) = Z (t p)`. Then the `d`-th Taylor coefficient of `f` at `0` is
`Σ_{|n| = d} [x^n] log Z · p^n`, with `log Z` the formal logarithm.

Route: the library's `coeff_subst_lineSubst` identifies the right-hand side with the `d`-th
coefficient of the line substitution of the formal logarithm; the line substitution commutes with
the formal logarithm (as in `subst_lineSubst_logSeries`), giving the formal logarithm of the
one-variable polynomial `Q(t) = Z (t p)`; `combD_coeff_log_eq` evaluates its coefficients as
`-(1/d) Σ_ρ ρ^{-d}` over the roots of `Q`; and near `0` one has `f t = Σ_ρ Log (1 - t/ρ)`
(both sides are continuous logarithms of `Q` vanishing at `0`), whose Taylor coefficients are the
same.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The restriction `Q(t) = Z (t p)` of an integer polynomial in three variables to the complex
line through the origin with direction `p`, as a one-variable complex polynomial. -/
noncomputable def combRZ_fm_linePoly (Z : MvPolynomial (Fin 3) ℤ) (p : Fin 3 → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (p i) * Polynomial.X) Z

/-- Evaluating the line polynomial at `t` evaluates `Z` at the point `t p`. -/
theorem combRZ_fm_eval_linePoly (Z : MvPolynomial (Fin 3) ℤ) (p : Fin 3 → ℂ) (t : ℂ) :
    (combRZ_fm_linePoly Z p).eval t = MvPolynomial.aeval (t • p) Z := by
  rw [combRZ_fm_linePoly, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _

/-- The line polynomial of a polynomial with constant coefficient `1` has constant
coefficient `1`. -/
theorem combRZ_fm_coeff_zero_linePoly (Z : MvPolynomial (Fin 3) ℤ)
    (hZ : MvPolynomial.constantCoeff Z = 1) (p : Fin 3 → ℂ) :
    (combRZ_fm_linePoly Z p).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, combRZ_fm_eval_linePoly, zero_smul]
  have h := MvPolynomial.aeval_zero' (S₁ := ℂ) Z
  rw [hZ, map_one] at h
  exact h

/-- The line substitution turns `toSeries Z` into the line polynomial. -/
theorem combRZ_fm_subst_lineSubst_toSeries (Z : MvPolynomial (Fin 3) ℤ) (p : Fin 3 → ℂ) :
    MvPowerSeries.subst (lineSubst p) (toSeries Z) =
      ((combRZ_fm_linePoly Z p : ℂ[X]) : ℂ⟦X⟧) := by
  rw [toSeries, MvPowerSeries.subst_coe, combRZ_fm_linePoly,
    ← Polynomial.coeToPowerSeries.ringHom_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp [lineSubst]

/-- The line substitution commutes with the formal logarithm of `Z`. -/
theorem combRZ_fm_subst_lineSubst_log (Z : MvPolynomial (Fin 3) ℤ)
    (hZ : MvPolynomial.constantCoeff Z = 1) (p : Fin 3 → ℂ) :
    MvPowerSeries.subst (lineSubst p) ((PowerSeries.log ℚ).subst (toSeries Z - 1)) =
      (PowerSeries.log ℂ).subst (((combRZ_fm_linePoly Z p : ℂ[X]) : ℂ⟦X⟧) - 1) := by
  have hc : MvPowerSeries.constantCoeff (toSeries Z) = 1 := by
    rw [toSeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_map]
    change (Int.castRingHom ℚ) (MvPolynomial.constantCoeff Z) = 1
    rw [hZ, map_one]
  have hh : PowerSeries.HasSubst (toSeries Z - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_sub, hc, map_one, sub_self])
  have hq : PowerSeries.HasSubst (((combRZ_fm_linePoly Z p : ℂ[X]) : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, map_one]
      change PowerSeries.constantCoeff _ - 1 = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        combRZ_fm_coeff_zero_linePoly Z hZ p, sub_self])
  have h1 : MvPowerSeries.subst (lineSubst p) (toSeries Z - 1) =
      ((combRZ_fm_linePoly Z p : ℂ[X]) : ℂ⟦X⟧) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (hasSubst_lineSubst p), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, combRZ_fm_subst_lineSubst_toSeries]
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ toSeries Z - 1) (PowerSeries.hasSubst_iff.mp hh)
    (hasSubst_lineSubst p), h1,
    ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-- A complex polynomial with constant coefficient `1` is the product of the factors
`1 - t ρ⁻¹` over its roots `ρ` (with multiplicity). -/
theorem combRZ_fm_eval_eq_prod (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (t : ℂ) :
    Q.eval t = (Q.roots.map fun ρ ↦ 1 - t * ρ⁻¹).prod := by
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  have hρ0 : ∀ ρ ∈ Q.roots, ρ ≠ 0 := fun ρ hρ h ↦ by
    have h1 := (Polynomial.mem_roots hQne).mp hρ
    rw [h, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hQ] at h1
    exact one_ne_zero h1
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := Q) IsAlgClosed.card_roots_eq_natDegree
  have hQ0 : Q.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hQ]
  have h0 : Q.leadingCoeff * (Q.roots.map fun ρ ↦ -ρ).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hsplit
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def] using h
  have h1 : Q.eval t = Q.leadingCoeff * (Q.roots.map fun ρ ↦ t - ρ).prod := by
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    simp
  have h2 : (Q.roots.map fun ρ ↦ t - ρ).prod =
      (Q.roots.map fun ρ ↦ -ρ).prod * (Q.roots.map fun ρ ↦ 1 - t * ρ⁻¹).prod := by
    rw [← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ hρ ↦ ?_)
    field_simp [hρ0 ρ hρ]
    ring
  rw [h1, h2, ← mul_assoc, h0, one_mul]

/-- **Taylor coefficients of a holomorphic logarithm of a polynomial.** Let `Q ∈ ℂ[X]` have
constant coefficient `1` and let `f` be holomorphic on the disc `|t| < r` with `f 0 = 0` and
`exp (f t) = Q(t)` there. Then the `d`-th Taylor coefficient of `f` at `0` is the `d`-th
coefficient of the formal logarithm of `Q`. -/
theorem combRZ_fm_iteratedDeriv_log (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (f : ℂ → ℂ) (r : ℝ)
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0)
    (hexp : ∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (f t) = Q.eval t) (d : ℕ) :
    iteratedDeriv d f 0 / (d.factorial : ℂ) =
      PowerSeries.coeff d ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1)) := by
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  have hroot : ∀ ρ ∈ Q.roots, r ≤ ‖ρ‖ := by
    intro ρ hρ
    by_contra hlt
    have hmem : ρ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_not_ge hlt
    have h1 := hexp ρ hmem
    rw [((Polynomial.mem_roots hQne).mp hρ).eq_zero] at h1
    exact Complex.exp_ne_zero _ h1
  have hsmall : ∀ t : ℂ, ‖t‖ < r → ∀ ρ ∈ Q.roots, ‖t * ρ⁻¹‖ < 1 := by
    intro t ht ρ hρ
    have hρpos : 0 < ‖ρ‖ := hr.trans_le (hroot ρ hρ)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hρpos]
    exact ht.trans_le (hroot ρ hρ)
  set g : ℂ → ℂ := fun t ↦ (Q.roots.map fun ρ ↦ Complex.log (1 - t * ρ⁻¹)).sum with hg
  set c : ℕ → ℂ := fun n ↦ PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1))
    with hc
  have hsum : ∀ t : ℂ, ‖t‖ < r → HasSum (fun n ↦ c n * t ^ n) (g t) := by
    intro t ht
    have h := combD_hasSum_multiset_sum Q.roots (fun ρ n ↦ -(ρ⁻¹ ^ n / (n : ℂ)) * t ^ n)
      (fun ρ ↦ Complex.log (1 - t * ρ⁻¹)) fun ρ hρ ↦ by
        have h1 := (Complex.hasSum_taylorSeries_neg_log (hsmall t ht ρ hρ)).neg
        rw [neg_neg] at h1
        convert h1 using 1
        funext n
        rw [mul_pow]
        ring
    convert h using 1
    funext n
    simp only [hc]
    rw [combD_coeff_log_eq Q hQ n, Multiset.sum_map_mul_right]
  have hgexp : ∀ t : ℂ, ‖t‖ < r → Complex.exp (g t) = Q.eval t := by
    intro t ht
    rw [hg, combD_exp_multiset_sum, combRZ_fm_eval_eq_prod Q hQ t]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ hρ ↦ Complex.exp_log ?_)
    intro h
    have h1 := hsmall t ht ρ hρ
    rw [show t * ρ⁻¹ = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  set r' : NNReal := ⟨r / 2, hr2.le⟩ with hr'
  have hps : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ c) 0 r' := by
    refine ⟨?_, ?_, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
      have h := (hsum ((r / 2 : ℝ) : ℂ) ?_).summable.tendsto_atTop_zero.norm
      · rw [norm_zero] at h
        convert h using 1
        funext n
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr2.le]
        rfl
      · rw [Complex.norm_real, Real.norm_of_nonneg hr2.le]
        linarith
    · exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr2)
    · intro y hy
      rw [zero_add]
      have hy' : ‖y‖ < r := by
        rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist,
          dist_zero_right] at hy
        have h1 : ‖y‖ < r / 2 := hy
        linarith
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum y hy'
  have hderiv : ∀ n : ℕ, iteratedDeriv n g 0 = (n.factorial : ℂ) * c n := by
    intro n
    have h := hps.factorial_smul 1 n
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h, FormalMultilinearSeries.ofScalars_apply_eq,
      one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  have hfc : ContinuousAt f 0 := hf.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  have hgc : ContinuousAt g 0 := hps.hasFPowerSeriesAt.continuousAt
  have hg0 : g 0 = 0 := by simp [hg]
  have hfg : f =ᶠ[nhds 0] g := by
    have h1 : ∀ᶠ t in nhds (0 : ℂ), ‖f t - g t‖ < Real.pi := by
      refine (hfc.sub hgc).norm.eventually (gt_mem_nhds ?_)
      simp [hf0, hg0, Real.pi_pos]
    filter_upwards [h1, Metric.ball_mem_nhds (0 : ℂ) hr] with t ht1 ht2
    have ht : ‖t‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at ht2
    have hQt : Q.eval t ≠ 0 := hexp t ht2 ▸ Complex.exp_ne_zero _
    have hexp1 : Complex.exp (f t - g t) = 1 := by
      rw [Complex.exp_sub, hexp t ht2, hgexp t ht, div_self hQt]
    have him : |(f t - g t).im| < Real.pi := (Complex.abs_im_le_norm _).trans_lt ht1
    have h3 := Complex.log_exp (by linarith [(abs_lt.mp him).1]) (abs_lt.mp him).2.le
    rw [hexp1, Complex.log_one] at h3
    exact sub_eq_zero.mp h3.symm
  rw [hfg.iteratedDeriv_eq d, hderiv d,
    mul_div_cancel_left₀ _ (by exact_mod_cast d.factorial_ne_zero)]

/-- **Taylor coefficients of a holomorphic logarithm along a line.** Let `Z` be an integer
polynomial in three variables with constant coefficient `1`, `p ∈ ℂ³`, and let `f` be
holomorphic on the disc `|t| < r` with `f 0 = 0` and `exp (f t) = Z (t p)` there. Then for every
`d` the `d`-th Taylor coefficient of `f` at `0` equals `Σ_{|n| = d} [x^n] log Z · p^n`, where
`log Z` is the formal logarithm of `Z`. -/
theorem combRZ_lineCoeff_log (Z : MvPolynomial (Fin 3) ℤ)
    (hZ : MvPolynomial.constantCoeff Z = 1) (p : Fin 3 → ℂ) (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0)
    (hexp : ∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (f t) = MvPolynomial.aeval (t • p) Z)
    (d : ℕ) :
    iteratedDeriv d f 0 / (d.factorial : ℂ) =
      combRZ_homEval ((PowerSeries.log ℚ).subst (toSeries Z - 1)) p d := by
  rw [combRZ_homEval, ← coeff_subst_lineSubst, combRZ_fm_subst_lineSubst_log Z hZ p]
  exact combRZ_fm_iteratedDeriv_log _ (combRZ_fm_coeff_zero_linePoly Z hZ p) f r hr hf hf0
    (fun t ht ↦ by rw [hexp t ht, combRZ_fm_eval_linePoly]) d

end Ising3D
