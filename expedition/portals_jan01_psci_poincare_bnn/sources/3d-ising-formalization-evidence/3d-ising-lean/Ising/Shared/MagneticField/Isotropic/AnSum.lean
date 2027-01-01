import Ising.Shared.MagneticField.Isotropic.Physical
import Ising.Shared.MagneticField.Isotropic.AnPoly
import Ising.Shared.LowTemperature.Analysis.Series

/-!
# The isotropic model in a field: convergence on a polydisc (locked statements)

By the Lee–Yang theorem `|b_n(K)| ≤ 1/n` for `K ≥ 0`, so the polynomial `B̃_n(w)` of degree at
most `3n` is bounded by `1/n` on `(0, 1]`, hence on `[0, 1]`. By `isoFldP_abs_coeff_le` its
coefficients are bounded by `11^{3n}/n = 1331^n/n`. So the double series `f(μ, w)` converges
absolutely for `|μ|, |w| < 1/1332` and its sum `F` is holomorphic there; at a real point
`(e^{-2h}, e^{-4K})` of this polydisc the sum is `Ψ(K, h) - 3K - h`.
-/

open Filter Topology

namespace Ising3D

/-- The radius `1/1332` of the polydisc of convergence used here. -/
noncomputable def isoFld_rho : ℝ := 1 / 1332

/-- The analytic reduced pressure of the isotropic model in a field: the sum
`Σ [μ^n w^m] f · μ^n w^m` of the formal reduced pressure. -/
noncomputable def isoFld_F (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The coefficient of `w^m` in `B̃_n` is `[μ^n w^m] f`. -/
theorem isoFldS_fieldCoeff_coeff (n m : ℕ) :
    (isoFld_fieldCoeff n).coeff m = MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy := by
  rw [isoFld_fieldCoeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (isoFld_coeff_eq_zero_of_lt n m (by omega)).symm

/-- The monomials `μ^0 w^m` do not occur in `f`. -/
theorem isoFldS_coeff_zero_left (m : ℕ) :
    MvPowerSeries.coeff (lowT_mono 0 m) isoFld_freeEnergy = 0 := by
  by_contra h
  exact absurd (isoFld_coeff_law.1 0 m h).1 (by omega)

/-- For `n ≥ 1` the monomial `μ^n w^0` does not occur in `f`. -/
theorem isoFldS_coeff_zero_right (n : ℕ) (hn : 1 ≤ n) :
    MvPowerSeries.coeff (lowT_mono n 0) isoFld_freeEnergy = 0 := by
  by_contra h
  have h2 := (isoFld_coeff_law.1 n 0 h).2
  have h3 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  omega

/-- **Coefficient bound.** `|[μ^n w^m] f| ≤ 1331^n / n` for `n ≥ 1`. -/
theorem isoFld_abs_coeff_le (n m : ℕ) (hn : 1 ≤ n) :
    |((MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy : ℚ) : ℝ)| ≤ 1331 ^ n / n := by
  set p : Polynomial ℝ := (isoFld_fieldCoeff n).map (algebraMap ℚ ℝ) with hp
  have hcoeff : ∀ k, p.coeff k =
      ((MvPowerSeries.coeff (lowT_mono n k) isoFld_freeEnergy : ℚ) : ℝ) := by
    intro k
    rw [hp, Polynomial.coeff_map, isoFldS_fieldCoeff_coeff, eq_ratCast]
  have hdeg : p.natDegree ≤ 3 * n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, isoFld_coeff_eq_zero_of_lt n k hk, Rat.cast_zero]
  have hM : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ 1 / n := by
    intro x hx0 hx1
    rcases hx0.eq_or_lt with h0 | hpos
    · rw [← h0, ← Polynomial.coeff_zero_eq_eval_zero, hcoeff, isoFldS_coeff_zero_right n hn,
        Rat.cast_zero, abs_zero]
      positivity
    · have hK : 0 ≤ -Real.log x / 4 := by
        have := Real.log_nonpos hx0 hx1
        linarith
      have h := abs_mayerCoeff_le_one_div _ hK n hn
      rwa [isoFld_mayerCoeff_eq, show -4 * (-Real.log x / 4) = Real.log x by ring,
        Real.exp_log hpos, ← Polynomial.eval_map_algebraMap] at h
  have h := isoFldP_abs_coeff_le p (3 * n) (1 / n) hdeg hM m
  rw [hcoeff, pow_mul, show (11 : ℝ) ^ 3 = 1331 by norm_num, one_div_mul_eq_div] at h
  exact h

/-- `|[μ^{e₀} w^{e₁}] f| ≤ 1331^{e₀}` for every monomial `e`. -/
theorem isoFldS_abs_coeff_le_pow (e : Fin 2 →₀ ℕ) :
    |((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℝ)| ≤ 1331 ^ e 0 := by
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, e = lowT_mono n m := ⟨e 0, e 1, (lowTM_mono_eq e).symm⟩
  rw [lowTM_mono_zero]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [isoFldS_coeff_zero_left, Rat.cast_zero, abs_zero]
    positivity
  · refine (isoFld_abs_coeff_le n m hn).trans (div_le_self (by positivity) ?_)
    exact_mod_cast hn

/-- Monomials in two variables as pairs `(e₀, e₁)` of exponents. -/
noncomputable def isoFldS_monoEquiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
  toFun e := (e 0, e 1)
  invFun p := lowT_mono p.1 p.2
  left_inv e := lowTM_mono_eq e
  right_inv p := by simp

/-- **Majorant.** For `0 ≤ a < 1/1331` and `0 ≤ b < 1` the series
`Σ_e |[μ^{e₀} w^{e₁}] f| a^{e₀} b^{e₁}` converges (it is dominated by `(1331 a)^{e₀} b^{e₁}`). -/
theorem isoFldS_summable (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : 1331 * a < 1)
    (hb1 : b < 1) : Summable fun e : Fin 2 →₀ ℕ ↦
      |((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℝ)| * a ^ e 0 * b ^ e 1 := by
  have hprod : Summable fun p : ℕ × ℕ ↦ (1331 * a) ^ p.1 * b ^ p.2 :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) ha1)
      (summable_geometric_of_lt_one hb hb1) (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hmaj : Summable fun e : Fin 2 →₀ ℕ ↦ (1331 * a) ^ e 0 * b ^ e 1 :=
    (isoFldS_monoEquiv.summable_iff (f := fun p : ℕ × ℕ ↦ (1331 * a) ^ p.1 * b ^ p.2)).2 hprod
  refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun e ↦ ?_
  rw [mul_pow]
  gcongr
  exact isoFldS_abs_coeff_le_pow e

/-- **Convergence.** `F` is the absolutely convergent sum of `f` on the polydisc of radius
`1/1332`. -/
theorem isoFld_DSOn_F :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) isoFld_F isoFld_rho := by
  intro x hx
  simp only [MvPowerSeries.coeff_map, eq_ratCast]
  have h1 : 1331 * ‖x.1‖ < 1 := by
    have h := hx.1
    unfold isoFld_rho at h
    linarith
  have h2 : ‖x.2‖ < 1 := by
    have h := hx.2
    unfold isoFld_rho at h
    linarith
  have hs : Summable fun e : Fin 2 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1‖ := by
    refine (isoFldS_summable _ _ (norm_nonneg _) (norm_nonneg _) h1 h2).congr fun e ↦ ?_
    rw [lowTA_norm_term, Complex.norm_ratCast]
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- The row `n` of the double series at a real point:
`Σ_m [μ^n w^m] f · μ^n w^m = B̃_n(w) μ^n` (a finite sum, over `m ≤ 3n`). -/
theorem isoFldS_hasSum_row (μ w : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ ↦ ((MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy : ℚ) : ℝ) *
      μ ^ n * w ^ m) (Polynomial.aeval w (isoFld_fieldCoeff n) * μ ^ n) := by
  have hval : Polynomial.aeval w (isoFld_fieldCoeff n) * μ ^ n =
      ∑ m ∈ Finset.range (3 * n + 1),
        ((MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy : ℚ) : ℝ) * μ ^ n * w ^ m := by
    simp only [isoFld_fieldCoeff, map_sum, Polynomial.aeval_monomial, eq_ratCast, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hval]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [isoFld_coeff_eq_zero_of_lt n m (by omega), Rat.cast_zero, zero_mul, zero_mul]

/-- `e^{-8} < 1/1332`, since `e^8 > 2.7^8 > 1332`. -/
theorem isoFldS_exp_neg_eight_lt : Real.exp (-8) < 1 / 1332 := by
  rw [Real.exp_neg, one_div]
  refine inv_strictAnti₀ (by norm_num) ?_
  have he : (2.7 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
  rw [Real.exp_one_pow] at he
  norm_num at he ⊢
  linarith

/-- **Identification.** For `K > 2` and `h > 4` (so that `e^{-4K}, e^{-2h} < e^{-8} < 1/1332`),
`F(e^{-2h}, e^{-4K}) = Ψ(K, h) - 3K - h`. -/
theorem isoFld_F_pressure (K h : ℝ) (hK : 2 < K) (hh : 4 < h) :
    isoFld_F ((Real.exp (-2 * h) : ℂ), (Real.exp (-4 * K) : ℂ)) =
      ((pressure (fun _ ↦ K) h - 3 * K - h : ℝ) : ℂ) := by
  set μ : ℝ := Real.exp (-2 * h) with hμ
  set w : ℝ := Real.exp (-4 * K)
  have hμ0 : 0 < μ := Real.exp_pos _
  have hw0 : 0 < w := Real.exp_pos _
  have hμ1 : 1331 * μ < 1 := by
    have : μ < Real.exp (-8) := Real.exp_lt_exp.2 (by linarith)
    linarith [isoFldS_exp_neg_eight_lt]
  have hw1 : w < 1 := by
    have : w < Real.exp (-8) := Real.exp_lt_exp.2 (by linarith)
    linarith [isoFldS_exp_neg_eight_lt]
  set g : (Fin 2 →₀ ℕ) → ℝ := fun e ↦
    ((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℝ) * μ ^ e 0 * w ^ e 1 with hg
  have hgs : Summable g := by
    refine Summable.of_abs ((isoFldS_summable μ w hμ0.le hw0.le hμ1 hw1).congr fun e ↦ ?_)
    simp only [hg, abs_mul, abs_pow, abs_of_pos hμ0, abs_of_pos hw0]
  have hF : isoFld_F ((μ : ℂ), (w : ℂ)) = ((∑' e, g e : ℝ) : ℂ) := by
    rw [isoFld_F, Complex.ofReal_tsum]
    refine tsum_congr fun e ↦ ?_
    simp only [hg]
    push_cast
    ring
  have h2 : HasSum (g ∘ isoFldS_monoEquiv.symm) (∑' e, g e) :=
    (isoFldS_monoEquiv.symm.hasSum_iff).2 hgs.hasSum
  have h3 : HasSum (fun n ↦ Polynomial.aeval w (isoFld_fieldCoeff n) * μ ^ n) (∑' e, g e) := by
    refine h2.prod_fiberwise fun n ↦ ?_
    convert isoFldS_hasSum_row μ w n using 1
    funext m
    simp [hg, isoFldS_monoEquiv]
  have h0 : Polynomial.aeval w (isoFld_fieldCoeff 0) * μ ^ 0 = 0 := by
    simp [isoFld_fieldCoeff, isoFldS_coeff_zero_left]
  have h4 := (hasSum_nat_add_iff' 1).2 h3
  simp only [Finset.range_one, Finset.sum_singleton, h0, sub_zero] at h4
  have hP := isoFld_pressure_eq K h (by linarith) (by linarith)
  have hterm : ∀ n : ℕ, Real.exp (-2 * h * ((n : ℝ) + 1)) = μ ^ (n + 1) := by
    intro n
    rw [hμ, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [hterm] at hP
  rw [h4.tsum_eq] at hP
  rw [hF, hP]
  congr 1
  ring

end Ising3D
