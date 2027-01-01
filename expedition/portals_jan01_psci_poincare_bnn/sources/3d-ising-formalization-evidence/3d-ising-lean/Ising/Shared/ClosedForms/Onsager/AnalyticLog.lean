import Ising.Shared.ClosedForms.Onsager.AnalyticTorus

/-!
# Torus means of logarithms as convergent power series

`onsager_an_hasSum_torusMean_log`: for a polynomial `P` in the couplings with Laurent-polynomial
coefficients in the angles and `P(0, z) = 1`, there is `ρ > 0` such that for real couplings with
`|t_d| ≤ ρ`
`(2π)^{-m} ∫_{[0,2π]^m} log P(t, e^{iθ}) dθ = Σ_e [t^e] onsager_torusMean (onsager_log P) · t^e`,
the family being summable.

Write `R = P - 1`. On the box the majorant `Σ_{(e,b)} |R_{e,b}| |t|^e` is at most `1/2`, so
`log P = Σ_{k ≥ 1} (-1)^{k+1} R^k / k` converges uniformly on the torus; the torus mean of `R^k`
is `Σ_e (R^k)_{e,0} t^e` (`onsager_an_integral_eval`), the double family
`(k, e) ↦ (-1)^{k+1}/k · (R^k)_{e,0} t^e` is absolutely summable by the majorant bound, and summing
it over `k` first gives the coefficients of the formal logarithm (`onsager_an_hasSum_coeff_log`).
-/

open MeasureTheory Finset

namespace Ising3D

variable {n m : ℕ}

/-- The power `R^k` as a sum over words `w : Fin k → terms R` of monomials
`t^{Σ e_{w_i}} z^{Σ b_{w_i}} Π R_{w_i}`. -/
theorem onsager_an_pow_eq_sum (R : MvPolynomial (Fin n) (onsager_Angle m)) (k : ℕ) :
    R ^ k = ∑ w ∈ Fintype.piFinset fun _ : Fin k ↦ onsager_an_terms R,
      MvPolynomial.monomial (∑ i, (w i).1)
        (AddMonoidAlgebra.single (∑ i, (w i).2) (∏ i, onsager_an_tc R (w i))) := by
  conv_lhs => rw [← onsager_an_sum_terms R, ← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [← MvPolynomial.single_eq_monomial]
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single]

/-- The bound `|(R^k)_{e,0}| ≤ Σ_{w : Σ e_{w_i} = e} Π |R_{w_i}|`. -/
theorem onsager_an_norm_coeff_pow_le (R : MvPolynomial (Fin n) (onsager_Angle m)) (k : ℕ)
    (e : Fin n →₀ ℕ) :
    ‖((R ^ k).coeff e).coeff 0‖ ≤ ∑ w ∈ Fintype.piFinset fun _ : Fin k ↦ onsager_an_terms R,
      if ∑ i, (w i).1 = e then ‖∏ i, onsager_an_tc R (w i)‖ else 0 := by
  rw [onsager_an_pow_eq_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · simp

/-- **Majorant bound.** For nonnegative `s` and any finite set `S` of exponents,
`Σ_{e ∈ S} |(R^k)_{e,0}| s^e ≤ (Σ_{(e,b)} |R_{e,b}| s^e)^k`. -/
theorem onsager_an_sum_norm_coeff_pow_le (R : MvPolynomial (Fin n) (onsager_Angle m)) (k : ℕ)
    (s : Fin n → ℝ) (hs : ∀ d, 0 ≤ s d) (S : Finset (Fin n →₀ ℕ)) :
    ∑ e ∈ S, ‖((R ^ k).coeff e).coeff 0‖ * ∏ d, s d ^ e d ≤ onsager_an_major R s ^ k := by
  set W := Fintype.piFinset fun _ : Fin k ↦ onsager_an_terms R
  have hsp : ∀ e : Fin n →₀ ℕ, 0 ≤ ∏ d, s d ^ e d := fun e ↦
    Finset.prod_nonneg fun d _ ↦ pow_nonneg (hs d) _
  calc ∑ e ∈ S, ‖((R ^ k).coeff e).coeff 0‖ * ∏ d, s d ^ e d
      ≤ ∑ e ∈ S, (∑ w ∈ W, if ∑ i, (w i).1 = e then ‖∏ i, onsager_an_tc R (w i)‖ else 0) *
          ∏ d, s d ^ e d :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_right (onsager_an_norm_coeff_pow_le R k e) (hsp e)
    _ = ∑ w ∈ W, if ∑ i, (w i).1 ∈ S then
          ‖∏ i, onsager_an_tc R (w i)‖ * ∏ d, s d ^ (∑ i, (w i).1) d else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp_rw [ite_mul, zero_mul]
        exact Finset.sum_ite_eq S _ _
    _ ≤ ∑ w ∈ W, ‖∏ i, onsager_an_tc R (w i)‖ * ∏ d, s d ^ (∑ i, (w i).1) d :=
        Finset.sum_le_sum fun w _ ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (norm_nonneg _) (hsp _)
    _ = onsager_an_major R s ^ k := by
        rw [onsager_an_major, ← Fin.prod_const, Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [norm_prod, Finset.prod_mul_distrib]
        congr 1
        simp_rw [Finsupp.finsetSum_apply, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_comm

/-- If `R` has no constant term, its majorant is at most `1/2` on a small box. -/
theorem onsager_an_major_le (R : MvPolynomial (Fin n) (onsager_Angle m)) (hR : R.coeff 0 = 0) :
    ∃ ρ > 0, ∀ s : Fin n → ℝ, (∀ d, 0 ≤ s d ∧ s d ≤ ρ) → onsager_an_major R s ≤ 1 / 2 := by
  set A := ∑ x ∈ onsager_an_terms R, ‖onsager_an_tc R x‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 / (2 * A + 2), by positivity, fun s hs ↦ ?_⟩
  have hρ1 : 1 / (2 * A + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hterm : ∀ x ∈ onsager_an_terms R, ∏ d, s d ^ x.1 d ≤ 1 / (2 * A + 2) := by
    intro x hx
    have hx1 : x.1 ∈ R.support := (Finset.mem_sigma.mp hx).1
    have hne : x.1 ≠ 0 := by
      rintro h
      rw [h, MvPolynomial.mem_support_iff] at hx1
      exact hx1 hR
    have hdeg : 1 ≤ ∑ d, x.1 d := by
      rw [← Finsupp.degree_eq_sum, Nat.one_le_iff_ne_zero]
      exact fun h ↦ hne ((Finsupp.degree_eq_zero_iff _).mp h)
    calc ∏ d, s d ^ x.1 d ≤ ∏ d, (1 / (2 * A + 2)) ^ x.1 d :=
          Finset.prod_le_prod₀ (fun d _ ↦ pow_nonneg (hs d).1 _)
            fun d _ ↦ pow_le_pow_left₀ (hs d).1 (hs d).2 _
      _ = (1 / (2 * A + 2)) ^ ∑ d, x.1 d := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (1 / (2 * A + 2)) ^ 1 := pow_le_pow_of_le_one (by positivity) hρ1 hdeg
      _ = 1 / (2 * A + 2) := pow_one _
  calc onsager_an_major R s ≤ ∑ x ∈ onsager_an_terms R, ‖onsager_an_tc R x‖ * (1 / (2 * A + 2)) :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hterm x hx) (norm_nonneg _)
    _ = A / (2 * A + 2) := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- The coefficient of `t^e` in the torus mean of the formal logarithm:
`[t^e] onsager_torusMean (log P) = Σ_k (-1)^{k+1}/k · ((P - 1)^k)_{e,0}`, a finite sum. -/
theorem onsager_an_hasSum_coeff_log (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (e : Fin n →₀ ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) / k * (((P - 1) ^ k).coeff e).coeff 0)
      (MvPowerSeries.coeff e (onsager_torusMean (onsager_log P))) := by
  have hc : MvPowerSeries.constantCoeff ((P : onsager_Ser n m) - 1) = 0 := by
    rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, hP, sub_self]
  have ha : PowerSeries.HasSubst ((P : onsager_Ser n m) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hc
  have hfin := PowerSeries.coeff_subst_finite ha (PowerSeries.log ℂ) e
  have hcoe : ∀ k : ℕ, MvPowerSeries.coeff e (((P : onsager_Ser n m) - 1) ^ k) =
      ((P - 1) ^ k).coeff e := by
    intro k
    rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow]
    congr 2
    have h := map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := onsager_Angle m))
      P 1
    rw [map_one] at h
    exact h.symm
  have hterm : ∀ k : ℕ, (PowerSeries.coeff k (PowerSeries.log ℂ) •
      MvPowerSeries.coeff e (((P : onsager_Ser n m) - 1) ^ k)).coeff 0 =
      (-1 : ℂ) ^ (k + 1) / k * (((P - 1) ^ k).coeff e).coeff 0 := by
    intro k
    rw [hcoe, PowerSeries.coeff_log]
    split_ifs with hk
    · subst hk
      simp
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      push_cast
      ring
  show HasSum _ ((MvPowerSeries.coeff e (onsager_log P)).coeff 0)
  rw [onsager_log, PowerSeries.coeff_subst ha, finsum_eq_sum _ hfin, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp_rw [hterm]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [← hterm]
  have hk' : PowerSeries.coeff k (PowerSeries.log ℂ) •
      MvPowerSeries.coeff e (((P : onsager_Ser n m) - 1) ^ k) = 0 := by
    by_contra h
    exact hk ((Set.Finite.mem_toFinset hfin).mpr h)
  rw [hk']
  rfl

/-- **Torus means of logarithms as power series.** For `P` with `P(0, z) = 1` there is `ρ > 0`
such that for real couplings with `|t_d| ≤ ρ` the family `e ↦ [t^e] onsager_torusMean (log P) · t^e`
sums to `(2π)^{-m} ∫_{[0,2π]^m} log P(t, e^{iθ}) dθ` (principal branch of the logarithm). -/
theorem onsager_an_hasSum_torusMean_log (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) :
    ∃ ρ > 0, ∀ t : Fin n → ℝ, (∀ d, |t d| ≤ ρ) →
      HasSum (fun e ↦ MvPowerSeries.coeff e (onsager_torusMean (onsager_log P)) *
          ∏ d, (t d : ℂ) ^ e d)
        (((2 * Real.pi : ℂ) ^ m)⁻¹ *
          ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
            Complex.log (onsager_eval P t θ)) := by
  set R := P - 1 with hRdef
  have hR0 : R.coeff 0 = 0 := by
    rw [hRdef, ← MvPolynomial.constantCoeff_eq, map_sub, map_one, hP, sub_self]
  obtain ⟨ρ, hρ, hmaj⟩ := onsager_an_major_le R hR0
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  set B := onsager_an_major R fun d ↦ |t d| with hBdef
  have hB : B ≤ 1 / 2 := hmaj _ fun d ↦ ⟨abs_nonneg _, ht d⟩
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun d _ ↦ pow_nonneg (abs_nonneg _) _)
  set c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (k + 1) / k with hc
  have hc1 : ∀ k, ‖c k‖ ≤ 1 := by
    intro k
    simp only [hc, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  set mean : ℕ → ℂ := fun k ↦
    ∑ e ∈ (R ^ k).support, ((R ^ k).coeff e).coeff 0 * ∏ d, (t d : ℂ) ^ e d with hmean
  set f : ℕ × (Fin n →₀ ℕ) → ℂ := fun p ↦
    c p.1 * (((R ^ p.1).coeff p.2).coeff 0 * ∏ d, (t d : ℂ) ^ p.2 d) with hf
  have hzero : ∀ k e, e ∉ (R ^ k).support → f (k, e) = 0 := fun k e he ↦ by
    simp [hf, MvPolynomial.notMem_support_iff.mp he]
  have hrow : ∀ k, HasSum (fun e ↦ f (k, e)) (c k * mean k) := by
    intro k
    rw [hmean, Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero fun e he ↦ hzero k e he
  have hnorm : Summable fun p ↦ ‖f p‖ := by
    refine (summable_prod_of_nonneg fun p ↦ norm_nonneg _).mpr ⟨fun k ↦ ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := (R ^ k).support) fun e he ↦ by
        rw [hzero k e he, norm_zero]
    · refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [tsum_eq_sum (s := (R ^ k).support) fun e he ↦ by rw [hzero k e he, norm_zero]]
      calc ∑ e ∈ (R ^ k).support, ‖f (k, e)‖
          ≤ ∑ e ∈ (R ^ k).support, ‖((R ^ k).coeff e).coeff 0‖ * ∏ d, |t d| ^ e d := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            simp only [hf, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            calc ‖c k‖ * (‖((R ^ k).coeff e).coeff 0‖ * ∏ d, |t d| ^ e d)
                ≤ 1 * (‖((R ^ k).coeff e).coeff 0‖ * ∏ d, |t d| ^ e d) :=
                  mul_le_mul_of_nonneg_right (hc1 k) (mul_nonneg (norm_nonneg _)
                    (Finset.prod_nonneg fun d _ ↦ pow_nonneg (abs_nonneg _) _))
              _ = _ := one_mul _
        _ ≤ B ^ k := onsager_an_sum_norm_coeff_pow_le R k _ (fun d ↦ abs_nonneg _) _
        _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ hB0 hB k
  have hT := hnorm.of_norm.hasSum
  have hT1 : HasSum (fun k ↦ c k * mean k) (∑' p, f p) := hT.prod_fiberwise hrow
  have hT2 : HasSum (fun e ↦ MvPowerSeries.coeff e (onsager_torusMean (onsager_log P)) *
      ∏ d, (t d : ℂ) ^ e d) (∑' p, f p) := by
    have hswap : HasSum (fun p : (Fin n →₀ ℕ) × ℕ ↦ f p.swap) (∑' p, f p) :=
      (Equiv.prodComm _ _).hasSum_iff.mpr hT
    refine hswap.prod_fiberwise fun e ↦ ?_
    refine ((onsager_an_hasSum_coeff_log P hP e).mul_right (∏ d, (t d : ℂ) ^ e d)).congr_fun
      fun k ↦ ?_
    simp only [hf, Prod.swap_prod_mk, hRdef]
    ring
  -- the integral side, by dominated convergence
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : IsFiniteMeasure (volume.restrict
      (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hq : ∀ θ, ‖onsager_eval R t θ‖ ≤ 1 / 2 := fun θ ↦
    (onsager_an_norm_eval_le R t θ).trans hB
  have hDCT : HasSum (fun k : ℕ ↦
      ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
        (-1 : ℂ) ^ (k + 1) * onsager_eval R t θ ^ k / (k : ℂ))
      (∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
        Complex.log (onsager_eval P t θ)) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ ?_)
      (fun k ↦ ?_) ?_ ?_ ?_
    · exact ((continuous_const.mul ((onsager_an_continuous_eval R t).pow k)).div_const
        _).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_natCast]
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · calc ‖onsager_eval R t θ‖ ^ k / k ≤ ‖onsager_eval R t θ‖ ^ k :=
              div_le_self (by positivity) (by exact_mod_cast hk)
          _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hq θ) k
    · exact Filter.Eventually.of_forall fun θ ↦
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      have h := Complex.hasSum_taylorSeries_log (z := onsager_eval R t θ) (by linarith [hq θ])
      have h1 : 1 + onsager_eval R t θ = onsager_eval P t θ := by
        rw [hRdef, onsager_an_eval_sub_one]
        ring
      rwa [h1] at h
  have hI := hDCT.mul_left (((2 * Real.pi : ℂ) ^ m)⁻¹)
  have hI' : HasSum (fun k ↦ c k * mean k) (((2 * Real.pi : ℂ) ^ m)⁻¹ *
      ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
        Complex.log (onsager_eval P t θ)) := by
    refine hI.congr_fun fun k ↦ ?_
    have h3 : ∀ θ : Fin m → ℝ, (-1 : ℂ) ^ (k + 1) * onsager_eval R t θ ^ k / (k : ℂ) =
        c k * onsager_eval (R ^ k) t θ := fun θ ↦ by
      rw [hc, onsager_an_eval_pow]
      ring
    simp_rw [h3]
    rw [integral_const_mul, ← mul_assoc, mul_comm _ (c k), mul_assoc, onsager_an_integral_eval]
  rw [hI'.unique hT1]
  exact hT2

end Ising3D
