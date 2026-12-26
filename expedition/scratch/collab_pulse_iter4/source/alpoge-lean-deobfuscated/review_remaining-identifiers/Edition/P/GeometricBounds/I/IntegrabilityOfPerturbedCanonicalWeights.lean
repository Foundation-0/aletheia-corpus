/- Reading edition
Bounds the exponential of a configuration sum by a squared difference product and combines
monomial integrability with chartwise estimates to prove finite mass.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

private lemma sum_norm_sq_smul3 {m : ℕ} (t : ℂ) (Y : Fin m → ℂ) : normSq2 (t • Y) = ‖t‖ ^ 2 * normSq2 Y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma exp_neg_sum_le_scaled_discriminant_sq {m : ℕ} (w Y : Fin m → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hw : Function.Injective w) (h : ∀ i, w i = t * Y i) (hY : 1 ≤ normSq2 Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (normSq2 w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖pairwiseDiffProduct Y‖ ^ 2 := by
  have hwSmul : w = t • Y := funext fun i => h i
  have hNormEq : normSq2 w = ‖t‖ ^ 2 * normSq2 Y := (congrArg normSq2 hwSmul).trans (sum_norm_sq_smul3 t Y)
  have htp : 0 < ‖t‖ ^ 2 := by positivity
  have hDiscrNormSq : ‖pairwiseDiffProduct Y‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖Y i - Y j‖ ^ 2 := by
    simp only [pairwiseDiffProduct, norm_prod, Finset.prod_pow]
  rw [hDiscrNormSq, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
  have hij : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hj).symm)
  have hd : ‖w i - w j‖ ^ 2 = ‖t‖ ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    rw [h i, h j, ← mul_sub, norm_mul, mul_pow]
  have hNormSqPos : 0 < normSq2 Y := lt_of_lt_of_le one_pos hY
  rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by rw [hNormEq]; positivity), hd, hNormEq,
    mul_div_mul_left _ _ htp.ne']
  exact div_le_self (sq_nonneg _) hY

private lemma exp_neg_sum_le_discriminant_sq {d : ℕ} (w Y : Fin (d + 2) → ℂ) (l : Fin (d + 2))
    (hw : Function.Injective w) (h : w = w l • Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (normSq2 w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖pairwiseDiffProduct Y‖ ^ 2 := by
  have hmul : ∀ i, w i = w l * Y i := fun i => congrFun h i
  have hl : w l ≠ 0 := by
    intro h0
    have hWZeroEqOne : w 0 = w 1 := by rw [hmul 0, hmul 1, h0, zero_mul, zero_mul]
    exact zero_ne_one (hw hWZeroEqOne)
  have hYlOne : Y l = 1 := mul_left_cancel₀ hl ((hmul l).symm.trans (mul_one _).symm)
  have hY : 1 ≤ normSq2 Y := by
    have := Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    simpa [normSq2, hYlOne] using this
  exact exp_neg_sum_le_scaled_discriminant_sq w Y (w l) hl hw hmul hY

theorem finite_mass_of_monomial_integrability : CanonicalMassReduction := by
  intro _ comb cover integral
  unfold PerturbedCanonicalMassFinite ForAllAdaptedAtlases
  intro n d N c X _ U y κ T σ a hU hy hA ε hε
  have hκ : ContinuousOn κ U.Ω := by
    have hc := (comb n d N c X U y κ T σ a hU hy hA (0, 0, 1)).2.1
    convert hc using 1
    funext x
    simp [BranchedDomain.integerWeightCombination]
  have hNormSqPosAll : ∀ x, 0 < normSq2 (y x) := fun x => by
    have := Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
    have h1 : ‖y x 1‖ ^ 2 = 1 := by simp [(hy.2.1 x).2.2]
    exact lt_of_lt_of_le one_pos (h1 ▸ this)
  have hθ : Continuous (logSeparationSum y) := by
    have hyi : ∀ i, Continuous fun x => y x i := fun i => (continuous_apply i).comp hy.1
    have hn : Continuous fun x => normSq2 (y x) := by
      unfold normSq2
      exact continuous_finsetSum _ fun i _ => ((hyi i).norm).pow 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    refine (hn.log fun x => (hNormSqPosAll x).ne').sub ((((hyi i).sub (hyi j)).norm.pow 2).log fun x => ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (((hy.2.1 x).1).ne (Finset.ne_of_mem_erase hj).symm)))
  refine cover n N X U T (fun x => Real.exp (κ x - ε * logSeparationSum y x)) hU hA.covers
    (hκ.sub (continuous_const.mul hθ).continuousOn).rexp fun γ => ?_
  obtain ⟨C₁, hC₁⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hYProp, hTotalBound⟩ := hA.monomial γ
  have hsub : (T γ).regularLocus ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).regularLocus :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * (C₂ ^ 2) ^ ε with hK
  have hK0 : 0 ≤ K := by positivity
  have hTermBound : ∀ ζ ∈ (T γ).regularLocus, Real.exp (κ ((T γ).ι ζ) - ε * logSeparationSum y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖supportProduct (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨hDivNe, hb⟩ := hC₁ ζ hζ
    obtain ⟨hNumNe, hDenNe⟩ := div_ne_zero_iff.mp hDivNe
    obtain ⟨-, -, hYBound⟩ := hTotalBound ζ (hsub hζ)
    have hJNormPos : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr hNumNe
    have hwn : 0 < ‖supportProduct (a γ) ζ‖ := norm_pos_iff.mpr hDenNe
    have hExpBound : Real.exp (κ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have hExpLeNormSq : Real.exp (-logSeparationSum y ((T γ).ι ζ)) ≤ ‖pairwiseDiffProduct (Y ζ)‖ ^ 2 :=
      exp_neg_sum_le_discriminant_sq _ (Y ζ) l (hy.2.1 _).1 (hYProp ζ hζ)
    have hPowEpsLe : (‖pairwiseDiffProduct (Y ζ)‖ ^ 2) ^ ε ≤ (C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow]
      exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hYBound 2) hε.le
    have hExpLe : Real.exp (κ ((T γ).ι ζ) - ε * logSeparationSum y ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ‖ ^ 2 *
          ((C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [show κ ((T γ).ι ζ) - ε * logSeparationSum y ((T γ).ι ζ) = κ ((T γ).ι ζ) + -logSeparationSum y ((T γ).ι ζ) * ε by ring,
        Real.exp_add, Real.exp_mul]
      exact mul_le_mul hExpBound ((Real.rpow_le_rpow (Real.exp_pos _).le hExpLeNormSq hε.le).trans hPowEpsLe)
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine hExpLe.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).regularLocus,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * logSeparationSum y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).regularLocus, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖supportProduct (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (hTermBound ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖supportProduct (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖supportProduct (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end ArithmeticCore.MilnorWood2.ArithmeticModel
