module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaNullFactor.ThetaSquare
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FourierExpansion.ThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem siegel_add_intMatrix {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : Siegel (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem isUnit_det_and_siegel_neg_inv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    IsUnit τ.det ∧ Siegel (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    symplecticActionSiegel_holds g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : symplecticDenominator (J (Fin g) ℤ) τ = τ := by
    simp [symplecticDenominator, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : symplecticAction (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [symplecticAction, hd]
    simp [symplecticNumerator, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem inv_neg_of_isUnit_det {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem thetaChar_zero_zero (τ : Matrix (Fin g) (Fin g) ℂ) :
    thetaChar τ 0 0 = thetaSeries τ 0 0 0 := by
  unfold thetaChar thetaSeries
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have hv : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = intVector n + 0 := by
    funext j
    simp [intVector]
  rw [h0, hv]
  simp

private theorem exists_thetaChar_lowerTranslation {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (hdet : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      thetaChar (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * thetaChar τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with hCdef
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := thetaCharSymmetries_holds g
  set Cc : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with hCc
  obtain ⟨hu, h₁⟩ := isUnit_det_and_siegel_neg_inv hτ
  have h₂ := siegel_add_intMatrix h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -Cc := by
    ext i j
    simp [Cc]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + Cc = (Cc * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -Cc = -((Cc * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((Cc * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact hdet.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -Cc)⁻¹ = τ * (Cc * τ + 1)⁻¹ := by
    rw [hτ₂, inv_neg_of_isUnit_det hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := thetaCharInversion_holds g τ hτ
  obtain ⟨k₂, hk₂, hθ₂⟩ := thetaCharInversion_holds g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (Cc * τ + 1).det) * hI + (Cc * τ + 1).det * hd
  · have ht := thetaCharTranslation_holds g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, hθ₂, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem thetaSeries_I_smul_one_ne_zero :
    thetaSeries (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have hterm : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((intVector n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (intVector n + 0)) + 2 * Real.pi * I * ((intVector n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [intVector, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have hprod := SiegelFourier.summable_pi_prod_of_nonneg (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => SiegelFourier.summable_gaussian_int Real.pi_pos 0
    refine hprod.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : thetaSeries (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold thetaSeries
    exact tsum_congr hterm
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem siegel_I_smul_one : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem lowerTranslation_mem_symplecticGroup {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem lowerTranslation_congruentOne (B : Matrix (Fin g) (Fin g) ℤ) :
    CongruentOne 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem thetaNullFactorLowerValue_holds : ThetaNullFactorLowerValue := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with hγdef
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := lowerTranslation_mem_symplecticGroup hB
  have h2 : CongruentOne 2 γ := lowerTranslation_congruentOne B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with hτdef
  have hτ : Siegel τ := siegel_I_smul_one
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := exists_isThetaNullFactor hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : siegelActionDenom γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [siegelActionDenom, γ, fromBlocks_map]
  have hact : siegelAction γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [siegelAction, hden]
    simp [γ, fromBlocks_map]
  have hdet : IsUnit (siegelActionDenom γ τ).det := (symplecticActionSiegel_holds g γ hγ τ hτ).1
  rw [hden] at hdet
  obtain ⟨κ, hκ, hθ⟩ := exists_thetaChar_lowerTranslation hτ hB hdet
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← thetaChar_zero_zero, hθ, thetaChar_zero_zero] at h0
  have hne : thetaSeries τ 0 0 0 ≠ 0 := thetaSeries_I_smul_one_ne_zero
  have hsκ : s = κ := (mul_right_cancel₀ hne h0).symm
  rw [hden, hsκ, hκ]

end AbcNumberFields.ThetaHeights
