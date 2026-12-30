module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.SectionValuesJacobian
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.EntireMultiplier
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.PeriodicPolarFactor
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.LevelThetaKernel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField IsDedekindDomain Module

lemma le_coe_of_coe_mul_le {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem unramifiedDiscriminantBound_of_stages (h : UnramifiedDiscriminantBoundOf)
    (hT : TameDiscriminantBound) : UnramifiedDiscriminantBound :=
  h hT

theorem finLogNormSumBaseChange_of_stages (hA : FinLogNormBaseChangeAt) (hB : FinsumPlacesBaseChange) :
    FinLogNormSumBaseChange := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.finLogNorm w) (fun w' => m'.finLogNorm w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem faltingsHeightBaseChange_of_stages (h : FaltingsHeightBaseChangeOf) (h₁ : BaseChangeModel)
    (h₂ : EmbeddingSumBaseChange) (h₃ : FinLogNormSumBaseChange) : FaltingsHeightBaseChange :=
  h h₁ h₂ h₃

theorem faltingsSchemeTop_of_stages (hθ : TopFaltings) (h₁ : ThetaLevelField)
    (h₂ : ThetaFunctionFieldOfTorsion) (h₃ : FaltingsHeightBaseChange)
    (h₄ : UnramifiedDiscriminantBound) (h₅ : FunctionFieldConstants)
    (h₆ : ThetaRelationsDefinedOverOfTorsion) : FaltingsSchemeTop := by
  intro g ε hε d
  obtain ⟨M₀, hM₀, hθ'⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, hfield⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨Cd, hCd⟩ := h₄ D d
  choose Cθ hCθ using fun d' => hθ' (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |Cd| + ∑ d' ∈ Finset.range (D * d + 1), |Cθ d'|, ?_⟩
  intro K _ A hd hg polarization_condition S hS m hm
  obtain ⟨σ, Ω, hΩ, htor⟩ := polarization_condition
  subst hg
  obtain ⟨L, _, _, _, j, i, y, hGal, hdeg, hi, hy, hζ, htors, hunr⟩ := hfield K A σ Ω S hd rfl hΩ htor hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω hΩ htor L j i y hi hy htors
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField (thetaFunctionField hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, hBy⟩ := id htor
  have hdef := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N hΩ hBy L j i y hi hy htors
  have hL := hCθ (finrank ℚ L) Ω hΩ L i y rfl hy hζ hdef F ρ hρ m' hm'
  have hdisc := hCd K L hd hdeg S hunr
  have hdL : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d hdeg
  have hCθle : |Cθ (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |Cθ d'| :=
    Finset.single_le_sum (f := fun d' => |Cθ d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hdL))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |Cθ d'|
  set n : ℝ := (finrank K L : ℝ) with harderNarasimhan_def
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have hBd : B * Cd ≤ B * |Cd| := mul_le_mul_of_nonneg_left (le_abs_self Cd) hB
  have hθle : Cθ (finrank ℚ L) ≤ T := (le_abs_self _).trans hCθle
  have hrest : 0 ≤ B * |Cd| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans hCθle)
  have hreal : B * Real.log |(discr L : ℝ)| + Cθ (finrank ℚ L) ≤ n * (B * X + (B * |Cd| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + Cd) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.relFaltingsHeight ≤ ((n * (B * X + (B * |Cd| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 hreal))
  exact le_coe_of_coe_mul_le (by linarith) key

theorem rationalFunctionValues_of_stages (hD : LevelMapPreimageDense)
    (hE : RationalFunctionValuesExistOf) (hU : RationalFunctionValuesUnique)
    (hJ : RationalFunctionValuesDisjoint) : RationalFunctionValues := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, hJ F A σ U t u N M hM hu hN⟩

theorem thetaRatiosGenerateComplex_of_leaves (hD : LevelMapPreimageDense) (hL : ThetaLineDifferentiable)
    (hRDen : EntireQuotientReducedDenominator) (hPF : PeriodicPolarFactorOf)
    (hEA : ExponentialFactorAffine) (hqa : PeriodicQuotientAffineFactorOf)
    (hqb : AffineFactorComplement) (hLP : LevelPeriodicConstant) (hL1 : ThetaLevelOneSpan)
    (hLA : LevelThetaSeriesAutomorphy) (hLS : LevelThetaSeriesSpan)
    (hUnipotentLatticeAdditivity : LevelThetaSeriesAddition) (hKC : LevelThetaKernelColumnsIndependent)
    (hKO : LevelThetaKernelInvertibleOf)
    (hLPO : LevelThetaSeriesProductsOf) (hTPO : ThetaLevelProductsSpanOf)
    (hqc : ThetaMonomialsSpanOf) (hq : PeriodicQuotientThetaOf)
    (hLQO : RationalFunctionLocalQuotientsOf) (hMEQ : MeromorphicEntireQuotient)
    (hEMO : RationalFunctionEntireMultiplierOf) (hr : RationalFunctionEntireQuotientOf)
    (hc : ThetaRatiosGenerateComplexOf) : ThetaRatiosGenerateComplex :=
  have hPQ := hq (hqa (hPF hRDen) hEA) hqb (hqc hLP hL1 (hTPO hLA hLS (hLPO hUnipotentLatticeAdditivity (hKO hKC))))
  have hEQ := hr hD (hEMO hD (hLQO hD) hMEQ)
  hc hL hPQ hEQ

theorem faltingsSchemeTop_of_leaves (hθ : TopFaltings) (h₁ : ThetaLevelField)
    (hb : ThetaRatioRational) (hgen : ThetaRatiosGenerateComplex) (hD : LevelMapPreimageDense)
    (hT : TameDiscriminantBound)
    (hL : ThetaLineDifferentiable) (hP : ThetaRelationsIsPrime) (hN : ThetaNullNotRelation)
    (hH : ThetaRelationsHomogeneous)
    (hE : RationalFunctionValuesExistOf) (hU' : RationalFunctionValuesUniqueOf)
    (hCD : ComplexSectionsIsDomain) (hTr : FunctionFieldTrdegLeDim) (hCTO : ComplexSectionsTrdegLeOf)
    (hHS : HolomorphicHasStrictFDerivAt) (hSD : SectionDerivativesSeparate)
    (hSJ : SectionValuesJacobianOf) (hAVO : AffineValuesIndependentOf)
    (hIO : RationalFunctionValuesIndependentOf) (hJ : RationalFunctionValuesDisjointOf)
    (hd : ThetaFunctionFieldOfTorsionOf)
    (hm : BaseChangeModel) (he : EmbeddingSumBaseChange) (hA : FinLogNormBaseChangeAt)
    (hB : FinsumPlacesBaseChange) (hO : FaltingsHeightBaseChangeOf) (hU : UnramifiedDiscriminantBoundOf)
    (h₅ : FunctionFieldConstants) (hRDO : ThetaRelationsDefinedOverOf) : FaltingsSchemeTop :=
  have hAV := hAVO hCD (hCTO hCD hTr) (hSJ hHS hSD)
  have hv := rationalFunctionValues_of_stages hD hE (hU' hD) (hJ (hIO hAV))
  faltingsSchemeTop_of_stages hθ h₁ (hd hL hP hN hv hb hgen h₅)
    (faltingsHeightBaseChange_of_stages hO hm he (finLogNormSumBaseChange_of_stages hA hB))
    (unramifiedDiscriminantBound_of_stages hU hT) h₅ (hRDO hL hH hv hb h₅)

end AbcNumberFields.ThetaHeights
