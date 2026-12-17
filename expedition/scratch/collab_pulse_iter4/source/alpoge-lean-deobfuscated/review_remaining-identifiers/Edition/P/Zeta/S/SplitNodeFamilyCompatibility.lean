/- Reading edition
Proves that the split node family built from suffix and prefix profiles is compatible with
the saturated prime evaluations precomposed with coordinate slicing, with error twenty
times a digit-sum term.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.F.FibreInterpolationSymmetry
public import P.Zeta.B.BinomialExtractionAndProfileShifts
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.T.TripleGridProfileAndDigitBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TripleGridProfileHelpers

theorem split_node_family_compat : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.VanishingWeights sc Q (suffixGridProfile g f r k α)) (family8 : ∀ α, w.VanishingWeights sc Q (prefixGridProfile g f r m α)),
      HasPrimewiseApproximation sc (sc.τ / sc.T) (splitNodeFamily r k m J₁ family8 q' ϖ R)
        (fun P E => hkLe4 sc.n ϖ m k g f P (restrictCoordSlice k m E)) (20 * PrimePowerApproximation.lowDigitSum sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g hParams hBetaTPowLeG hFourK hGPowLeLambda Θ r m k hr hAuxBound hrn hrAux hΘ hThetaPowLeT hNormY hEtaBound hη ϖ i₀ hi₀ hϖ f hfSpec hft R hR1 hSqBound
    Q q' _ _ hQ hQAux23 hq' J₁ family8
  let J : ∀ i α, w.VanishingWeights sc Q (tripleGridProfile g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.VanishingWeights sc Q (tripleGridProfile g f r m k i α)) family8 (fun _ => J₁)
  have hTransferEq : splitNodeFamily r k m J₁ family8 q' ϖ R = StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i =>
      StructuralData.smul (nodeWeight (nodeChoices i)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') (nodeChoices i) 0
        (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 (J i)))) := by
    unfold splitNodeFamily combineNodes
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [hTransferEq]
  classical
  have hCertValid : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hThreeLeTRoot : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := ten_thousand_mul_le_rpow hΘ hThetaPowLeT
    norm_num
    linarith
  have hTripleBounds : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := ten_thousand_mul_le_rpow hΘ hThetaPowLeT
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := hParams.2
    have hT2LeT3000 : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
    have hBetaPos6 : 0 < g.β := g.betaPos
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hBetaPos6.le he
    have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_T]
    rw [hϖ]
    linarith [sc.hundred_le_T]
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, hProductLeU, hβ, -⟩ := hParams.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.etaPos.le)).trans hProductLeU
    have hBetaPos6 : 0 < g.β := g.betaPos
    have hOneLeBetaT : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ hOneLeT
      nlinarith
    have hBetaTLePow : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ hOneLeBetaT (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have hOneLeG : 1 ≤ sc.G := hOneLeT.trans sc.threshold_le_half
    exact (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hGPowLeLambda
  have hnd : ∀ i (u : ℤ), nodeChoices i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [nodeChoices] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((nodeWeight (nodeChoices i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := ten_thousand_mul_le_rpow hΘ hThetaPowLeT
    intro i
    have hCeilDivLeFour : ((nodeWeight (nodeChoices i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, IsDecreasingProfile sc.n (tripleGridProfile g f r m k i α) := by
    intro i α
    rcases tripleGridProfile_eq_zero_or_profile g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact isDecreasingProfile_gridProfile g f hfSpec
  have hg : ∀ i α j μ, tripleGridProfile g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases tripleGridProfile_eq_zero_or_profile g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [gridProfile_eq_boolIndicator]
      unfold IsSaturated2.indicator2
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := ten_thousand_mul_le_rpow hΘ hThetaPowLeT
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hLogQBound : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have hQPrimeBound : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') (nodeChoices i)
      ((0 : Fin 3 → ℝ≥0) i) (GradedFlag.weightedStackFamily (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro i
    have hVarpiPos : (0 : ℝ) < ϖ := by linarith [sc.hundred_le_T]
    refine ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered hFourK (nodeChoices i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => hQAux23) hnm) ?_
    rw [le_div_iff₀ hVarpiPos]
    linarith [hR1]
  have S0 := GradedFlag.interpolated_family_full (Φ := Unit) hFourK three_injective (by norm_num) hThreeLeTRoot hCertValid hTripleBounds ϖ htT hVarpiLeG R hSqBound hΛ nodeChoices
    hnd (fun i => nodeWeight (nodeChoices i)) 0 hc hst hg hnm hLogQBound J hQPrimeBound hQ' ho
  have hThreeVarpiGtOne : 1 < 3 * (ϖ : ℝ) := by linarith [sc.hundred_le_T]
  have hPrimeProps : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, hProductLeU, hβ, hlo, -, hScaleAux12, hParamField, -⟩ := hParams.2
    intro P hP
    have hLoSuccLeP : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (hParamField P hP).1
      rw [hScaleAux12]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.etaPos.le)).trans hProductLeU
    have hBetaPos6 : 0 < g.β := g.betaPos
    have hTLeT3000 : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ hOneLeT (by norm_num)
    have hHundredLeBeta : 100 ≤ g.β := by linarith [sc.hundred_le_T]
    have hTenKLeBetaT : 100 * 100 ≤ g.β * sc.T := mul_le_mul hHundredLeBeta sc.hundred_le_T (by norm_num) hBetaPos6.le
    have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have hTwoBetaTLeSq : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
    have hrLeT : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ hOneLeTheta (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he hBetaPos6.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have hSaturatedEq : ∀ j μ, bandIndicatorProfile2 g f j μ = IsSaturated2.indicator2 (gridWeightSum g f) j μ := gridProfile_eq_boolIndicator g f
  have hPrimeSaturated : ∀ P ∈ sc.ω.S, IsSaturated2.AdmissibleBandProfile (P : ℕ) sc.n ϖ (gridWeightSum g f) := by
    intro P hP
    have hSetEqIoo : AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.uniform_zilber_pink_of_reduction.1 P
    refine ⟨?_, gridWeightSum_le2 g f hfSpec, fun μ hμ => ?_, ?_⟩
    · classical
      unfold gridWeightSum
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.schemeTensor i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [gridWeightSum_of_mem_cell g f hi₀ hμ']
        by_contra hNonzero
        exact hμ ((hft i₀ hNonzero).2 hμ')
      · simp only [not_exists, not_and] at h
        exact gridWeightSum_of_not_mem_cells g f h
    · rw [hSetEqIoo]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (hPrimeProps P hP).2]⟩
  have hNondegImp : ∀ P ∈ sc.ω.S, ∀ E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      hkLe4 sc.n ϖ m k g f P (restrictCoordSlice k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (GradedFlag.nodeInterpValues (w := w) P sc.n ![0, 1, 2] nodeChoices ϖ (fun i => nodeWeight (nodeChoices i)) 0 (tripleGridProfile g f r m k) E)
          (GradedFlag.projectivePoint2 (P : ℕ) (1, 0))) :=
    fun P hP E hE => grid_eval_eq_scaled_three_point hAuxBound sc.one_le_n (by
      intro h0; rw [h0] at hThreeVarpiGtOne; norm_num at hThreeVarpiGtOne) P (sc.ω.primeGe P hP) (hPrimeProps P hP).1 (hPrimeSaturated P hP) hSaturatedEq hst E hE
  have hLowDigitBounds : PrimePowerApproximation.lowDigitSum sc 6 + 10 * PrimePowerApproximation.lowDigitSum sc 5 ≤ 20 * PrimePowerApproximation.lowDigitSum sc 6 ∧
      3 * (PrimePowerApproximation.lowDigitSum sc 6 + 10 * PrimePowerApproximation.lowDigitSum sc 5) ≤ 20 * PrimePowerApproximation.lowDigitSum sc 6 := by
    have h3 := ten_thousand_mul_le_rpow hΘ hThetaPowLeT
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := lowDigitSum_five_le_half_six sc h2
    have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by unfold PrimePowerApproximation.lowDigitSum; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold PrimeWeights2.ForMostGoodPrimes at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hLowDigitBounds.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hContra => hP.2 ?_⟩
    intro E hE hCond
    have h1 := hContra E hE hCond
    rw [hNondegImp P hP.1 E hE]
    show dist (w.A.restrictValue P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [ArithmeticModel.reduce_smul, (w.core P).pushforward_smul, MetricCone.dist_smul_smul]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (PrimePowerApproximation.lowDigitSum sc 6 + 10 * PrimePowerApproximation.lowDigitSum sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * PrimePowerApproximation.lowDigitSum sc 6 := hLowDigitBounds.2
  · intro P _ _
    exact sc.ω.nonneg P

end ZetaTheory.Full2
