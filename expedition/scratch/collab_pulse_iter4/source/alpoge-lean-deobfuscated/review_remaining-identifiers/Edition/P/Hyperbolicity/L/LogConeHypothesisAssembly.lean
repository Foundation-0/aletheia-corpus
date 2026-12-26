/- Reading edition
For a nonnegative parameter δ, uses a correction to the weight φ and variation
along discs to bound φ from below near a maximizer on the metric cone.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.ProjectiveFormCircleAverages
import P.Hyperbolicity.A.AnalyticConeDiscBoundsAndVariations
import P.Hyperbolicity.L.LogGramAndBoundaryFormEstimates
import P.Hyperbolicity.D.DiscEnergyScalingAndCenterEstimate

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

open ArithmeticCore.Hyperbolic2.ProjectiveFormAverages (projective_form_le_of_average_bounds projective_form_smul)
open ArithmeticCore.Hyperbolic2.AnalyticConeDiscBoundsAndVariations (boundedBy_mono isGaussianWitness_mono disc_variation_bound_mono one_le_mul_norm_of_isGaussianWitness dirichletEnergy_nonneg
  variation_slice_spec)
open ArithmeticCore.Hyperbolic2.GramAndBoundaryEstimates (sub_sum_projective_form_le_log_gram)
open ArithmeticCore.Hyperbolic2.Log2.DiscEnergyEstimates (mono16 disc_bound_component analyticOnNhd_eval_combination deriv_id_smul_at_zero
  pair_point_condition_smul)

theorem assemble_log_cone_step : NearMaximizerWeightLowerBoundStep := by
  intro _ hSecondary hInitial hIdem hGSize hConeEstimate hChooseBound hPairing formHeight hFirstStep hGrowth hSaturatedFamily hPhiEstimate N n C δ φ hδ hsup
  have hφ : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := hGrowth N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have hA0LeMax : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨coneThreshold, hTPow⟩ := hGSize N n C.toCone T
  obtain ⟨stepThreshold, hTRpow⟩ := hFirstStep N n C.toPair (max T coneThreshold)
  obtain ⟨degreeThreshold, hDegreeEstimate⟩ := hA₀ stepThreshold
  obtain ⟨ρ, hρ, tFiltered, hT₄⟩ := hSaturatedFamily N n C.toPair (max stepThreshold degreeThreshold)
  obtain ⟨chooseThreshold, hChooseSpec⟩ := hChooseBound N (max (max coneThreshold (N * coneThreshold)) tFiltered)
  set totalThreshold := max (max (max coneThreshold stepThreshold) tFiltered) chooseThreshold with hTMul2
  have hConeLeTotal : coneThreshold ≤ totalThreshold := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hShiftLe2 : stepThreshold ≤ totalThreshold := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hFilteredLe : tFiltered ≤ totalThreshold := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNormBoundLe : chooseThreshold ≤ totalThreshold := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with hEtaPrimeDef
  have hEtaPos : 0 < η' := by positivity
  have hEventual := ((hPhiEstimate N n C δ φ ρ totalThreshold hφ hρ η' hEtaPos).and (hConeEstimate N n C.toCone ρ totalThreshold hρ η' hEtaPos)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, hsSpec⟩, hs⟩ := hEventual.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v hXProp hXPoly hadm hvol hmax
  obtain ⟨baseMap, M', hEtaNonneg, hOneLeF, hSphereBound, hLiftSolution⟩ := hTPow X B M hXPoly
  set X₁ : ℂ → ComplexVec N := fun z => exp (baseMap z) • X z with hX₁
  obtain ⟨L', hL'⟩ := hTRpow X c L baseMap B M B M' (mono16 hXProp (le_max_left _ _)) hEtaNonneg
    (isGaussianWitness_mono hXPoly (le_max_left _ _)) (isGaussianWitness_mono hOneLeF (le_max_right _ _))
  have hXAnalytic : AnalyticOnNhd ℂ X (closedBall 0 1) := hXPoly.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz => (hXPoly.1 z hz).1.1
  have hX1Analytic : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := hOneLeF.2.1.1
  have hX1Mem : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.periodPoints2 := fun z hz => (hOneLeF.1 z hz).1.1
  obtain ⟨stepWitness, hStepData, hStepEstimate⟩ := DiscEnergyEstimates.disc_rescaling_invariants formHeight hInitial hIdem hPairing C (δ := δ) hφ hXAnalytic
    (e := fun z => exp (baseMap z)) (fun z hz => (hEtaNonneg z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have hRelX1 : C.IsAdmissibleDisc x X₁ := stepWitness x ⟨c₀, hc₀⟩
  have hXMem5 : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.openLocus := hRelX1.1.2
  have hAuxLe : C.diskFunctional δ φ ε X ≤ C.diskFunctional δ φ ε X₁ := by
    simp only [MetricCone3.diskFunctional]
    have h3 : projectiveMetricSq (X₁ 0) (deriv X₁ 0) = projectiveMetricSq (X 0) (deriv X 0) := hStepEstimate
    have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData
    rw [h3, h2]
    nlinarith [hLiftSolution, hε]
  have hAuxMax : ∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, hbBound, hbValid, hUniform, hbF⟩ := hDegreeEstimate X₁ c L' hL' hSphereBound
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := hbBound.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → ComplexVec N := fun j z => evalFieldCombination C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => analyticOnNhd_eval_combination C.field hX1Analytic (hbja j)
  have hPowerMassNonneg : ∀ y : ComplexVec N, y ≠ 0 → ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => ((hInitial N 0).2 y hy).2 V |>.2.1
  have hX1Ne : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (hX1Mem z hz).1
  have hZeroMem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hwAnalyticY : ∀ j, isBoundedAnalyticDisk tFiltered (fun z => z • w j z) ∧ ∃ Y, C.IsRegularFamily ρ tFiltered X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.openLocus → Y t z ∈ C.openLocus := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (mono16 hL' (le_max_left _ _))
      (boundedBy_mono (disc_bound_component hbBound j) (le_max_right _ _))
  have hwAnalytic : ∀ j, isBoundedAnalyticDisk tFiltered (fun z => z • w j z) := fun j => (hwAnalyticY j).1
  have hExistsY := fun j => (hwAnalyticY j).2
  choose Y hY hYMem28 using hExistsY
  have hDerivW : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    deriv_id_smul_at_zero ((hwa j 0 hZeroMem).differentiableAt)
  have hYSpec : ∀ j, C.IsRegularFamily ρ totalThreshold X₁ (fun z => z • w j z) (Y j) := fun j => disc_variation_bound_mono (hY j) hFilteredLe
  have hVx : ∀ j, isBoundedAnalyticDisk totalThreshold (fun z => z • w j z) := fun j => boundedBy_mono (hwAnalytic j) hFilteredLe
  have hOneLeNorm : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max coneThreshold (N * coneThreshold)) tFiltered * ‖X₁ z‖ := fun z hz =>
    (one_le_mul_norm_of_isGaussianWitness hOneLeF z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have hExistsA : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ chooseThreshold ∧
      energySecondVariation X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * diskEnergy X₁ := by
    intro j
    refine hChooseSpec X₁ (fun z => z • w j z) (max A₀ 0)
      (boundedBy_mono hOneLeF.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (boundedBy_mono (hwAnalytic j) (le_max_right _ _))
      hOneLeNorm ?_
    intro z hz
    refine ⟨hSphereBound z hz, ?_⟩
    have hzNorm : ‖z‖ = 1 := by simpa using hz
    have hzMem := sphere_subset_closedBall hz
    rw [projective_form_smul, hzNorm, one_pow, one_mul]
    refine le_trans ?_ ((hUniform z hz).2.1.trans hA0LeMax)
    exact Finset.single_le_sum (f := fun j => projectiveMetricSq (X₁ z) (w j z)) (fun i _ => hPowerMassNonneg _ (hX1Ne z hzMem) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using hExistsA
  have hEnergyLe : ∀ j, projectiveMetricSq (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨hsCFst, hsCSnd⟩ := hsC X₁ c L' _ (Y j) (mono16 hL' hShiftLe2) (hVx j) (hYSpec j)
    obtain ⟨heI, hHeSnd⟩ := hsSpec X₁ B M' _ (Y j) (a j) (isGaussianWitness_mono hOneLeF hConeLeTotal) (hVx j) (hYSpec j) (ha₁ j)
      ((ha₂ j).trans hNormBoundLe)
    have key := projective_form_le_of_average_bounds (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.diskFunctional δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le hsCFst heI ?_ hsCSnd hHeSnd
    · simp only [MetricCone3.diskFunctional] at key
      have hsSqPos : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (projectiveMetricSq (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have htMemBall : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨hSliceA, hSliceB, hYNonneg, hSliceD⟩ := variation_slice_spec (hYSpec j) htMemBall
    obtain ⟨hzNorm, hz2, hz3⟩ := DiscEnergyEstimates.disc_rescaling_invariants formHeight hInitial hIdem hPairing C (δ := δ) hφ hSliceA
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) hSliceB
      (fun z hz => hYMem28 j t htMemBall z (ball_subset_closedBall hz) (hXMem5 z hz))
    have hX1Eq := hzNorm x ⟨exp (baseMap 0) * c₀, by rw [hYNonneg]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := hAuxMax _ hX1Eq
    simp only [MetricCone3.diskFunctional] at hg
    have e2 : C.weightedGreenEnergy δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weightedGreenEnergy δ φ (Y j t) := hz2
    have hMassEq : projectiveMetricSq ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        projectiveMetricSq (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, hYNonneg, hSliceD,
        hDerivW j]
    rw [e2, hMassEq] at hg
    simpa [MetricCone3.diskFunctional] using hg
  have hDiscRescale := DiscEnergyEstimates.sum_circleAverage_tripleForm_le formHeight C (δ := δ) hφ hX1Analytic (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) hX1Mem (fun z hz => (hUniform z hz).1)
  have hEnergyAux := dirichletEnergy_nonneg X₁
  have hEnergySumLe : ∑ j, energySecondVariation X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + diskEnergy X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right hA0LeMax (by linarith : (0:ℝ) ≤ 1 + diskEnergy X₁), mul_nonneg hA₁ hEnergyAux]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hEnergyLe j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (energySecondVariation X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, energySecondVariation X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have hScaledSum := mul_le_mul_of_nonneg_left hEnergySumLe hε.le
  have hDiffNormMono : (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hScaledMono := mul_le_mul_of_nonneg_left hDiffNormMono hε.le
  have hEtaBudget : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [hEtaPrimeDef]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hBaseAdm : C.IsPolyBasis (X₁ 0) (b 0) := hbValid 0 hZeroMem
  have hfr : C.IsFrame2 (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((hPairing N n C.toPair (X₁ 0) (hX1Mem 0 hZeroMem)).2.1 (b 0) hBaseAdm).2.1 (hXMem5 0 (by simp))
  have hg0 : 0 < blockMinGram (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → ComplexVec N) :=
    ((hInitial N (n + 1)).1 _).2.1.2 hfr.2.2
  have hGramPos : 0 < blockMinGram (C.valueFrame (X₁ 0) (b 0)) := ((hInitial C.P (n + 1)).1 _).2.1.2 hBaseAdm.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 hZeroMem).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (baseMap 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have hXPair : C.SlopeInequality2 (X₁ 0) v := by
    rw [hα]; exact pair_point_condition_smul hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have hX0Pos : 0 < normSq2 (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hX1Ne 0 hZeroMem)
    unfold normSq2
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := hXPair (b 0)
  have hLogGramLe : Real.log (blockMinGram (C.valueFrame (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (normSq2 (X₁ 0)) +
        Real.log (blockMinGram (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → ComplexVec N)) := by
    have := Real.log_le_log hGramPos hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have hInitAux := sub_sum_projective_form_le_log_gram hInitial (hX1Ne 0 hZeroMem) hg0
  have hCenterLogGram := DiscEnergyEstimates.center_log_gram_le_weight_add_energy formHeight C hφ hX1Analytic hba hbValid (fun z hz => ⟨hSphereBound z hz, (hUniform z hz).2.2⟩)
  have hcmp := DiscEnergyEstimates.disc_energy_zero_le_of_nonneg formHeight hInitial hSecondary C hδ hφ hX1Analytic hX1Mem
  have hPhiEq : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hStepData
  rw [hPhiEq] at hCenterLogGram
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at hLogGramLe
  have hfin : (n : ℝ) - ∑ j, projectiveMetricSq (X₁ 0) (w j 0) ≤ φ x + C.weightedGreenEnergy δ φ X + v := by
    linarith [hInitAux, hCenterLogGram, hcmp, h2, hLogGramLe]
  linarith [hS, hDiscRescale, hScaledSum, hScaledMono, hEtaBudget, hfin]

end ArithmeticCore.Hyperbolic2.Log2
