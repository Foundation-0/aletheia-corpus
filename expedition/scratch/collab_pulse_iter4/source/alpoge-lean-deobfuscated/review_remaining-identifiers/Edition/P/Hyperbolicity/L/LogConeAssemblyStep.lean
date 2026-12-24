/- Reading edition
Combines many intermediate estimates on form heights, growth, saturated families and cone
behaviour to assemble a logarithmic cone step for a cone with given parameters.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.ProjectiveFormCircleAverages
import P.Hyperbolicity.A.AnalyticConeDiscBoundsAndVariations
import P.Hyperbolicity.L.LogGramAndBoundaryFormEstimates
import P.Hyperbolicity.G.GreenEnergyComparisonOnDisc

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

open ProjectiveFormAverages AnalyticConeDiscBoundsAndVariations GramAndBoundaryEstimates GreenEnergyComparison

theorem assemble_log_cone_step : NearMaximizerWeightLowerBoundStep := by
  intro _ hSecondary hInitial _ hFormHeight hGSize hGrowth hProductLe hPhiEstimate hConeEstimate hChooseBound N n C δ φ hδ hsup
  have hφ : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := hGrowth N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨compatLocus, hTPow⟩ := hGSize N n C.toCone T
  obtain ⟨boxTag, hDegreeEstimate⟩ := hA₀ compatLocus
  obtain ⟨ρ, hρ, tFiltered, hT₄⟩ := hProductLe N n C.toCone (max compatLocus (3 * |boxTag| + 2 * boxTag ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨normBound, hNormBoundSpec⟩ := hChooseBound N (max (max compatLocus (3 * |boxTag| + 2 * boxTag ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * compatLocus))
  set areaBound := 3 * |boxTag| + 2 * boxTag ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with hTAux2
  set maxBound := max (max compatLocus areaBound) (N * compatLocus) with hETBound
  set totalBound := max (max maxBound tFiltered) normBound with hTMul2
  have hLocusLe : compatLocus ≤ totalBound := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hStepLe7 : areaBound ≤ totalBound := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hFilteredLe : tFiltered ≤ totalBound := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNormBoundLe : normBound ≤ totalBound := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with hEtaPrimeDef
  have hEtaPos : 0 < η' := by positivity
  have hEventual := ((hPhiEstimate N n C δ φ ρ totalBound hφ hρ η' hEtaPos).and (hConeEstimate N n C.toCone ρ totalBound hρ η' hEtaPos)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, hsSpec⟩, hs⟩ := hEventual.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L hXPoly hadm hmax
  obtain ⟨baseMap, L', hEtaNonneg, hOneLeF, hSphereBound, hLift⟩ := hTPow X B L hXPoly
  set X₁ : ℂ → ComplexVec N := fun z => exp (baseMap z) • X z with hX₁
  have hXAnalytic : AnalyticOnNhd ℂ X (closedBall 0 1) := hXPoly.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz => (hXPoly.1 z hz).1.1
  have hX1Analytic : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := hOneLeF.2.1.1
  have hX1Mem : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.periodPoints2 := fun z hz => (hOneLeF.1 z hz).1.1
  obtain ⟨hRelated, hSliceAux, hSliceBound⟩ := disc_rescaling_invariants hFormHeight hInitial C (δ := δ) hφ hXAnalytic (e := fun z => exp (baseMap z))
    (fun z hz => (hEtaNonneg z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have hRelX1 : C.IsAdmissibleDisc x X₁ := hRelated x ⟨c₀, hc₀⟩
  have hAuxLe : C.diskFunctional δ φ ε X ≤ C.diskFunctional δ φ ε X₁ := by
    simp only [MetricCone3.diskFunctional]
    have h3 : projectiveMetricSq (X₁ 0) (deriv X₁ 0) = projectiveMetricSq (X 0) (deriv X 0) := hSliceBound
    have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hSliceAux
    rw [h3, h2]
    nlinarith [hLift, hε]
  have hAuxMax : ∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, hbAnalytic, hbF, hUniform, hbAux⟩ := hDegreeEstimate X₁ B L' hOneLeF hSphereBound
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := hbAnalytic.1
  have hPowerMassNonneg : ∀ y : ComplexVec N, y ≠ 0 → ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => ((hInitial N 0).2 y hy).2 V |>.2.1
  have hX1Ne : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (hX1Mem z hz).1
  have hA0LeMax : A₀ ≤ max A₀ 0 := le_max_left _ _
  have hAvoid : ∀ j, isBoundedAnalyticDisk totalBound (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨boundedBy_mono (bounded_z_smul_and_deriv_zero hbAnalytic j).1 hStepLe7, (bounded_z_smul_and_deriv_zero hbAnalytic j).2⟩
  have hScaledCompat : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.IsTangent2 (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have hConeDiscBound : C.IsBoundedDualFrame totalBound X₁ B L' := isGaussianWitness_mono hOneLeF hLocusLe
  have hExistsY : ∀ j, ∃ Y, C.IsRegularFamily ρ tFiltered X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (isGaussianWitness_mono hOneLeF (le_max_left _ _)) (boundedBy_mono (bounded_z_smul_and_deriv_zero hbAnalytic j).1 (le_max_right _ _))
      (by simp) (hScaledCompat j)
  choose Y hY using hExistsY
  have hYSpec : ∀ j, C.IsRegularFamily ρ totalBound X₁ (fun z => z • b z j) (Y j) := fun j => disc_variation_bound_mono (hY j) hFilteredLe
  have hOneLeNorm : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ maxBound * ‖X₁ z‖ := fun z hz =>
    (one_le_mul_norm_of_isGaussianWitness hOneLeF z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hExistsA : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ normBound ∧
      energySecondVariation X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * diskEnergy X₁ := by
    intro j
    refine hNormBoundSpec X₁ (fun z => z • b z j) (max A₀ 0) (boundedBy_mono hOneLeF.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (boundedBy_mono (bounded_z_smul_and_deriv_zero hbAnalytic j).1 ((le_max_right _ _).trans (le_max_left _ _))) hOneLeNorm ?_
    intro z hz
    refine ⟨hSphereBound z hz, ?_⟩
    have hNormOne11 : ‖z‖ = 1 := by simpa using hz
    have hzMem := sphere_subset_closedBall hz
    rw [projective_form_smul, hNormOne11, one_pow, one_mul]
    refine le_trans ?_ ((hUniform z hz).2.1.trans hA0LeMax)
    exact Finset.single_le_sum (f := fun j => projectiveMetricSq (X₁ z) (b z j)) (fun i _ => hPowerMassNonneg _ (hX1Ne z hzMem) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using hExistsA
  have hMassBound : ∀ j, projectiveMetricSq (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨hEnergy, hEnergyBound⟩ := hsC X₁ B L' _ (Y j) hConeDiscBound (hAvoid j).1 (hYSpec j)
    obtain ⟨heI, hEstimate⟩ := hsSpec X₁ B L' _ (Y j) (a j) hConeDiscBound (hAvoid j).1 (hYSpec j) (ha₁ j) ((ha₂ j).trans hNormBoundLe)
    have key := projective_form_le_of_average_bounds (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.diskFunctional δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le hEnergy heI ?_ hEnergyBound hEstimate
    · simp only [MetricCone3.diskFunctional] at key
      have hSSqPos : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (projectiveMetricSq (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have htMemBall : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨hSliceA, hSliceB, hYNonneg, hSliceD⟩ := variation_slice_spec (hYSpec j) htMemBall
    obtain ⟨hNormOne11, hz2, hz3⟩ := disc_rescaling_invariants hFormHeight hInitial C (δ := δ) hφ hSliceA (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) hSliceB
    have hX1Eq := hNormOne11 x ⟨exp (baseMap 0) * c₀, by rw [hYNonneg]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := hAuxMax _ hX1Eq
    simp only [MetricCone3.diskFunctional] at hg
    have e2 : C.weightedGreenEnergy δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weightedGreenEnergy δ φ (Y j t) := hz2
    have hMassEq : projectiveMetricSq ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        projectiveMetricSq (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, hYNonneg, hSliceD,
        (hAvoid j).2]
    rw [e2, hMassEq] at hg
    simpa [MetricCone3.diskFunctional] using hg
  have hBoundX1 := sum_circleAverage_tripleForm_le hFormHeight C (δ := δ) hφ hX1Analytic hba hX1Mem (fun z hz => (hUniform z hz).1)
  have hDiffAux := dirichletEnergy_nonneg X₁
  have hSumBound : ∑ j, energySecondVariation X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right hA0LeMax (by linarith : (0:ℝ) ≤ 1 + diskEnergy X₁), mul_nonneg hA₁ hDiffAux]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hMassBound j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (energySecondVariation X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, energySecondVariation X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have hScaledSum := mul_le_mul_of_nonneg_left hSumBound hε.le
  have hDiffNormMono : (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + diskEnergy X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hScaledMono := mul_le_mul_of_nonneg_left hDiffNormMono hε.le
  have hEtaBudget : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [hEtaPrimeDef]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hZeroMem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < blockMinGram (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → ComplexVec N) :=
    ((hInitial N (n + 1)).1 _).2.1.2 (hbF 0 hZeroMem).2.2
  have hG0 := sub_sum_projective_form_le_log_gram hInitial (hX1Ne 0 hZeroMem) hg0
  have hMainBound := center_log_gram_le_weight_add_energy hFormHeight C hφ hX1Analytic hba hbF (fun z hz => ⟨hSphereBound z hz, (hUniform z hz).2.2⟩)
  have hcmp := disc_energy_zero_le_of_nonneg hFormHeight hInitial hSecondary C hδ hφ hX1Analytic hX1Mem
  have hPhiEq : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 hZeroMem).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (baseMap 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weightedGreenEnergy δ φ X₁ = C.weightedGreenEnergy δ φ X := hSliceAux
  rw [hPhiEq] at hMainBound
  have hfin : (n : ℝ) - ∑ j, projectiveMetricSq (X₁ 0) (b 0 j) ≤ φ x + C.weightedGreenEnergy δ φ X := by
    linarith [hG0, hMainBound, hcmp, h2]
  linarith [hS, hBoundX1, hScaledSum, hScaledMono, hEtaBudget, hfin]

end ArithmeticCore.Hyperbolic2
