/- Reading edition
Combines scaling invariance, constant disc comparisons and energy bounds to obtain
extremal discs for a penalized functional and establish the right regularity condition.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.N.NormalFamiliesOfVectorValuedDiscs
import P.Hyperbolicity.N.NormSquareHarnackComparison
import P.Hyperbolicity.L.LowerBoundForWeightedGreenEnergy
import P.Hyperbolicity.D.DiscLimitsAndPerturbedFunctionals

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma norm_sq_nonneg7 (v : ComplexVec N) : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_sqrt_norm_sq2 (v : ComplexVec N) : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ normSq2 v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma norm_sq_smul2 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_sq_zero : normSq2 (0 : ComplexVec N) = 0 := by simp [normSq2]

private lemma disk_energy_nonneg (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (norm_sq_nonneg7 _) (norm_sq_nonneg7 _)

private lemma projective_metric_smul_both (hG : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) {c : ℂ} (hc : c ≠ 0) :
    projectiveMetricSq (c • y) (c • V) = projectiveMetricSq y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_const_smul_on_ball {X : ℂ → ComplexVec N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

private lemma is_bounded_smul (hC : ConeGeometry3) {x : ComplexVec N} {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X)
    {c : ℂ} (hc : c ≠ 0) : C.IsAdmissibleDisc x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hC N n C.toCone).2.2 _ (hp z hz)).1 c hc |>.1⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have hNonzero : normSq2 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1 this
  have hNormSqNe2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_on_ball hd c hz, norm_sq_smul2]
  field_simp

private lemma disk_energy_smul {X : ℂ → ComplexVec N} (hX : C.IsSmoothFormDisk X) {c : ℂ} (hc : c ≠ 0) :
    diskEnergy (fun z => c • X z) = diskEnergy X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have hNonzero : normSq2 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1 this
  have hNormSqNe2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_on_ball hX.1 c hz, norm_sq_smul2]
  field_simp

private lemma disk_weight_smul (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} (hX : C.IsSmoothFormDisk X)
    {c : ℂ} (hc : c ≠ 0) : C.weightedGreenEnergy δ φ (fun z => c • X z) = C.weightedGreenEnergy δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_const_smul_on_ball hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc

private lemma disk_functional_smul (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) (ε : ℝ) {X : ℂ → ComplexVec N}
    (hX : C.IsSmoothFormDisk X) {c : ℂ} (hc : c ≠ 0) : C.diskFunctional δ φ ε (fun z => c • X z) = C.diskFunctional δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [MetricCone3.diskFunctional, disk_weight_smul C δ φ hF hφ hX hc, disk_energy_smul C hX hc, deriv_const_smul_on_ball hX.1 c h0,
    projective_metric_smul_both hG (hX.2 0 h0).1 _ hc]

private lemma is_bounded_const {x : ComplexVec N} (hx : x ∈ C.periodPoints2) : C.IsAdmissibleDisc x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [normSq2]⟩

private lemma disk_functional_const (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) (ε : ℝ) {x : ComplexVec N} (hx : x ∈ C.periodPoints2) :
    C.diskFunctional δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have hAtZero : C.tripleForm δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [realQuadraticForm]
  simp [MetricCone3.diskFunctional, MetricCone3.weightedGreenEnergy, diskEnergy, projectiveMetricSq, normSq2, hAtZero]

private lemma projective_deriv_le_of_bounded (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {x : ComplexVec N} {D : ℝ} (hBoundAt4 : C.hasTangentGrowthBound x D)
    {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X) : projectiveMetricSq (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hXZeroNe4 : X 0 ≠ 0 := (hd.2 0 h0).1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hXZeroNe4 hc
  have hdisc : C.IsSmoothFormDisk fun z => c⁻¹ • X z := (is_bounded_smul C hC hX (inv_ne_zero hc0)).1
  have h := hBoundAt4 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_const_smul_on_ball hd.1 _ h0] at h
  have he : projectiveMetricSq (X 0) (deriv X 0) = projectiveMetricSq x (c⁻¹ • deriv X 0) := by
    rw [← projective_metric_smul_both hG hXZeroNe4 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end MetricCone3

section MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

private lemma disk_functional_le_sub_energy (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {x : ComplexVec N} {D A ε : ℝ} (hBoundAt4 : C.hasTangentGrowthBound x D)
    (hA : ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X) {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X) :
    C.diskFunctional δ φ ε X ≤ D + A - ε * diskEnergy X := by
  have h1 := projective_deriv_le_of_bounded C hG hC hBoundAt4 hX
  have h2 := hA X hX
  simp only [MetricCone3.diskFunctional]
  linarith

private lemma exists_extremal_disk (hH : holomorphicMeanValueAndMontel) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    (hE : DiscEnergyMeanValueBound) (hD : DiscRescalingEstimates) (hφ : isScaleInvariantSmooth φ) {x : ComplexVec N} {D A : ℝ} (hx : x ∈ C.periodPoints2)
    (hBoundAt4 : C.hasTangentGrowthBound x D) (hA : ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.isExtremalDisk δ φ ε x X := by
  set S := {g | ∃ X, C.IsAdmissibleDisc x X ∧ C.diskFunctional δ φ ε X = g} with hS
  have hNonzero : S.Nonempty := ⟨_, fun _ => x, is_bounded_const C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := disk_functional_le_sub_energy C δ φ (ε := ε) hG hC hBoundAt4 hA hX
    nlinarith [disk_energy_nonneg X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.IsAdmissibleDisc x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.diskFunctional δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup hNonzero (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1 hc
    refine ⟨fun z => c⁻¹ • X z, is_bounded_smul C hC hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [disk_functional_smul C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X hXSpec15 hXZeroNe4 hSeqBound3 using hseq
  set L := (D + A - M + 1) / ε with hL
  have hNormSqLe : ∀ k, diskEnergy (X k) ≤ L := by
    intro k
    have h1 := disk_functional_le_sub_energy C δ φ (ε := ε) hG hC hBoundAt4 hA (hXSpec15 k)
    have h2 := hSeqBound3 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < normSq2 x := by
    rcases (norm_sq_nonneg7 x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1 this
  have hUniformBound : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * normSq2 x ≤ normSq2 (X k z) ∧ normSq2 (X k z) ≤ Real.exp κ * normSq2 x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := NormSqHarnackBound.exists_normSq_harnack_bound (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (hXSpec15 k).1.1 (fun z hz => ((hXSpec15 k).1.2 z hz).1) (hXSpec15 k).2.2 (hNormSqLe k) z hz
    rwa [hXZeroNe4 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := hUniformBound r hr
    exact ⟨Real.sqrt (Real.exp κ * normSq2 x), fun k z hz =>
      (norm_le_sqrt_norm_sq2 _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, hYSpec, hconv⟩ :=
    VectorDiscNormalFamilies.exists_locally_uniform_subseq_discs hH X (fun k => (hXSpec15 k).1.1) hb
  have hYPeriod : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.periodPoints2 := by
    intro z hz
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := hUniformBound ‖z‖ (by simpa using hz)
    have hContNormSq : Continuous (normSq2 : ComplexVec N → ℝ) := by unfold normSq2; fun_prop
    have hExpLower : Real.exp (-κ) * normSq2 x ≤ normSq2 (Y z) :=
      ge_of_tendsto ((hContNormSq.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    refine ⟨fun h0 => ?_, fun j => ?_⟩
    · rw [h0, norm_sq_zero] at hExpLower
      have : 0 < Real.exp (-κ) * normSq2 x := by positivity
      linarith
    · have hContEval : Continuous fun y : ComplexVec N => MvPolynomial.eval y (C.eqn j) := MvPolynomial.continuous_eval _
      exact tendsto_nhds_unique ((hContEval.tendsto _).comp ht)
        (tendsto_const_nhds.congr fun k => (((hXSpec15 (σ k)).1.2 z hz).2 j).symm)
  obtain ⟨hLimit, hZeros⟩ := DiscLimitEstimates.disc_limit_and_frequent_upper_bound hG hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => hXSpec15 (σ k)) (fun k => hXZeroNe4 (σ k)) (fun k => hNormSqLe (σ k)) Y hYSpec hYPeriod hconv
  have hMLe : M ≤ C.diskFunctional δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, hkBound⟩ := ((hZeros (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := hSeqBound3 (σ k)
    have hKLeSigma : (K : ℝ) ≤ σ k := by exact_mod_cast hkBound.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, hLimit, fun Z hZMem => (le_csSup hbdd ⟨Z, hZMem, rfl⟩).trans hMLe⟩

end MetricCone3

theorem right_regularity_condition : SmallPenaltyMaximizerExistenceStep := by
  intro hH hG hC hF hE hD hT N n C δ φ x D hφ hx hBoundAt4 hBound η hη
  obtain ⟨A, hA⟩ := WeightedGreenEnergyBounds.exists_disk_functional_lower_bound hG hC hF hD hT C δ φ hφ x hBound
  have hExistsX : ∀ ε : ℝ, 0 < ε → ∃ X, C.isExtremalDisk δ φ ε x X := fun ε hε =>
    exists_extremal_disk C δ φ hH hG hC hF hE hD hφ hx hBoundAt4 hA hε
  choose! scaleOf hXe using hExistsX
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with heDef2
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hHalve : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [heDef2, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.diskFunctional δ φ (e k) (scaleOf (e k)) with haDef
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (is_bounded_const C hx)
    rwa [disk_functional_const C δ φ hF hφ _ hx] at this
  have haBound : ∀ k, a k ≤ D + A := fun k => by
    have := disk_functional_le_sub_energy C δ φ (ε := e k) hG hC hBoundAt4 hA (hXe (e k) (he k)).1
    nlinarith [disk_energy_nonneg (scaleOf (e k)), he k]
  have hIncrease : ∀ k, a k + e k / 2 * diskEnergy (scaleOf (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [haDef, MetricCone3.diskFunctional, hHalve] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have hLinearGrowth : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [hLinearGrowth m, haBound m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have heLe : e k ≤ η / 2 := by
    simp only [heDef2]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, scaleOf (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := hIncrease k
    nlinarith
  · have h1 := projective_deriv_le_of_bounded C hG hC hBoundAt4 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (disk_energy_nonneg (scaleOf (e k)))
    simp only [haDef, MetricCone3.diskFunctional] at h2
    linarith

end ArithmeticCore.Hyperbolic2
