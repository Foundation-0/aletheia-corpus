/- Reading edition
Proves rescaling invariance of disc energy and the penalized functional, then combines
derivative and energy bounds to establish existence of an extremal disc.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.N.NormalFamiliesOfVectorValuedDiscs
import P.Hyperbolicity.N.NormSquareHarnackComparison
import P.Hyperbolicity.W.WeightedGreenEnergyLowerBound
import P.Hyperbolicity.E.ExtremalDiskLimitEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private lemma sq_norm_nonneg2 (v : ComplexVec N) : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_sqrt_sq_norm (v : ComplexVec N) : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ normSq2 v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma sq_norm_smul (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma sq_norm_zero : normSq2 (0 : ComplexVec N) = 0 := by simp [normSq2]

private lemma disc_energy_nonneg2 (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (sq_norm_nonneg2 _) (sq_norm_nonneg2 _)

private lemma projective_form_smul_both (hG : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) {c : ℂ} (hc : c ≠ 0) :
    projectiveMetricSq (c • y) (c • V) = projectiveMetricSq y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_const_smul_disc {X : ℂ → ComplexVec N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

private lemma prelim_valid_smul (hP : PairFrameProperties) {x : ComplexVec N} {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X)
    {c : ℂ} (hc : c ≠ 0) : C.IsAdmissibleDisc x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have hNonzero : normSq2 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have hNormSqNe2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_disc hd c hz, sq_norm_smul]
  field_simp

private lemma disc_energy_smul {X : ℂ → ComplexVec N} (hX : C.toPair.IsSmoothFormDisk X) {c : ℂ} (hc : c ≠ 0) :
    diskEnergy (fun z => c • X z) = diskEnergy X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have hNonzero : normSq2 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have hNormSqNe2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_const_smul_disc hX.1 c hz, sq_norm_smul]
  field_simp

private lemma disc_functional_smul (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} (hX : C.toPair.IsSmoothFormDisk X)
    {c : ℂ} (hc : c ≠ 0) : C.weightedGreenEnergy δ φ (fun z => c • X z) = C.weightedGreenEnergy δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_const_smul_disc hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma penalized_functional_smul (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) (ε : ℝ) {X : ℂ → ComplexVec N}
    (hX : C.toPair.IsSmoothFormDisk X) {c : ℂ} (hc : c ≠ 0) : C.diskFunctional δ φ ε (fun z => c • X z) = C.diskFunctional δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [MetricCone3.diskFunctional, disc_functional_smul C δ φ hF hφ hX hc, disc_energy_smul C hX hc, deriv_const_smul_disc hX.1 c h0,
    projective_form_smul_both hG (hX.2 0 h0).1.1 _ hc]

private lemma prelim_valid_const {x : ComplexVec N} (hx : x ∈ C.openLocus) : C.IsAdmissibleDisc x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [normSq2]⟩

private lemma penalized_functional_const (hF : FormRepresentationInput) (hφ : isScaleInvariantSmooth φ) (ε : ℝ) {x : ComplexVec N} (hx : x ∈ C.periodPoints2) :
    C.diskFunctional δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have hAtZero : C.tripleForm δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [realQuadraticForm]
  simp [MetricCone3.diskFunctional, MetricCone3.weightedGreenEnergy, diskEnergy, projectiveMetricSq, normSq2, hAtZero]

private lemma prelim_valid_derivative_bound (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) {x : ComplexVec N} {D : ℝ} (hPairBound17 : C.toPair.hasTangentGrowthBound x D)
    {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X) : projectiveMetricSq (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hBasepoint : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hBasepoint hc
  have hdisc : C.toPair.IsSmoothFormDisk fun z => c⁻¹ • X z := (prelim_valid_smul C hP hX (inv_ne_zero hc0)).1
  have h := hPairBound17 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_const_smul_disc hd.1 _ h0] at h
  have he : projectiveMetricSq (X 0) (deriv X 0) = projectiveMetricSq x (c⁻¹ • deriv X 0) := by
    rw [← projective_form_smul_both hG hBasepoint (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end MetricCone3

section MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

private lemma penalized_functional_le_sub_energy (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) {x : ComplexVec N} {D A ε : ℝ} (hPairBound17 : C.toPair.hasTangentGrowthBound x D)
    (hA : ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X) {X : ℂ → ComplexVec N} (hX : C.IsAdmissibleDisc x X) :
    C.diskFunctional δ φ ε X ≤ D + A - ε * diskEnergy X := by
  have h1 := prelim_valid_derivative_bound C hG hP hPairBound17 hX
  have h2 := hA X hX
  simp only [MetricCone3.diskFunctional]
  linarith

private lemma exists_extremal_disc (hH : holomorphicMeanValueAndMontel) (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) (hF : FormRepresentationInput)
    (hE : DiscEnergyMeanValueBound) (hD : DiscRescalingEstimates) (operatorModel : RegularDiskLimitClosure) (hφ : isScaleInvariantSmooth φ) {x : ComplexVec N} {D A : ℝ} (hx : x ∈ C.openLocus)
    (hPairBound17 : C.toPair.hasTangentGrowthBound x D) (hA : ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.isExtremalDisk δ φ ε x X := by
  set S := {g | ∃ X, C.IsAdmissibleDisc x X ∧ C.diskFunctional δ φ ε X = g} with hS
  have hNonzero : S.Nonempty := ⟨_, fun _ => x, prelim_valid_const C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := penalized_functional_le_sub_energy C δ φ (ε := ε) hG hP hPairBound17 hA hX
    nlinarith [disc_energy_nonneg2 X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.IsAdmissibleDisc x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.diskFunctional δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup hNonzero (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, prelim_valid_smul C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [penalized_functional_smul C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X hConvex9 hBasepoint hSeqBound3 using hseq
  set L := (D + A - M + 1) / ε with hL
  have hNormSqLe : ∀ k, diskEnergy (X k) ≤ L := by
    intro k
    have h1 := penalized_functional_le_sub_energy C δ φ (ε := ε) hG hP hPairBound17 hA (hConvex9 k)
    have h2 := hSeqBound3 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < normSq2 x := by
    rcases (sq_norm_nonneg2 x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have hUniformBound : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * normSq2 x ≤ normSq2 (X k z) ∧ normSq2 (X k z) ≤ Real.exp κ * normSq2 x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := NormSqHarnackBound.exists_normSq_harnack_bound (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (hConvex9 k).1.1 (fun z hz => ((hConvex9 k).1.2 z hz).1.1) (hConvex9 k).2.2 (hNormSqLe k) z hz
    rwa [hBasepoint k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := hUniformBound r hr
    exact ⟨Real.sqrt (Real.exp κ * normSq2 x), fun k z hz =>
      (norm_le_sqrt_sq_norm _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, hYSpec, hconv⟩ :=
    VectorDiscNormalFamilies.exists_locally_uniform_subseq_discs hH X (fun k => (hConvex9 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hYNonzero : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz hYzZero
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := hUniformBound ‖z‖ (by simpa using hz)
    have hContNormSq : Continuous (normSq2 : ComplexVec N → ℝ) := by unfold normSq2; fun_prop
    have hExpLower : Real.exp (-κ) * normSq2 x ≤ normSq2 (Y z) :=
      ge_of_tendsto ((hContNormSq.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [hYzZero, sq_norm_zero] at hExpLower
    have : 0 < Real.exp (-κ) * normSq2 x := by positivity
    linarith
  have hYAtZero : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [hBasepoint] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hSmoothDisk : C.toPair.IsSmoothFormDisk Y :=
    operatorModel N n C.toPair (fun k => X (σ k)) Y (fun k => (hConvex9 (σ k)).1) hconv hYNonzero (hYAtZero ▸ hx)
  obtain ⟨hDiskLimit, hFrequentBound⟩ := DiskLimitEstimates.admissible_limit_and_frequently_le hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => hConvex9 (σ k)) (fun k => hBasepoint (σ k)) (fun k => hNormSqLe (σ k)) Y hSmoothDisk hconv
  have hMLe : M ≤ C.diskFunctional δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, hkBound⟩ := ((hFrequentBound (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := hSeqBound3 (σ k)
    have hKLeSigma : (K : ℝ) ≤ σ k := by exact_mod_cast hkBound.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, hDiskLimit, fun Z hZMem => (le_csSup hbdd ⟨Z, hZMem, rfl⟩).trans hMLe⟩

end MetricCone3

theorem right_regularity_condition : SmallPenaltyMaximizerExistenceStep := by
  intro hH hG _ hE hP hF hD hT operatorModel N n C δ φ x D hφ hx hPairBound17 hHeightAux η hη
  obtain ⟨A, hA⟩ :=
    WeightedGreenEnergyLowerBound.weighted_green_energy_bounded_below hG hP hF hD hT C δ φ hφ x hHeightAux
  have hExistsX : ∀ ε : ℝ, 0 < ε → ∃ X, C.isExtremalDisk δ φ ε x X := fun ε hε =>
    exists_extremal_disc C δ φ hH hG hP hF hE hD operatorModel hφ hx hPairBound17 hA hε
  choose! scaleOf hXe using hExistsX
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with heDef2
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hHalve : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [heDef2, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.diskFunctional δ φ (e k) (scaleOf (e k)) with haDef
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (prelim_valid_const C hx)
    rwa [penalized_functional_const C δ φ hF hφ _ hx.1] at this
  have hABound : ∀ k, a k ≤ D + A := fun k => by
    have := penalized_functional_le_sub_energy C δ φ (ε := e k) hG hP hPairBound17 hA (hXe (e k) (he k)).1
    nlinarith [disc_energy_nonneg2 (scaleOf (e k)), he k]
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
    linarith [hLinearGrowth m, hABound m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have heLe : e k ≤ η / 2 := by
    simp only [heDef2]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, scaleOf (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := hIncrease k
    nlinarith
  · have h1 := prelim_valid_derivative_bound C hG hP hPairBound17 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (disc_energy_nonneg2 (scaleOf (e k)))
    simp only [haDef, MetricCone3.diskFunctional] at h2
    linarith

end ArithmeticCore.Hyperbolic2.Log2
