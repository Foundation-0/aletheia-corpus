/- Reading edition
Combines analytic continuation, adic lifting, exponential decay and subspace estimates to
prove the explicit statement that finitely many bounded spanned forms satisfy a nontrivial
complex linear relation.
-/

import P.PureShimura.M.ModularFormWeightedNormAlgebra
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.U.UniformisationStatementVariants
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open scoped BoundedContinuousFunction
theorem linear_relation_of_span_explicit_holds : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → SubdataAndModularForms.InvariantFormDimensionBound → productApproxExpDecayExplicit → MultiplierExistenceExplicitStatement → ZilberPink3 → linearRelationOfSpanExplicit := by
  intro hIdem hExistence hExistsOffset hSetAux hSubspaceEstimate η hη D₀ y₀ t₀ hEstimate n
  obtain ⟨constA, hOffsetSpec, -, hA⟩ := hExistsOffset η hη D₀ y₀ t₀ hEstimate n
  obtain ⟨constL, hExponentSpec, -, hL⟩ := hSetAux D₀ y₀ t₀ hEstimate n
  obtain ⟨constM, hM⟩ := hExistence D₀ hEstimate.chartData2.1 n
  obtain ⟨c, hALeC, hLLeC, hc⟩ := PureShimuraBounds2.WeightedTensor.of_exists <| show ∃ c : ℕ, constA ≤ c ∧ constL ≤ c ∧ 3 * (constA + (constL + (constM + n + 1)) * constA) +
      2 * (5 ^ constA * 3 ^ ((constL + (constM + n + 1)) * constA) * ((constL + (constM + n + 1)) * constA + 1).factorial) + 1 ≤ c from
    ⟨3 * (constA + (constL + (constM + n + 1)) * constA) + 2 * (5 ^ constA * 3 ^ ((constL + (constM + n + 1)) * constA) *
      ((constL + (constM + n + 1)) * constA + 1).factorial) + 1 + constA + constL, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ N z f hk hk₀ hB hSpan hf
  have hΓ : Γ ≤ D.level2 3 := hYSpec.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := hIdem D
  have hGrowthPos : ∀ y ∈ D.X, 0 < blockMinGram D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have hTwoLeSum : 2 ≤ X + Y + 2 := by omega
  have hCLtTwoPow : c < 2 ^ c := Nat.lt_two_pow_self
  have hTwoPowLeSumPow : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left hTwoLeSum c
  have hOffsetLeKZero : constA ≤ k₀ := by omega
  have hXPowLeKZero : (X + 2) ^ constL ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) constL) (Nat.pow_le_pow_right (by omega) hLLeC)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, hUZeroSpec, hUZeroAux, hUZeroBound⟩ := hL D ι X t hDimX hn hBC hExistsE B k₀ hXPowLeKZero
  have hUZeroCoeffSpace : coefficientSpace D Γ 1 k₀ u₀ := coefficientSpace_mono_subgroup hUZeroSpec.1 hΓ
  have hde : domainComplexDimension D ≤ n := by
    unfold domainComplexDimension complexDimension2
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ constM * Y * (k₀ + k + 1) ^ domainComplexDimension D := ⟨_, rfl⟩
  try have hWeightEq14 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hd₀
  have hDZeroPowBound : d₀ ≤ (X + Y + k + k₀ + 2) ^ (constM + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ constM ≤ (X + Y + k + k₀ + 2) ^ constM := Nat.pow_le_pow_left (by omega) constM
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ domainComplexDimension D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ constM * Y * (k₀ + k + 1) ^ domainComplexDimension D ≤ (X + Y + k + k₀ + 2) ^ constM * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (constM + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ constL := ⟨_, rfl⟩
  try have hWeightEq14 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hP
  have hOneLeB : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have hLogDZeroAddTwoNonneg : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have hWeightEq14 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hκ
  have hPAddLogLeKappa : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have hKappaUpper : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ constL + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 hLogDZeroAddTwoNonneg)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ constA ≤ B := by
    have := exponent_pow_le_bound (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y constA constL (constM + n + 1) c (by omega) (by omega) (by omega)
      hDZeroPowBound (by omega) hc hB hKappaUpper
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F hDimX hn hBC hYSpec h1 h2
  have hCombinationPowC : ∀ a, ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ c) k (linearCombFamily f a) := fun a => projTorusParam_linear_comb (fun j => (hf j).1) a
  have hCombinationPowOffset : ∀ a, ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ constA) k (linearCombFamily f a) :=
    fun a => projTorusParam_antitone2 (hCombinationPowC a) (Nat.pow_le_pow_right hB1 hALeC)
  have hFNormLeOne : ∀ j i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold normBoundedBy everyAtom at this; exact this
  have hCombinationNormLeSum : ∀ a i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (linearCombFamily f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => normFromZero_sum_le a (fun j => f j i l) y (fun j => hFNormLeOne j i l hl y hy)
  have hCombinationCoeffSpace : ∀ a i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → coefficientSpace D Γ l k (linearCombFamily f a i l) := by
    intro a i l y hl hy
    have h := hCombinationPowC a
    unfold ReducedPositionData everyAtom at h
    unfold coefficientSpace
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conj_eq_of_commute hcomm] at e
  have hCombinationBound : ∀ a i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → ∀ M : ℝ,
      (∀ y' ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * linearCombFamily f a i l) y' ≤ M) →
        norm2 D k (linearCombFamily f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have hNormImageNonempty : (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact hCombinationNormLeSum a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (hUZeroBound Γ Y k (linearCombFamily f a i l) _ i l hYSpec hl (hCombinationCoeffSpace a i l y hl hy)).2 hk
      (isLUB_csSup hNormImageNonempty hbdd)
    calc norm2 D k (linearCombFamily f a i l) y ≤ sSup (norm2 D k (linearCombFamily f a i l) '' IsTrivialOn D (realSquareMatrix l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : FixedPointTriple D t B), ‖weightedEval (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_weightedEval]
    show norm2 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [normFromZero_mul3]
    have a1 := hUZeroAux _ (mem_domain_of_mem_fixedSet2 p.2.2)
    have a2 := hFNormLeOne j _ _ p.2.1 _ p.2.2
    have a3 := normFromZero_nonneg2 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have hUZeroPointSpec := normFromZero_nonneg2 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (FixedPointTriple D t B →ᵇ ℂ),
      g = fun j => weightedEvalBounded (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have hCombinationPointSpec : ∀ (a : Fin (N + 1) → ℂ) (p : FixedPointTriple D t B),
      (∑ j, a j • g j) p = weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, weightedEvalBounded_apply, weightedEval, linearCombFamily, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (FixedPointTriple D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = weightedEval (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', coefficientSpace_add2 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold weightedEval; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, coefficientSpace_zero2, fun p => by simp [weightedEval]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, coefficientSpace_smul2 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold weightedEval; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hMemVIff : ∀ φ, φ ∈ V ↔ ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = weightedEval (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have hRankVLeMin : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, coefficientSpace D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : FixedPointTriple D t B →ᵇ ℂ) p = weightedEval (k₀ + k) (fun _ _ => w) p := fun φ => (hMemVIff _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : FixedPointTriple D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(blockMinGram D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold weightedEval; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_domain_of_mem_fixedSet2 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => hSpan.2 _ (hW φ).1
    choose b hb using hb
    have hBLinearIndependent : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := hBLinearIndependent.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (FixedPointTriple D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have hApproxInV : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have hCombinationNormLeM : ∀ i l y, HasCompatibleGaloisLift D B (t i) l → y ∈ IsTrivialOn D (realSquareMatrix l) → norm2 D k (linearCombFamily f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hCombinationBound a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (mkFixedPointTriple i l y' hl hy')
      rw [hCombinationPointSpec, norm_weightedEval] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have hCombinationSmulEq : ∀ i l, linearCombFamily f a i l = (m : ℂ) • linearCombFamily f a' i l := by
      intro i l; funext y
      have hMComplexNeZero : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [linearCombFamily, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hNormMEq : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hNormalizedBound : normBoundedBy D t B k (linearCombFamily f a') 1 := by
      unfold normBoundedBy everyAtom; intro i l hl y hy
      have h1 := hCombinationNormLeM i l y hl hy
      rw [hCombinationSmulEq, normFromZero_smul3, hNormMEq] at h1
      nlinarith [normFromZero_nonneg2 D k (linearCombFamily f a' i l) y]
    obtain ⟨v', hv', hVPrimeApprox⟩ := hA D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ κ (linearCombFamily f a') u₀ hOffsetLeKZero hBA (hCombinationPowOffset a')
      hNormalizedBound hUZeroCoeffSpace hUZeroAux
    unfold normBoundedBy everyAtom at hVPrimeApprox
    have hExpNegKappaLeOne : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : FixedPointTriple D t B, ‖weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p -
        weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (hCombinationSmulEq p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p - weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a' i l - v') p := by
        unfold weightedEval
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(blockMinGram D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, hNormMEq, norm_weightedEval]
      exact mul_le_mul_of_nonneg_left (hVPrimeApprox _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : FixedPointTriple D t B, ‖weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [hCombinationPointSpec] at h2
      have h3 := norm_sub_norm_le (weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p)
        (weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (weightedEval (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (hMemVIff _).mpr ⟨(m : ℂ) • v', coefficientSpace_smul2 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, weightedEvalBounded_apply, hCombinationPointSpec]
      exact hdiff p
    have hMinAddTwoLe : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have hDZeroAddTwoPos : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have hExpProdLeInv : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log hDZeroAddTwoPos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - weightedEvalBounded (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul hMinAddTwoLe hnorm (norm_nonneg _) hDZeroAddTwoPos.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hExpProdLeInv hDZeroAddTwoPos.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ hDZeroAddTwoPos.ne', one_mul]
  have hSubspaceBound := hSubspaceEstimate (FixedPointTriple D t B →ᵇ ℂ) U V (min N d₀) hRankVLeMin hApproxInV
  have hGNotLinearIndependent : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have hGIndependentInU : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := hGIndependentInU.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans hSubspaceBound
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hGNotLinearIndependent
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold everyAtom
  intro i l hl y hy
  have hProductNormNonpos : ∀ y' ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * linearCombFamily f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (mkFixedPointTriple i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [hCombinationPointSpec] at h1
    have h2 := norm_weightedEval (k₀ + k) (fun i l => u₀ * linearCombFamily f a i l) (mkFixedPointTriple i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hCombinationBound a i l y hl hy 0 hProductNormNonpos
  rw [mul_zero] at h1
  have h2 : norm2 D k (linearCombFamily f a i l) y = 0 := le_antisymm h1 (normFromZero_nonneg2 _ _ _ _)
  unfold norm2 at h2
  have hsq : 0 < √(blockMinGram D y ^ k) := Real.sqrt_pos.mpr (pow_pos (hGrowthPos y (mem_domain_of_mem_fixedSet2 hy)) k)
  have h3 : ‖linearCombFamily f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [linearCombFamily, Finset.sum_apply] using h3
end PureShimura2.ModularFunctionBounds
