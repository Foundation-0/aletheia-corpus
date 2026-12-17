/- Reading edition
Establishes effective growth estimates for bounded function families transferred to nearby
points, a Schwarz-type lemma using a finite vanishing set in the complex unit ball, and an
assembled core estimate.
-/

import P.PureShimura.N.NormalizedFormsAndDimensionCounting
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.U.UniformSpreadGainStatement
import P.SpecialPoints.H.HolomorphicGridVanishingEstimates
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open Siegel2.FrobeniusProjectiveFiltration
open Siegel2 (ex)
variable {D : Datum2} {M k : ℕ} {f : Vec2 D.n ℝ → ℂ} {x y : Vec2 D.n ℝ}
theorem exists_spread_point_norm_bound (uniformSpreadGain_holds : PureShimuraBounds2.W.LocalChart.UniformSpreadGainStatement) (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (bounds_pull : EmbeddingConjugacy) (nd : IsGenericPair) {D₀ : Datum2} (s₀ : isIrreducibleDatum D₀) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) ι (X Z k : ℕ) f, isIrreducibleDatum D →
    D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < k → f ∈ D.polynomialGrowthFunctions → (∀ y ∈ D.X, norm2 D k f y ≤ 1) → ∀ x, IsReduced2 D Z x →
      ∃ y, IsReduced2 D ((X + 2) ^ c) y ∧ norm2 D k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D k f y := .up (.ofA (j := 892) (norm_propagation_bound cn tr bounds_pull nd s₀ n) fun R _ s =>
  ⟨PureShimuraBounds2.A 892 R, le_refl (PureShimuraBounds2.A 892 R), PureShimuraBounds2.W.LocalChart.norm_propagation_bound uniformSpreadGain_holds (PureShimuraBounds2.WeightedTensor.datum_bound_iff.1 s.1) s.2 s₀⟩)
theorem exists_vanishing_set_schwarz_bound (hGrowth10 : Siegel2.AnalyticRigidity) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, PureShimuraBounds2.WeightedTensor.EquivariantExponentBounds.exists_finite_vanishing_test_on_ball n⟩
theorem core_estimate_of_auxiliary_results (uniformSpreadGain_holds : PureShimuraBounds2.W.LocalChart.UniformSpreadGainStatement) (ch : N.BoundedFrobeniusPrime) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (guardedPhi : SideFactorFamily) (rowSchedule : boundedFormsVanishAtCusps) (co : FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hGrowth10 : Siegel2.AnalyticRigidity) : DimensionBoundReduction := by
  intro tr hAux _ nu hl bounds_pull exceptionRate coeffDerivation nd selectByKeyOrder heightBound D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := exists_spread_point_norm_bound uniformSpreadGain_holds cn tr bounds_pull nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := exceptionRate n
  obtain ⟨cFive, hCFiveSpec⟩ := coeffDerivation n
  obtain ⟨c₆, hCSixSpec⟩ := selectByKeyOrder n
  obtain ⟨hStepLo, hStepHi⟩ := heightBound n
  obtain ⟨hAckLo, hAckHi⟩ := exists_vanishing_set_schwarz_bound hGrowth10 n
  obtain ⟨chartData, hChart⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => W + (W + 3) ^ cFive := .of_dist_le2 <| show encodedChartWitness _ from by pb
  obtain ⟨e, he⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ hStepLo * hAckLo) ^ 2 * ((chartData * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .of_dist_le2 <| show encodedChartWitness _ from by pb
  refine ⟨e, fun D ι X k j f stateLabels hn quarterMin a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := quarterMin.2.2.2.2.1
  have hOneMem : D.EquivariantBasisChanges D 1 := (show castMap2 (1 : IntGL D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (D.level2 3).one_mem)
  have hOneBounded : ∀ B, 0 < B → hasBoundedDenominator B (1 : SquareMatrix D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : GradingRep D (D.level2 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn stateLabels dt 1 1 _ hOneMem (hOneBounded 1 one_pos) (trivialOn_one_eq.ge base_point_mem_domain)
  beta_reduce
  obtain ⟨u₀, u1, hUZero, hUOne⟩ := hCSixSpec D X hn stateLabels dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have hOneLt : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 hUZero hUOne hOneLt ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := hUOne y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 hOneLt) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have hRowSched := rowSchedule D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ blockMinGram D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hUZero y m) 2⟩
  obtain ⟨s, s1, s2⟩ := hStepHi D X hn stateLabels dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, LocalAlgebraicChart c₃ D 1 p (d := domainComplexDimension D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have hLtPowLog := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have hPowLogLe := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at hLtPowLog hPowLogLe
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, hESpec⟩ := hAckHi _ en (((l + 1) * chartData * c₁ + c₂ + 1) * (k + k₀))
  refine card_sq_le_of_bounds (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ hStepLo) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (chartData * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.IsAutomorphicForm 3 k fun x => ∑ i, u i * f i x := mem_coefficientSpace_iff2.1 (sum_mem_coefficientSpace (fun i => mem_of_level_three_form le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, hmSpec⟩ := exists_normalized_scalar cn (homogeneous_mul g u1) (bddAbove_normFromZero ch cn guardedPhi co (homogeneous_mul g u1) (FinitelyGeneratedOfDegree2.bounded_family_mul_homogeneous guardedPhi three_pos g hRowSched)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 hmSpec v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F stateLabels hn quarterMin K0 f1.1 f2 x (by_contra fun hNot => (hmSpec.trans_le (hCFiveSpec D X hn stateLabels dt _ 1 1 1 _ 1 F l1 hOneMem
    (mul_one _) (hOneBounded 1 one_pos) K0 (mem_of_level_three_form le_rfl f1) (fun y m => f2 y m.1) x (trivialOn_one_eq.ge m) hNot)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y hOneMem (hOneBounded _ (by omega)) (trivialOn_one_eq.ge t.1).2 (uniformSpreadGain_mono t (Nat.le_add_right _ _))
  have := compare_of_coordinate_dependence cn hAux (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => hESpec _ r d
    fun a o => by rw [intCast_mulVec_eq, v0 p hp a o, zero_mul, zero_div]) (arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [normFromZero_congruence_invariant cn f1 i t.1] at this
  refine (hmSpec.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (pow_mul_half_pow_le_half (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((hChart (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left hLtPowLog.le _))
end PureShimura2.SubdataAndModularForms.J
