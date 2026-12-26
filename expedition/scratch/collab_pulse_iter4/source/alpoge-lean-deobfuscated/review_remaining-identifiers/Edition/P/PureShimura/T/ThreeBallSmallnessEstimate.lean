/- Reading edition
Defines and proves an explicit three-ball estimate bounding a form at a point by its
smallness on a nearby ball, using local charts and a two-constant disk estimate.
-/

import P.PureShimura.T.ThreeBallSmallnessAndMultipliers
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.S.SeparatingFormsAndNonvanishing
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.V
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration
open W (realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions approxClosure LipschitzNormBound explicitLipschitzWeightedNorm)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
def threeBallSmallnessExplicit : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), SubdataAndModularForms.IsAdmissible14 D t z → y ∈ IsTrivialOn D t → D.IsHolomorphicAtIdentity f → (∀ x ∈ IsTrivialOn D t, norm2 D k f x ≤ 1) →
  c * domainSeparation D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ IsTrivialOn D t, approxClosure D r x z → norm2 D k f x ≤ ε) →
    norm2 D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem threeBallSmallnessExplicit.to_combined_input : threeBallSmallnessExplicit  → ThreeCirclesBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance threeBallSmallnessExplicit.coe : Coe (threeBallSmallnessExplicit ) (ThreeCirclesBound ) := ⟨threeBallSmallnessExplicit.to_combined_input⟩
theorem three_ball_smallness_explicit_holds (tensor2 : ModelDimensionFormula) (nm : NumericalDomainBounds) (localCharts_of_scaled_bounds : LocalChartExistence) (degree_blockSum_ge : TwoConstantDiskEstimate) : threeBallSmallnessExplicit := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, localCharts_of_scaled_bounds n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m hmBound hy hf b hc hcAux r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z hmBound
  have hOneLeZ2 := hmBound.2.2.2
  have d0 : 0 ≤ domainSeparation D z y := domainPairMatrix_nonneg hOneLeZ2 _
  have d1 : c₁ * domainSeparation D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.jet_block_map_eq_top.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.jet_block_map_eq_top.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have mulVec_eq_zero_of_det_ne_zero : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, domainSeparation D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have hDiffOn : ∀ g, D.IsHolomorphicAtIdentity g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, hPhiProp, hPhiEq⟩ := ((tensor2 D z hOneLeZ2).1 g).1 h
    exact (hPhiProp.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (hPhiEq _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, norm2 D k f (χ ((4 * s) • a)) ≤ ‖intCast_mulVec_eq D k f z (χ ((4 * s) • a))‖ ∧
      ‖intCast_mulVec_eq D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * norm2 D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have scaled_C_zero_add_beta_le_C_zero_aux := mulVec_eq_zero_of_det_ne_zero 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have hValNonneg : 0 ≤ domainSeparation D z x := domainPairMatrix_nonneg hOneLeZ2 _
    obtain ⟨n1, hUpperLeOne, hOneLeLower, -⟩ := h0 D hn x x1 z hOneLeZ2
    have hRhoPowLeOne : rho2 D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans hUpperLeOne)
    have hOneLeScaledRho : 1 ≤ 2 ^ (16 * c₁ + c₀) * rho2 D x z := hOneLeLower.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have hOneLePow := one_le_pow₀ (n := k) hOneLeScaledRho
    have hRhoPowLeSqrt : rho2 D x z ^ k ≤ √(rho2 D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at hOneLePow
    rw [normalized_norm_eq D k f x z ((tensor2 D z hOneLeZ2).2.2.1 x x1).2.1 (norm_pos_iff.2 ((tensor2 D z hOneLeZ2).2.2.1 z hOneLeZ2).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 hRhoPowLeOne), le_mul_of_one_le_right (norm_nonneg _) (hOneLePow.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (degree_blockSum_ge m (fun s => intCast_mulVec_eq D k f z (χ ((4 * s) • a))) r _ _
    (((hDiffOn f hf).mul ((hDiffOn _ (isHolomorphic_matrixPointMap D (EntrywiseAnalyticAt.tensor2 D z))).pow k)).div_const _) hcAux r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, mulVec_eq_zero_of_det_ne_zero r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem translate_bound_assembly (cn : ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (nm : NumericalDomainBounds) (localCharts_of_scaled_bounds : LocalChartExistence) (degree_blockSum_ge : TwoConstantDiskEstimate) (torsion_coset_definable_holds : SmallPointNearFixedLocus) (left_independent_input_proof : BoundedFixedPointRepresentatives) (dec : ModularFormTailDecay) (twisted_norm_sub_bounds : explicitLipschitzWeightedNorm) (selectByKeyOrder : PeakSectionApprox)
    (local_maximum_transfer_holds : pointNormComparisonExplicit) (reduction_framework_holds : CenterConfigurationExplicitStatement) : MultiplierExistenceExplicitStatement := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨relationDegreeBound, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨compatExponent, hD⟩, ⟨auxiliaryOffset, hC⟩, ⟨cP, hP⟩, ⟨cL, hL⟩, ⟨rangeConst, -, hO⟩, cLift, -, hU⟩ :=
    reduction_framework_holds D₀ y₀ t₀ C₀ n, local_maximum_transfer_holds D₀ y₀ t₀ C₀ n, dec n, left_independent_input_proof n, separating_forms_explicit_holds selectByKeyOrder n, twisted_norm_sub_bounds n, three_ball_smallness_explicit_holds tensor2 nm localCharts_of_scaled_bounds degree_blockSum_ge n, nm n
  obtain ⟨c₁, p1⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + (W ^ cN * 2 ^ cLift + W ^ relationDegreeBound)) ^ cP + W := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨a, p2⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (cL * W + 1) * ((W + 1 + (W ^ relationDegreeBound + W ^ cN + rangeConst + 1)) ^ auxiliaryOffset + 3) ^ cP + (W + (W + 1 + W ^ relationDegreeBound) ^ compatExponent) := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  obtain ⟨c₂, hPolyBound⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun M => (3 * M * a + 1) * (rangeConst * M + 3 * M * a * (cN * M) + 2 + 1) := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, hProdB, -, hScaledBound⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ relationDegreeBound + (X + 2) ^ cN + rangeConst + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (grading_rep D)
  obtain ⟨u, u1, hLeMul, hMonodromyZero⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ cLift + (X + 2) ^ relationDegreeBound) k₀ ((insert (reindexRat ι y₀) (S.image (·.2))).filter
    (IsReduced2 D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have mulVec_eq_zero_of_det_ne_zero := (Finset.card_filter_le (insert (reindexRat ι y₀) (S.image (·.2))) (IsReduced2 D ((X + 2) ^ cN * 2 ^ cLift + (X + 2) ^ relationDegreeBound))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at hMonodromyZero
  generalize Finset.card _ = N at hMonodromyZero mulVec_eq_zero_of_det_ne_zero
  refine ⟨u, ⟨u1, _, hProdB.1, ne_zero_of_norm_bound (hMonodromyZero _ ⟨.inl rfl, spreadGain_mono hProdB (by omega)⟩)⟩, hLeMul, fun Γ Y k f C i l L hLBound h => ?_⟩
  obtain ⟨hOneLeITwo, hAlphaLe, hOneLeSecond⟩ := (hScaledBound i).2.2.2.2 B l hLBound
  refine ⟨rowSchedule cn tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec s L hOneLeITwo hOneLeSecond h (by omega) u1 hLeMul, fun candidate hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (normFromZero_nonneg _ _ _ _))⟩
  obtain ⟨g1, x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := normalized_lub_bounds hC C0
  have g := coefficientSpace_smul_general h ((C⁻¹ : ℝ) : ℂ)
  have hBoundHolds := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L hOneLeITwo hAlphaLe hOneLeSecond candidate g g1 x x1 n).trans cellsFromWires).not_gt scaled_C_zero_add_beta_le_C_zero_aux
  obtain ⟨y, hOneLeY, y2, hCubeAux⟩ := hN D ι X t s hn b E B _ k _ candidate g.1.1 i l hLBound x x1 g1 hBoundHolds
  obtain ⟨γ, hGammaAux, p, hBoundedPreds, hScalarsFormula, hEvalAdNeg, hTensor⟩ := s2 l y hOneLeITwo (denomBound_mono hOneLeSecond (by omega)) hOneLeY.2 (spreadGain_mono y2 (by omega))
  have hGammaInvMem := (D.level2 3).inv_mem hGammaAux
  have hOneLeZ2 := congruence_maps_fixedSet hGammaInvMem (inv_conj_comm hScalarsFormula) ⟨hTensor.1, hEvalAdNeg⟩
  have hScaledLeOne : rangeConst * domainSeparation D (act2 γ⁻¹ p.2) y ≤ 1 := by
    rw [((tensor2 D _ hOneLeZ2.1).2.2.1 y hOneLeY.1).2.2.1, ← distance_congruence_invariant hGammaAux, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, mul_inv_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]
    refine (mul_le_mul_of_nonneg_left hTensor.2 rangeConst.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show rangeConst ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have hMonodromyApp := hMonodromyZero p.2 ⟨.inr ⟨p, hBoundedPreds, rfl⟩, spreadGain_mono (T := (X + 2) ^ cN * 2 ^ cLift) ⟨hTensor.1, fun v o => ((theta_transform_exists_scalar hGammaAux y2).2 v o).trans (by
    have w := (hU D hn _ (arithmeticAction_mem_of_terms (isAut_unipotent_real hGammaAux) hOneLeY.1) _ hTensor.1).2.2.2.1 (countable_algebraicClosure_rat (matrixCentralizer v))
    have hTensorAux := one_add_sqrt_le_two hTensor
    have hNonnegAux := domainPairMatrix_nonneg hTensor.1 (countable_algebraicClosure_rat (matrixCentralizer v))
    rw [((tensor2 D _ hTensor.1).2.2.1 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real hGammaAux) hOneLeY.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ hNonnegAux)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← normFromZero_congruence_eq cn hGammaInvMem hTensor.1 (modular_transform_eq u1 hGammaInvMem hTensor.1)] at hMonodromyApp
  generalize act2 γ⁻¹ p.2 = z at hOneLeZ2 hScaledLeOne hMonodromyApp
  obtain ⟨M, m1, hRhoInvMul, hBound2, hFieldBound⟩ := exists_scale X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left hFieldBound a)
  have hM := hPolyBound M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) relationDegreeBound
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have hPowLeTwoJ : (cL * k₀ + 1) * (N + 2) ^ cP ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (mulVec_eq_zero_of_det_ne_zero.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have hSumLeTwoJ : X + 2 + (X + Y + (X + B + 2) ^ relationDegreeBound + k + 1 + 2) ^ compatExponent ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ relationDegreeBound + k + 1 + 2) ^ compatExponent = Z at hSumLeTwoJ hCubeAux
  generalize (N + 2) ^ cP = H at hPowLeTwoJ hMonodromyApp
  obtain ⟨m, em⟩ : ∃ m, m = rangeConst * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have hTwoPowLeExp : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg hBound2 _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have hTwoJPos : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨hZero5 hOneLeITwo, realSquareMatrix_involution hAlphaLe, hOneLeZ2.2, hOneLeZ2.1⟩ hOneLeY g.1.1 g1 hScaledLeOne (by positivity)
    ((div_le_one hTwoJPos).2 (one_le_pow₀ one_le_two)) fun x x1 scaled_C_zero_add_beta_le_C_zero_aux => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (hZero5 hOneLeITwo) (realSquareMatrix_involution hAlphaLe) u1.1.1 (by omega) (by positivity) (fun y m => hLeMul y m.1) x x1 z hOneLeZ2 scaled_C_zero_add_beta_le_C_zero_aux)).1
      have v2 := (mul_le_mul_of_nonneg_right hTwoPowLeExp (normFromZero_nonneg _ _ _ _)).trans_lt (H x x1)
      have v3 : ((cL : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * norm2 D k₀ u z := (mul_le_mul_of_nonneg_left hMonodromyApp (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowLeTwoJ) (normFromZero_nonneg _ _ _ _)))
      have hMulLe := mul_le_mul_of_nonneg_left v1 hTwoJPos.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ hTwoJPos.ne', mul_sub] at hMulLe
      have hMulLeRight := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * norm2 D k₀ u x by linarith) (normFromZero_nonneg D k f x)
      rw [normFromZero_inv_smul C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [normFromZero_mul, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (rangeConst * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (scaled_C_zero_add_beta_le_C_zero_aux.trans_le (hCubeAux.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (normFromZero_nonneg _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) hSumLeTwoJ
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end PureShimura2.ModularFunctionBounds.V
