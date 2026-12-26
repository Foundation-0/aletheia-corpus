/- Reading edition
Proves elementary logarithm inequalities for powers of 4H and uses them to bound the
difference of adjusted degrees of two nested monotone families by their dimension gap
times a logarithmic factor.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.B.BlockTriangularJetInterpolation
public import P.Zeta.N.NodeDigitExpansionMatrices
public import P.ZeroEstimates.I.InjectiveMatrixDegreeDifferenceBound
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.M.MatrixActionMembershipCalculus

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

theorem log_four_mul_le_two_log_two_mul {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem log_four_mul_pow_le {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_four_mul_le_two_log_two_mul hH) (Nat.cast_nonneg n)

theorem exists_degree_difference_bound : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U lowerFamily : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (lowerFamily v)) → (∀ v m, lowerFamily v m ≤ U v m) →
    (∀ v m, A.Generated (U v m)) → (∀ v m, A.Generated (lowerFamily v m)) →
      |pullDegreeDefect node d b (stackJetSubspaces U) - pullDegreeDefect node d b (stackJetSubspaces lowerFamily)| ≤
        (FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily)) * (C * k * b * Real.log (2 * H)) +
          C * sizeLogCost (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U lowerFamily hinj hH hn _hb hU hU'' hle hW hWDoublePrime
  classical
  have hUGenerated : A.Generated (stackJetSubspaces U) := ArithmeticModel.generated_stack fun v => ArithmeticModel.generated_sigma_tensor2 fun m => hW v m
  have hProductGenerated : A.Generated (stackJetSubspaces lowerFamily) := ArithmeticModel.generated_stack fun v => ArithmeticModel.generated_sigma_tensor2 fun m => hWDoublePrime v m
  have hUDoublePrimeLeU : stackJetSubspaces lowerFamily ≤ stackJetSubspaces U := SubmoduleModel.Sub.pi_mono2 fun v => LocalModels.sigmaTensor_mono fun m => hle v m
  obtain ⟨hPullEq2, hPullInverse2⟩ := map_interp_and_jet_eq node hinj b hU
  obtain ⟨hPullEq, hPullInverse⟩ := map_interp_and_jet_eq node hinj b hU''
  have hPullGenerated2 : A.Generated (pull node b (stackJetSubspaces U)) := ArithmeticModel.generated_comap _ hUGenerated
  have hPullGenerated : A.Generated (pull node b (stackJetSubspaces lowerFamily)) := ArithmeticModel.generated_comap _ hProductGenerated
  have hPullLe : pull node b (stackJetSubspaces lowerFamily) ≤ pull node b (stackJetSubspaces U) := SubmoduleModel.Sub.comap_mono2 _ hUDoublePrimeLeU
  have hChartEntriesBounded : entriesBoundedBy (intMatrixCast ℚ (interpolationDigitMatrix node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := witness_entries_bounded node hH hn b x y
    simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have hTangentEntriesBounded : entriesBoundedBy (intMatrixCast ℚ (nodeJetMatrix node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := tangent_entries_bounded node hH hn b x y
    simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have hOneLeHeightPow : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have hOneLeTangentBound : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have poly_rel := ZeroEstimates.deg_sub_le_image_sub_of_injective d hUGenerated hProductGenerated hUDoublePrimeLeU (interpolationDigitMatrix node b) (witness_mul_vec_injective node hinj b) hOneLeHeightPow hChartEntriesBounded
  have hFieldBound := ZeroEstimates.deg_sub_le_image_sub_of_injective d hPullGenerated2 hPullGenerated hPullLe (nodeJetMatrix node b) (tangent_mul_vec_injective node hinj b) hOneLeTangentBound hTangentEntriesBounded
  have hChartActionEqPull : ArithmeticModel.mapIntMatrix (interpolationDigitMatrix node b) (stackJetSubspaces U) = pull node b (stackJetSubspaces U) := hPullEq2
  have hMapEqPull : ArithmeticModel.mapIntMatrix (interpolationDigitMatrix node b) (stackJetSubspaces lowerFamily) = pull node b (stackJetSubspaces lowerFamily) := hPullEq
  have hTangentActionEqU : ArithmeticModel.mapIntMatrix (nodeJetMatrix node b) (pull node b (stackJetSubspaces U)) = stackJetSubspaces U := hPullInverse2
  have hMapPullEq : ArithmeticModel.mapIntMatrix (nodeJetMatrix node b) (pull node b (stackJetSubspaces lowerFamily)) = stackJetSubspaces lowerFamily := hPullInverse
  rw [hChartActionEqPull, hMapEqPull] at poly_rel
  rw [hTangentActionEqU, hMapPullEq] at hFieldBound
  have hDimPull : FiniteRankModel.size2 (pull node b (stackJetSubspaces U)) = FiniteRankModel.size2 (stackJetSubspaces U) := by
    rw [← GeneratedSubmoduleCone.dim_commutant (tangent_mul_vec_injective node hinj b), hTangentActionEqU]
  have hDimPullDoublePrime : FiniteRankModel.size2 (pull node b (stackJetSubspaces lowerFamily)) = FiniteRankModel.size2 (stackJetSubspaces lowerFamily) := by
    rw [← GeneratedSubmoduleCone.dim_commutant (tangent_mul_vec_injective node hinj b), hMapPullEq]
  rw [hDimPull, hDimPullDoublePrime] at hFieldBound
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at poly_rel hFieldBound
  have hD : 0 ≤ FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily) := sub_nonneg.2 (FiniteRankModel.dim_mono hUDoublePrimeLeU)
  have hM : 0 ≤ sizeLogCost (6 * k * b) := sizeLogCost_nonneg _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have hChartLogBound := log_four_mul_pow_le hH (20 * k * b)
  have hTangentLogBound := log_four_mul_pow_le hH (6 * k * b)
  have hKBNonneg : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have hDimDiffChartLogLe : (FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (hChartLogBound.trans_eq ?_) hD
    push_cast
    ring
  have hDimDiffTangentLogLe : (FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (FiniteRankModel.size2 (stackJetSubspaces U) - FiniteRankModel.size2 (stackJetSubspaces lowerFamily)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (hTangentLogBound.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg hKBNonneg hL]
  unfold pullDegreeDefect
  rw [abs_le]
  constructor <;> nlinarith

end NodeDegreeBounds

end ZetaTheory.Probabilistic
