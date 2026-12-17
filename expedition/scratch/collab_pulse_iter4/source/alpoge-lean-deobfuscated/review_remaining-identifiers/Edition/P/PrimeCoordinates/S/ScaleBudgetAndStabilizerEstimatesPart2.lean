/- Reading edition
Defines small moduli, establishes budget and coordinate approximation bounds, controls
tower norms, and constructs rational approximations to partition sums and stabilizer
projections.
-/

module
public import P.PrimeCoordinates.S.ScaleFilterRationalApproximationGoalsPart2
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescentPart2
import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleBoundsAndPowerEstimatesPart2
public import P.PrimeCoordinates.S.ScaleRegimeBoxLiftConditionsPart2
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximationPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
namespace ScaleBounds3
variable {s : Sc} (h : ArithmeticCore.Scales.ScaleBounds3 s)
include h
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.lambdaNNReal : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lam_pos.le
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.rho2 (r : ℕ) : ((ArithmeticCore.Scales.rho2 s) r : ℝ) = (ArithmeticCore.Scales.constT s) ^ r := Real.coe_toNNReal _ (pow_pos h.t_pos r).le
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.scaleEta_pos_le_one : 0 < (ArithmeticCore.Scales.etaOfScale s) ∧ (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := ⟨h.errorBound_pos 2, h.errorBound_antitone (Nat.zero_le 2)⟩
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.upperScaleNN_le_two_mul : (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.scaleEta_pos_le_one
  have := h.eventually_lam_pos
  rw [upperScaleNN, upperWindow, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.variance_le_two : dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ (ArithmeticCore.Scales.etaOfScale s) := by
  obtain ⟨h₀, h₁⟩ := h.scaleEta_pos_le_one
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end ScaleBounds3
def _root_.ArithmeticCore.Scales.Small2 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (ArithmeticCore.Scales.constT s) ^ 2
theorem _root_.ArithmeticCore.Scales.eventually_small_budget (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k ≤ 2 * n + 51, ArithmeticCore.Scales.Small2 s (s.budget n C₀ k) :=
  ArithmeticCore.Scales.eventually_log_pow_add_two_bound n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.ArithmeticCore.Scales.eventually_sizeParams_integerLift (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k l, 1 ≤ k →
    SizeParams s n C₀ (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [ArithmeticCore.Scales.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_one_le_base n (C₀ := C₀) (by omega)] with s hConstantCase2 hb k l hk
  refine hConstantCase2 _ _ (le_trans ?_ (budget_mono2 hb hk)) (nondegenerate_coord2 (s.two_le_budget n C₀ k) l)
  simp [Sc.budget]
theorem _root_.ArithmeticCore.Scales.eventually_coord_primePowerApprox (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k l, 1 ≤ k → ∀ p : PowerOfTwoConstraints C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [ArithmeticCore.Scales.eventually_sizeParams_integerLift n h₀,
    ArithmeticCore.Scales.eventually_exists_prime_power_approx] with s hConstantCase2 hat k l hk using hat (hConstantCase2 k l hk)
theorem _root_.ArithmeticCore.Scales.eventually_tower_norm_le_one (n : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
    (T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)), ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (T.G j E) ≤ 1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    ArithmeticCore.Scales.eventually_log_power_absorption n 0 0 (ArithmeticCore.Scales.le_T (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (normOf_nonneg _), (T.G_norm_sq_and_gaussian_moments j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ j * (ArithmeticCore.Scales.invLogPow s) 2 := mul_le_mul_of_nonneg_left hs.variance_le_two (Nat.cast_nonneg _)
    _ ≤ n * (ArithmeticCore.Scales.invLogPow s) 1 := mul_le_mul hj' (hs.errorBound_antitone one_le_two) (hs.errorBound_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [ArithmeticCore.Scales.invLogPow] using hn
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
end Cone
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.exists_rat_partition_sum_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : 3 * c + 10 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (u : A.M.F) (R D : ℝ),
    Uniform2 W → ArithmeticCore.Scales.Small2 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (ArithmeticCore.Scales.constT s) ^ 2 + 1) (D + s.lam ^ C') ∧ norm2 v ≤ norm2 u + s.lam * (ArithmeticCore.Scales.constT s) / 20 + 2 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J => dist (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, hScale40, hF⟩ := ArithmeticCore.Scales.exists_rat_approx_partitionElement hA 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hConst7, hMeasurable2⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction hA h₀ (c + 2) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    hF,
    hMeasurable2,
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (C₁ + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))] with s hs hF hMeasurable2 hIndexJ q _ W u R D hW hq hu hR hD
  clear hBeLower2 hScale40 hConst7
  have hH : 400 * H W ≤ (ArithmeticCore.Scales.constT s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFSpec, hEntropyLe⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have hSmul2 := hFSpec.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hSmul2
  have hl := hs.eventually_lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hWitness, hNormV, red⟩ := hMeasurable2 u _ _ _ _ _ hu hSmul2 (hR.trans (hs.twice_pow_le (by omega)))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * (ArithmeticCore.Scales.constT s) ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hWitness.mono le_rfl ?_, ?_, red.mono (hs.exceptionRate_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.add_lam_pow_le_of_lt (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hPartitionLe : norm2 (partitionValue A.toEquivariantModel W) ≤ (ArithmeticCore.Scales.constT s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [normFromZero_partitionElement_sq hW.1]; linarith) (by positivity) |>.2
    have hSmulNormLe : norm2 (s.lambdaNNReal • F) ≤ s.lam * ((ArithmeticCore.Scales.constT s) / 20 + s.invLambdaPow 1) := by
      rw [normOf_smul, hs.lambdaNNReal]
      gcongr
      linarith [norm_le_norm_add_dist F (partitionValue A.toEquivariantModel W)]
    linarith [norm_le_norm_add_dist v (u ⊞₂ s.lambdaNNReal • F), norm_box_le_add u (s.lambdaNNReal • F), hs.exceptionRate_le_one (c + 2), hs.lam_mul_exceptionRate_one]
  · have hReduceDist : dist (A.restrictValue p.1 (s.lambdaNNReal • F)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← reduce_partitionElement p.1 hW.1, ← hs.lam_mul_exceptionRate_one]
      gcongr
      exact (lipschitz_reduce p.1 _ _).trans hEntropyLe
    have := dist_box_eq_of_compatible (A.restrictValue p.1 u) (A.restrictValue p.1 (s.lambdaNNReal • F)) (A.restrictValue p.1 u) (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ A.restrictValue p.1 (s.lambdaNNReal • F))
      (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W), hs.exceptionRate_le_one (c + 2)]
theorem _root_.ArithmeticCore.Scales.exists_rat_stabilizerProj_approx (r k c : ℕ) (hk : 1 ≤ k)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : r + 1 ≤ ArithmeticCore.Scales.logT.al) (hBeLower2 : 30 * k + 79 ≤ ArithmeticCore.Scales.logT.be) (hCLe20 : c + 3 * k + 17 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ)
    {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → Uniform2 W → ArithmeticCore.Scales.Small2 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p =>
      dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj Z ((ArithmeticCore.Scales.rho2 s) r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W))) ≤
        (ArithmeticCore.Scales.constT s) ^ r * dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo p)) + 3) := by
  obtain ⟨C₁, hScale40, hMeasurable2⟩ := ArithmeticCore.Scales.exists_rat_partition_sum_approx hA h₀ (k + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hConst7, hCBound⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) hA h₀ (k + 1) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    hMeasurable2,
    hCBound,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 4 r (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (c + C₁ + 2) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))]
    with s hs hMeasurable2 hCBound hr hIndexJ 𝒮 Γ Z q _ W y yo hDataZ hW hq hy
  clear hAlBound2 hBeLower2 hCLe20 hScale40 hConst7
  have hSmul := hy.smul hA ((ArithmeticCore.Scales.rho2 s) r)
  rw [hs.rho2] at hSmul
  have weight : ∀ m, 4 * ((ArithmeticCore.Scales.constT s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.eventually_lam_pos m).le
  have hrange : (ArithmeticCore.Scales.constT s) ^ r * s.lam ^ k + s.lam * (ArithmeticCore.Scales.constT s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ k + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hPowSumLe : (ArithmeticCore.Scales.constT s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.twice_pow_le (show c + 1 ≤ c + C₁ + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_lam_pow (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.twice_pow_le (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (ArithmeticCore.Scales.constT s) ^ 2 := mul_pos hs.eventually_lam_pos (pow_pos hs.t_pos 2)
  obtain ⟨v, hWitness, -, hvBound⟩ := hMeasurable2 W _ _ _ hW hq hSmul (by linarith) (by linarith [hs.one_le_lam_pow C₁])
  obtain ⟨w, hw, -, hWBound⟩ := hCBound 𝒮 Z v _ _ (fun p => (ArithmeticCore.Scales.rho2 s) r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) hDataZ hWitness (by linarith)
    (by linarith [hs.J_le_twice_sq])
  refine ⟨w, hw.mono hrange ?_, (hvBound.conj2 hWBound).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hPowSumLe _).trans (hs.add_lam_pow_le_of_lt (by omega) (by omega))
  · linarith [hs.exceptionRate_antitone (show 1 ≤ k + 1 by omega)]
  · have := dist_box_eq_of_compatible (A.restrictValue p.1 ((ArithmeticCore.Scales.rho2 s) r • y)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ((ArithmeticCore.Scales.rho2 s) r • (𝒮 p).shiftIncrement (yo p))
      (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.rho2, ← ArithmeticModel.reduce_smul] at this
    have hEval : (𝒮 p).shiftIncrement ((ArithmeticCore.Scales.rho2 s) r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) =
        (ArithmeticCore.Scales.rho2 s) r • (𝒮 p).shiftIncrement (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W := by
      rw [ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_partitionElement _ hW.1]
    have h₂ := hp.2
    rw [hEval] at h₂
    linarith [hp.1, hs.exceptionRate_le_one (k + 1), dist_triangle (A.restrictValue p.1 v)
      (A.restrictValue p.1 ((ArithmeticCore.Scales.rho2 s) r • y) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ((ArithmeticCore.Scales.rho2 s) r • (𝒮 p).shiftIncrement (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W)]
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
