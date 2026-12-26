/- Reading edition
Defines bounded grid approximations, establishes their existence for scaled sums of
rational inputs, and controls degrees and reductions of orbit interpolations.
-/

module
public import P.PrimeCoordinates.I.IntegralOrbitInterpolationEstimates
public import P.PrimeCoordinates.S.SamplingCollisionsAndPrimeSpacedPairs
public import P.PrimeCoordinates.F.ForwardStepScaleAndSampleBounds
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleOrbitInterpolationSizeBounds
public import P.PrimeCoordinates.F.ForwardStepGridAndOrbitEstimates

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
variable [ArithmeticCore.Scales.logT]
open MetricCone GenericFiberSampling
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}
structure _root_.ArithmeticCore.Scales.GridApproximation (d : DegreeTheory A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s) ≤ r * s.exceptionRateNNReal 16
  high : (r : ℝ) * s.exceptionRateNNReal 16 ≤ R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s) + s.invLambdaPow 16
  fin : A.isFiniteBasic z₀
  discreteBounded : IsDiscreteBounded z₀ (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.firstMoment| ≤ 2 * s.invLambdaPow 16
  dist_le : dist z₀ (y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • G) ≤ 3 * s.invLambdaPow 16
  red : ForMostGoodPrimes (s.invLambdaPow 16) fun p : PrimeInDyadicInterval C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.invLambdaPow 16
theorem _root_.ArithmeticCore.Scales.exists_grid_approximation2 (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower2 : c + 2 ≤ ArithmeticCore.Scales.logT.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((ArithmeticCore.Scales.tOfScale s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, ArithmeticCore.Scales.GridApproximation d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', hCMem, box⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction hA h₀ 16 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    ArithmeticCore.Scales.eventually_le_log 5 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 2 (c + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s box ht hl hRange2 hIndexJ hJ₁ anti y G R D hy hG hR hD
  clear hBeLower2 hCMem
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := ArithmeticCore.Scales.upperScaleNN_le_two_mul (zero_le_one.trans l₁) (by linarith)
  have hLamMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have hJLeCube : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) * ((ArithmeticCore.Scales.tOfScale s) + 1) ≤ 2 * s.lam * ((ArithmeticCore.Scales.tOfScale s) + 1) := by gcongr
  have hLamBound : 2 * s.lam * ((ArithmeticCore.Scales.tOfScale s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((ArithmeticCore.Scales.tOfScale s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, hBoxDist, red⟩ := box y _ R _ D _ hy (hG.smul hA (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)) (hR.trans (hLamMono (by norm_num)))
    (range.trans (hLamBound.trans (hLamMono (by norm_num)))) (hD.trans hJLeCube) (height.trans (hIndexJ.trans hJLeCube))
  have pos : 0 < s.invLambdaPow 16 := anti.2.2.1 16
  have one : s.invLambdaPow 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.radius_nonneg3 hy
  have top : 0 ≤ R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s) := by positivity
  set r := ⌈(R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s)) / s.invLambdaPow 16⌉₊
  have low : R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s) ≤ r * s.invLambdaPow 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.invLambdaPow 16 ≤ R + 3 * s.lam * (ArithmeticCore.Scales.tOfScale s) + s.invLambdaPow 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, hDiscreteBounded, ht', hAuxBound, mean⟩ := hw.discretize hA pos (R' := r * s.invLambdaPow 16) (by nlinarith)
  rw [← coe_exceptionRateNNReal (zero_le_one.trans l₁)] at low hDiscreteBounded
  refine ⟨r, z₀, low, (coe_exceptionRateNNReal (zero_le_one.trans l₁) 16).symm ▸ high, fin, hDiscreteBounded, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [hLamMono (show c + 1 ≤ c + C' + 1 by omega), hLamMono (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • G)]
  · rw [ArithmeticModel.reduce_smul] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 G),
      lipschitz_reduce p.1 z₀ w]
theorem _root_.ArithmeticCore.Scales.orbit_interpolation_degree_reduction (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.floorJPower C₀ + 1) → RenamingGroup) (σ : Fin (2 * r) → Fin (s.floorJPower C₀ + 1)), A.isFiniteBasic z₀ →
    IsDiscreteBounded z₀ (s.exceptionRateNNReal 16) (r * s.exceptionRateNNReal 16) → (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (castSuccIndex ℚ ∘ σ) →
    A.isFiniteBasic (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    ForMostGoodPrimes (s.invLambdaPow 21) fun p : PrimeInDyadicInterval C₀ s.J => Function.Injective (castSuccIndex (algClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algClosureZMod p.1) ≠ castSuccIndex _ (σ v)) →
      dist (A.reduceFiltration p.1 (genericFiberPoint A.mass (castSuccIndex ℚ) (s.exceptionRateNNReal 16) r (fun i => g i • z₀) σ x))
        (genericFiberPoint (A.res p.1).mass (castSuccIndex _) (s.exceptionRateNNReal 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.invLambdaPow 21 := by
  filter_upwards [ArithmeticCore.Scales.reduction_genericFiber_close hA h₀ 21 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_orbit_interpolation_bounds h₀,
    ArithmeticCore.Scales.eventually_le_lambda 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda (4 * C) (ArithmeticCore.Scales.four_mul_le_T C),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s fib sizes hl hC hIndexJ hJ₁ anti r z₀ g σ fin hDiscreteBounded hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.exceptionRateNNReal 16 := by rw [← NNReal.coe_pos, coe_exceptionRateNNReal l₀.le]; exact anti.2.2.1 16
  have one : (s.exceptionRateNNReal 16 : ℝ) ≤ 1 := by rw [coe_exceptionRateNNReal l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨witness, ht⟩ := interpolation_zero_finite_degree g hA pos fin hDiscreteBounded h
  refine ⟨witness, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.exceptionRateNNReal 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := shifted_steps_finite_and_degree g (σ := σ) hA pos fin hDiscreteBounded
  obtain ⟨E, hE, hH, hg⟩ := exists_integral_successor_data h h₁
  have degree2 : E.totalRadius = 2 * r := by simp [hE, LocalModels.Data2.totalRadius, chartData3]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.exceptionRateNNReal 16 : ℝ) * s.lam ^ 16 = 1 := by rw [coe_exceptionRateNNReal l₀.le]; exact exceptionRate_add_mul_pow l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (dist_reduce_interpolation_le g p.1 h h' hE hg hp x hx).trans ?_
  · rw [degree2, pow_succ']
    push_cast
    gcongr
  · rw [degree2, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end AuxiliaryTheory.PrimeCoordinates.ForwardStep
