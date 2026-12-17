/- Reading edition
Combines rational approximation and local projection estimates to obtain box law lifts for
interpolated levels with explicit error and degree allowances.
-/

import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps
import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.S.StabilizerApproximationForLinearCombinations
import P.PrimeCoordinates.S.ScaleRegimeBranchLiftingData
import P.PrimeCoordinates.L.LevelStepApproximationDescent

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scale3.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.ArithmeticCore.Scale3.approximable_mono {s : Sc} {𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scale3.approximable_of_good_approx
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter,
        ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) x (y : A.M.F) (L : SampleDomain → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L →
        IsRat d y ((ArithmeticCore.Scale3.tOfScale s) + 1) D →
    ArithmeticCore.Scale3.GoodApprox 𝒮 ς e y x L → ς ≤ ε → e + s.invLambdaPow 1 ≤ ε → ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 x z ε D := by
  filter_upwards [ArithmeticCore.Scale3.eventually_approx_of_small_change (A := A) (n := n) h₀ 1
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_box_law_size_params n (C₀ := C₀) (by omega)]
    with s controlled_approx_of_same_point eventually_sizeParams_of_large_radius 𝒮 x y L z ς e ε D hx hz hL hy hl hSigmaLe he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (controlled_approx_of_same_point 𝒮 ς e _ x _ L' hx (eventually_sizeParams_of_large_radius z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.isLocal g)).mono hSigmaLe he⟩
theorem _root_.ArithmeticCore.Scale3.level_step_approximable_of_local_bounds (C₁ : ℕ)
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] [ArithmeticCore.Scale3.Control (C : ℝ)]
        (hBeLe2 : 30 * C₁ + 79 ≤ ArithmeticCore.Scale3.logT.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : SampleDomain → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSizeBound n C₀ ≤ z →
        BoxLaw s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (ForMostGoodPrimes ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward (u p)) ≤ e) →
    (∀ p E, PrimePowerApproximation s E L → dist (stabilizerProj L (u p)) ((𝒮 p).T.interpolated j α E) ≤ s.invLambdaPow 1) →
    ς + s.invLambdaPow 1 ≤ ε → e + 4 * s.invLambdaPow 1 ≤ ε → ε ≤ 1 / 2 →
    ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hProjConstant, hProjectionApprox⟩ := ArithmeticCore.Scale3.exists_rational_projection_approx (n := n) hA h₀ (C₁ + 1)
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hProjectionApprox,
    ArithmeticCore.Scale3.eventually_approx_bounded_radius (n := n) hA h₀ 1 (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.approximable_of_good_approx (n := n) hA h₀,
    ArithmeticCore.Scale3.eventually_box_law_size_params n (C₀ := C₀) (by omega),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scale3.eventually_unitIntervalModel,
    ArithmeticCore.Scale3.eventually_log_power_absorption n 0 1 (ArithmeticCore.Scale3.le_T (n : ℝ)),
    ArithmeticCore.Scale3.eventually_le_lambda 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))]
    with s hProjectionApprox hDistBound2 hLim3 eventually_sizeParams_of_large_radius ⟨_, invLogPow, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL hParam6 hD
        controlled_approx_of_same_point hu hSigmaLe he hε
  clear hBeLe2 hProjConstant
  have invLambdaPow : s.invLambdaPow (C₁ + 1) ≤ s.invLambdaPow 1 := anti (by omega)
  have hw₀ : 0 ≤ windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) := by linarith [hw.hLowerLe, hw.pos]
  obtain ⟨w', hProjectedBound, -, hProjEstimate⟩ := hProjectionApprox 𝒮 L w _ D u hL.isLocal hParam6 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : ArithmeticCore.Scale3.GoodApprox 𝒮 (ς + s.invLambdaPow 1) (e + 2 * s.invLambdaPow 1) w' (fun p => (𝒮 p).T.interpolated j α) L :=
    (controlled_approx_of_same_point.conj2 hProjEstimate).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_pushforward] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).pushforward (stabilizerProj L (u p)))
          ((𝒮 p).pushforward ((𝒮 p).T.interpolated j α E))]
  have unit : √(n * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s)) ≤ 1 := by
    have h₁ : (ArithmeticCore.Scale3.invLogPow s) 1 ≤ 1 := by simpa [ArithmeticCore.Scale3.invLogPow] using invLogPow (Nat.zero_le 1)
    have h₂ : n * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) ≤ n * (ArithmeticCore.Scale3.invLogPow s) 2 := by gcongr; exact hw.windowLogWidth_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hDistBound2 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.growth_geodesic_moments_and_bounds j hj α hα E hE).1,
    (norm_levelStep_le _ hj hα hw₀ hE).trans unit,
        ((levelStep_symmetric _ hj hα).inFixedPolar E hE).firstMoment⟩) (eventually_sizeParams_of_large_radius z L hz hL) (by linarith)
    (by linarith [pos 1]) hProjectedBound lift
  exact hLim3 𝒮 _ y L z _ _ ε _ (fun p => ⟨(levelStep_symmetric _ hj hα).eqv, levelStep_le_partitionElement _ hj hα⟩) hz hL hy hlift hSigmaLe
      (by linarith)
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
