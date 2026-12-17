/- Reading edition
Defines the weighted interpolation estimates and lifting steps for level induction and
combines them with initial approximations and radius doubling to obtain approximation at
every level.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationInvariants
import P.Arithmetic.T.TowerConstantsAndLevelRealizations
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex shiftedStep)
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)
open ArithmeticCore.E.Admissible9 (hasLevelRealization)

def levelParameter2 (n : ℕ) : ℕ := 84 * n + 94 + hWMeasurable 2000 n

def PrimeCombinationFrameLifts : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (levelParameter2 n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  Scale3.hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p := p) 𝒥) n 10 2 (levelParameter2 n)
      (levelParameter2 n * 530) J t

def ceilSeventhPower (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def exists_rounded_average {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def total_layout_size_le (t : ℝ) : ℝ≥0 := 2 + ceilSeventhPower t / 2
def scaleGapProduct (η l : ℝ) : ℝ := lo η l * (upperWindow η l - lo η l)
def lineNorm (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * windowLogWidth η)
def normDefectBound (t η l ν e r : ℝ) : ℝ := scaleGapProduct η l / (ν - 1) + 4 * e + ceilSeventhPower t * e ^ 2 / ν + r *
    (ceilSeventhPower t + 2)
def inductionError (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure HarmonicBalance (p n : ℕ) (t η l : ℝ) : Prop where
  par : PrimeCoordinates.WindowParams p η l
  width : η = t⁻¹ ^ 2
  hundred_le_lam : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def lineEstimates (V : ResidueClosureModel p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop :=
  ∀ σ, norm2 (q σ) = ν ∧ (q σ).firstMoment = 0 ∧
  ∀ g, g = fiberInterpInt p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * scaleGapProduct η l ≤ norm2 g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def joinedRays {W : ResidueClosureModel p} {n : ℕ} {l η : ℝ} (T : TowerConstants2 W n l η) (j : ℕ) (E₁ E₂ : SampleDomain → ZMod (p ^ n))
    (σ : ℤ) : W.M.F :=
  shiftedStep T j 1 (linearCombo E₁ E₂ σ) E₂
end Prime

def halfScaleEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueClosureModel p} (x y : V.M.F)
    (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ norm2 x → norm2 y / 2 - e ^ 2 / c ≤ norm2 x - dist ((1 / 2 : ℝ≥0) • y) x

def testFamilyEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueClosureModel p} {n : ℕ} {t η l ν : ℝ}
    {q : ℤ → V.M.F},
  HarmonicBalance p n t η l → 2 ≤ ν → lineEstimates V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, norm2 (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (ceilSeventhPower t + 2) → V.M.F, (∀ v, (a v).firstMoment = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) - scaleGapProduct η l / (ν - 1)) ≤
          pairing2 (fiberInterpInt p (negatedNodeIndex _) a σ) (γ σ)

def weightedNormDefect : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueClosureModel p} {n : ℕ}
    {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (ceilSeventhPower t + 2) → V.M.F) (σ : ℤ), HarmonicBalance p n t η l → 10 ≤ ν → lineEstimates V t η l ν q →
      e ≤ ν / 5 →
  (∀ v, norm2 (y v) = r ∧ dist (y v) (q (negatedNodeIndex _ v)) ≤ e - 1 ∧ (a v).firstMoment = 0 ∧
      dist (a v) (exists_rounded_average v • y v) ≤ r₀) →
  ∑ v, norm2 (a v) - norm2 (fiberInterpInt p (negatedNodeIndex _) a σ) ≤ normDefectBound t η l ν e (2 * r₀)

def twoNodeEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueClosureModel p} {k : ℕ}
    (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → norm2 (z v) ≤ r) →
      dist (fiberInterpInt p (negatedNodeIndex _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def lineFamilyEstimates : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n j : ℕ} {t η l : ℝ}
    (S : TowerTransport target3 n l η)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}, HarmonicBalance p n t η l → j < n → Uniform2 (pair2 E₁ E₂) →
  lineEstimates S.W t η l (lineNorm η l j) (joinedRays S.T j E₁ E₂) ∧
    lineEstimates target3 t η l (lineNorm η l j) fun σ => S.pushforward (joinedRays S.T j E₁ E₂ σ)

def successiveLevelComparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n j : ℕ} {η l : ℝ}
    (S : TowerTransport target3 n l η),
  PrimeCoordinates.WindowParams p η l → hasLevelRealization S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (EquivariantPolarFamily fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def twoNodeIdentities : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n j : ℕ} {η l : ℝ}
    (S : TowerTransport target3 n l η)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (σ : ℤ), PrimeCoordinates.WindowParams p η l → hasLevelRealization S → j < n →
      Uniform2 (pair2 E₁ E₂) →
  pairing2 (joinedRays S.T j E₁ E₂ σ) (joinedRays S.T j E₁ E₂ 0 ⊞₂ joinedRays S.T j E₁ E₂ (-1)) =
           2 * lineNorm η l j ^ 2 - lo η l ^ 2 * windowLogWidth η ∧
    dist (joinedRays S.T j E₁ E₂ 0 ⊞₂ joinedRays S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • joinedRays S.T j E₁ E₂ σ) ^ 2 =
        2 * lo η l ^ 2 * windowLogWidth η

def weightedAverageApprox : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n j : ℕ} {t η l : ℝ}
    (S : TowerTransport target3 n l η)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (σ : ℤ), HarmonicBalance p n t η l → hasLevelRealization S → j < n → Uniform2 (pair2 E₁ E₂) →
  dist ((total_layout_size_le t)⁻¹ • fiberInterpInt p (negatedNodeIndex (ceilSeventhPower t + 2)) (fun v => exists_rounded_average v • joinedRays S.T j E₁ E₂ (negatedNodeIndex _ v)) σ)
    (joinedRays S.T j E₁ E₂ σ) ≤ 3 * lo η l * (inductionError t + t⁻¹ ^ 8)

def LineNormBounds : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, HarmonicBalance p n t η l → j < n → 0 ≤ ε → ε ≤
    2 * t⁻¹ ^ 5 →
  10 ≤ lineNorm η l j ∧ lo η l * ε + 6 ≤ lineNorm η l j / 5 ∧
    (lineNorm η l j + lo η l * ε + 14) * normDefectBound t η l (lineNorm η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * windowLogWidth η

structure WideScaleParameters [K : logT] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : logT.withinBounds s

def goodPrimeLineParameters : Prop := ∀ [logT] {n : ℕ} {s : Sc} [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)],
    WideScaleParameters n s →
  ∀ p : PrimeInDyadicInterval 10 s.J, HarmonicBalance p.1 n (tOfScale s) (etaOfScale s) s.lam

def levelWitnessLift : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n j : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : ArithmeticCore.Scale3.FinitePlace2 d 𝒮 j (ceilSeventhPower (tOfScale s) + 2) 1 ε₁ ε₂ D₁ D₂), d.DegreeEstimates C →
      WideScaleParameters n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (ceilSeventhPower (tOfScale s) + 2) → A.M.F) (R : ℕ) (r : ℝ),
      (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.isFiniteBasic (z v) ∧ LocalModels.IsIntegerStep (z v) R ∧ |(z v).firstMoment| ≤ 2 ∧ norm2 (y v) = r ∧
        dist (z v) (exists_rounded_average v • y v) ≤ 2 ∧
      dist (z v).centerByFirstMoment (exists_rounded_average v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ total_layout_size_le (tOfScale s) * (lo (etaOfScale s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    ForMostGoodPrimes (ε₁ + ε₂ + s.invLambdaPow 1) fun p => ∀ v,
      dist (A.reduceFiltration p.1 (y v)) ((𝒮 p).pushforward (U.x p v)) ≤ lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 5

def combinationReductionEstimate : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {s : Sc}
    [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.isFiniteBasic (z v)) (hz : ∀ v, LocalModels.IsIntegerStep (z v) R),
      d.DegreeEstimates C →
  logT.withinBounds s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤
      s.J ^ 4 →
  ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p : PrimeInDyadicInterval 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.reduceFiltration p.1 ((LevelStepLifting.nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))))
      (fiberInterpInt (K := AlgebraicClosure (ZMod p.1)) p.1 (negatedNodeIndex k) x Q) ≤ ∑ v,
               dist (A.reduceFiltration p.1 (z v)) (x v) + 1

def weightedCombinationModel : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : ArithmeticCore.Scale3.FinitePlace2 d 𝒮 j (ceilSeventhPower (tOfScale s) + 2) 1 ε₁ ε₂ D₁ D₂), d.DegreeEstimates C → WideScaleParameters n s →
      j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ invLogPow s 5 → ε₂ ≤ invLogPow s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (total_layout_size_le (tOfScale s) * lo (etaOfScale s) s.lam *
        (D₁ + D₂ + residueRatio s * Real.log Q + s.lam ^ 21)) ∧
    ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => dist (A.reduceFiltration p.1 h)
      ((𝒮 p).pushforward (fiberInterpInt p.1 (negatedNodeIndex _) (fun v => exists_rounded_average v • U.x p v) Q)) ≤
          total_layout_size_le (tOfScale s) * (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 14)

def lineFiberApproximation : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : ArithmeticCore.Scale3.FinitePlace2 d 𝒮 j (ceilSeventhPower (tOfScale s) + 2) 1 ε₁ ε₂ D₁ D₂), d.DegreeEstimates C → WideScaleParameters n s →
  (∀ p, hasLevelRealization (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ invLogPow s 5 → ε₂ ≤ invLogPow s 5 → D₁ ≤
      s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + residueRatio s * Real.log Q + s.lam ^ 21) ∧
    ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward
      ((𝒮 p).T.interpolated j 1 (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * inductionError (tOfScale s)

def radiusDoublingStep : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n j : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] (𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ),
      d.DegreeEstimates C →
  WideScaleParameters n s → (∀ p, hasLevelRealization (𝒮 p)) → j < n → 30 * s.logSizeBound n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ invLogPow s 5 →
      ε₂ ≤ invLogPow s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.logSizeBound n 10) ε₁ D₁ →
  ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (halfExpFloor z)) ε₂ D₂ →
  ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * inductionError (tOfScale s))
    (D₁ + D₂ + residueRatio s * Real.log (halfExpFloor z) + s.lam ^ 219)

def initialRadiusApproximation : Prop := ∀ [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] (𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s), d.DegreeEstimates C →
      Admissible9.ScaleAssumptions n 6 s →
  (∀ p, hasLevelRealization (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.logSizeBound n 10 ≤ z → z ≤ 30 * s.logSizeBound n 10 →
  ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * invLogPow s 6) (s.lam ^ 256)

def allLevelsApproximation : Prop := ∀ [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C] (𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s), d.DegreeEstimates C →
      Admissible9.ScaleAssumptions n 6 s →
  (∀ p, hasLevelRealization (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(tOfScale s) → ∀ j ≤ n, ∀ z : ℝ,
      10 * s.logSizeBound n 10 ≤ z →
  z ≤ 2 * s.J → ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * inductionError (tOfScale s))
    (residueRatio s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def normDefectOfTestAndHalf : Prop := testFamilyEstimate → halfScaleEstimate → weightedNormDefect
def twoNodeIdentitiesOfConsistency : Prop := successiveLevelComparison → twoNodeIdentities
def harmonicLevelEstimate : Prop := testFamilyEstimate → halfScaleEstimate → twoNodeEstimate → lineFamilyEstimates → twoNodeIdentities → weightedAverageApprox
def weightedModelOfEstimates : Prop := goodPrimeLineParameters → levelWitnessLift → combinationReductionEstimate → lineFamilyEstimates → weightedNormDefect → LineNormBounds →
    weightedCombinationModel
def fiberApproxOfModelAndAverage : Prop := goodPrimeLineParameters → weightedCombinationModel → weightedAverageApprox → lineFiberApproximation
def doublingOfFiberApprox : Prop := lineFiberApproximation → radiusDoublingStep
def initialApproxOfPreliminaries : Prop :=
  Admissible9.PrimeParameterBounds → Admissible9.InitialColumn → Admissible9.SuccessorColumn → Admissible9.DiagonalApproximation → initialRadiusApproximation
def allLevelsOfInitialAndDoubling : Prop := initialRadiusApproximation → radiusDoublingStep → allLevelsApproximation

theorem all_levels_of_induction_estimates (num : Admissible9.PrimeParameterBounds) (zero : Admissible9.InitialColumn) (succ : Admissible9.SuccessorColumn)
    (small : Admissible9.DiagonalApproximation) (cellsFromWires : halfScaleEstimate) (test : testFamilyEstimate) (two : twoNodeEstimate)
    (lines : lineFamilyEstimates)
    (cons : successiveLevelComparison) (hCompat97 : LineNormBounds) (width_params_exist : goodPrimeLineParameters) (to_classWord : levelWitnessLift)
    (red : combinationReductionEstimate)
    (sectionMassDefect : normDefectOfTestAndHalf) (explicitBounds2 : twoNodeIdentitiesOfConsistency) (hPointwiseEstimate4 : harmonicLevelEstimate) (saturated_of_lift_base : weightedModelOfEstimates)
    (fibre : fiberApproxOfModelAndAverage)
    (exists_pair_stabilizer_proj_dist_le : doublingOfFiberApprox) (least : initialApproxOfPreliminaries) (sizes : allLevelsOfInitialAndDoubling) : allLevelsApproximation :=
  sizes (least num zero succ small) (exists_pair_stabilizer_proj_dist_le
      (fibre width_params_exist (saturated_of_lift_base width_params_exist to_classWord red lines (sectionMassDefect test cellsFromWires) hCompat97)
    (hPointwiseEstimate4 test cellsFromWires two lines (explicitBounds2 cons))))

end ArithmeticCore.E.Lifting6
