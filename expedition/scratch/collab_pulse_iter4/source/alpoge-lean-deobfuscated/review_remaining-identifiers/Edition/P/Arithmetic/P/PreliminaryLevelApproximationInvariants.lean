/- Reading edition
Defines paired level systems, sum-product states, quantitative approximation invariants,
and the initial, successor, and diagonal statements used to construct rational
approximations.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

def sampledFiberAverageEstimate : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : FiniteRankModel.{0} K} {k m' R : ℕ}
    (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, LocalModels.IsIntegerStep (z s) R) → (∀ s, norm2 (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : LocalModels.Data2 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = intMatrixCast K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - norm2 ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : logT] {A : ArithmeticModel} (d : DegreeTheory A) (n a : ℕ)
def widthDenominator (s : Sc) : ℝ≥0 := (8 * n * tOfScale s ^ (2 * a)).toNNReal
def enlargedWidth (s : Sc) : ℝ := etaOfScale s + 2 / widthDenominator n a s
def errorScaleFactor (s : Sc) : ℝ := tOfScale s ^ (2 * a + 2)
def firstErrorBound (s : Sc) : ℝ := invLogPow s ((4 * a + 4) * (n + 1) + 1)
def tau2 (s : Sc) : ℝ := firstErrorBound n a s * s.lam / tOfScale s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.budget n 10 (3 * n + 51 - i)
structure ScaleAssumptions (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : logT.withinBounds s
variable {n}
structure PairedLevelSystems {s : Sc} (𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s) where
  D : ∀ p, WeightedSupportSystem (𝒮 p).W
  low : ∀ p, OrderedLevels (D p) (etaOfScale s) s.lambdaNNReal
  high : ∀ p, OrderedLevels (D p) (enlargedWidth n a s) s.lambdaNNReal
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮)
structure SumProductState (c : ImportedChain n (size n s)) (I : Finset CoordSlot) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, Invariant2 (restrictTo I) (uo p)
  good : ForMostGoodPrimes ς fun p => dist (A.reduceFiltration p.1 u) ((𝒮 p).pushforward (uo p)) ≤ e ∧ RationalPairAbove (T.low p) c I δ (uo p)
def levelApproxInvariant (k j : ℕ) : Prop := ∃ y : ∀ p, LevelFunction (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (ForMostGoodPrimes (9 * errorScaleFactor a s ^ k * firstErrorBound n a s) fun p =>
    ApproxLe (errorScaleFactor a s ^ k * √(tOfScale s * firstErrorBound n a s) * s.lam) (fun E => s.lambdaNNReal • (T.low p).G j E) (y p) ∧
    ApproxLe (errorScaleFactor a s ^ k * √(tOfScale s * firstErrorBound n a s) * s.lam) (y p)
            (fun E => s.lambdaNNReal • prependedLevel (T.high p) (j - k) j E) ∧
    ∀ E, Uniform2 E → norm2 (fixedProj (y p E)) ≤ 2 * (errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam)) ∧
  ∀ V, HasUniformPrimePowerApproximations s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * errorScaleFactor a s ^ k * s.lam * tOfScale s ^ 2) (3 * errorScaleFactor a s ^ k * s.lam ^ 255) ∧
      ArithmeticCore.Scale3.GoodApprox 𝒮 (9 * errorScaleFactor a s ^ k * firstErrorBound n a s) (errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam) u
          (fun p => (y p).up n) V
end Defs

def PrimeParameterBounds : Prop := ∀ [logT] {n a : ℕ} {s : Sc} [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)],
    ScaleAssumptions n a s →
  ∀ p : PrimeInDyadicInterval 10 s.J, CutParameters p.1 n s.lambdaNNReal (upperLevel (enlargedWidth n a s) s.lambdaNNReal) (upperScaleNN (enlargedWidth n a s) s.lambdaNNReal) (tOfScale s) s.J ∧
    PrimeCoordinates.WindowParams p.1 (etaOfScale s) s.lambdaNNReal ∧ PrimeCoordinates.WindowParams p.1 (enlargedWidth n a s) s.lambdaNNReal ∧ ((p.1 : ℕ) : ℝ) ^ n ≤
        s.budget n 10 1

def ScaleBounds : Prop := ∀ [logT] {n a : ℕ} {s : Sc} [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)],
    ScaleAssumptions n a s →
  1 ≤ widthDenominator n a s ∧ 202 * (widthDenominator n a s : ℝ) ≤ errorScaleFactor a s ∧ tOfScale s ^ 6 ≤ firstErrorBound n a s ^ 3 * s.lam ∧
    errorScaleFactor a s ^ (n + 1) * √(tOfScale s * firstErrorBound n a s) = 1 ∧ n * (windowLogWidth (enlargedWidth n a s) - windowLogWidth (etaOfScale s)) ≤
        invLogPow s a ^ 2 / 4 ∧
    n * windowLogWidth (enlargedWidth n a s) ≤ 1 ∧ (∀ k, 2 * (s.budget n 10 k : ℝ) * s.J ^ 45 ≤ s.budget n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ tOfScale s ^ 2

def EnergyStep : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮) {c : ImportedChain n (size n s)} {I : Finset CoordSlot}
  {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.DegreeEstimates C → ScaleAssumptions n a s →
      SumProductState d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * tOfScale s ^ 2 → B ≤ s.J → norm2 u ≤ 3 / 2 * s.lam * tOfScale s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (fibres : ∀ p, (𝒮 p).W.M.F),
    SumProductState d T c (insert (c.name n) I) u' fibres (R + 4) (B + s.lam ^ 4) (ς + 2 * s.invLambdaPow 3) (e + 5)
        (δ + 2) ∧
    norm2 u' ^ 2 ≤ norm2 u ^ 2 - Ψ + 23 * s.lam * tOfScale s ^ 2 ∧
    ForMostGoodPrimes (ς + 2 * s.invLambdaPow 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def ApproximateFixedPoint : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮), d.DegreeEstimates C → ScaleAssumptions n a s →
  ∃ (c : ImportedChain n (size n s)) (I : Finset CoordSlot) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    SumProductState d T c I u uo (2 * s.lam * tOfScale s ^ 2) (s.lam ^ 5) (firstErrorBound n a s) (tau2 n a s) (tau2 n a s) ∧
        c.name n ∉ I ∧
    ForMostGoodPrimes (firstErrorBound n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * tau2 n a s

def RationalApproximation : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : SampleDomain → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, LevelFunction (𝒮 p).W j}, d.DegreeEstimates C →
      ScaleAssumptions n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, ShiftModelParameters Z x (b p) j (2 * s.budget n 10 k) s.J) → (∀ p, isShiftModel Z x (b p) s.lambdaNNReal (Y p)) →
  (ForMostGoodPrimes ς fun p => dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (b p)) ≤ e ∧
      ApproxPrimeShift Z x (b p) j (2 * s.budget n 10 k) s.J δ) →
  (ForMostGoodPrimes (ς + 3 * s.invLambdaPow 1) fun p => ∀ E, Uniform2 E → norm2 (fixedProj (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, HasUniformPrimePowerApproximations s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 k) →
    ∃ u, IsRat d u (R + s.lam * tOfScale s ^ 2 + 2) (B + s.lam ^ 138) ∧
      ArithmeticCore.Scale3.GoodApprox 𝒮 (ς + 2 * s.invLambdaPow 1) (e + δ + 4) u (fun p => (Y p).up n) V

def threePointCutEstimate : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} {k j : ℕ} (B : Box (s.budget n 10 k) (s.budget n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, LevelFunction (𝒮 p).W (j + 1)} {y' : ∀ p, LevelFunction (𝒮 p).W j},
      d.DegreeEstimates C →
  ScaleAssumptions n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D →
      IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) →
      (∀ p, isProjectedCut θ (y p) (y' p) (y₄ p)) →
  ArithmeticCore.Scale3.GoodApprox 𝒮 ς e v (fun p => (y p).up n) (lift2 B.X) →
      ArithmeticCore.Scale3.GoodApprox 𝒮 ς e v' (fun p => (y' p).up n) (lift2 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * tOfScale s ^ 2)
      (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, Invariant2 B.pointAtSix (b p)) ∧ ForMostGoodPrimes (2 * ς + s.invLambdaPow 1) fun p =>
        dist (A.reduceFiltration p.1 u) ((𝒮 p).pushforward (b p)) ≤ 7 * e ∧
      (∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 B.pointAtSix) ω) ≤
          s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def InitialColumn : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮), d.DegreeEstimates C → ScaleAssumptions n a s →
  ∀ j ≤ n, levelApproxInvariant d T 0 j

def SuccessorColumn : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮), d.DegreeEstimates C → ScaleAssumptions n a s →
  ∀ k j, k ≤ j → j < n → levelApproxInvariant d T k (j + 1) → levelApproxInvariant d T k j → levelApproxInvariant d T (k + 1) (j + 1)

def DiagonalApproximation : Prop := ∀ [logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Scale3.Control (n : ℝ)] [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]
  {𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s} (T : PairedLevelSystems a 𝒮), d.DegreeEstimates C → ScaleAssumptions n a s →
  ∀ j ≤ n, levelApproxInvariant d T j j → ∀ V : SampleDomain → ℤ, HasUniformPrimePowerApproximations s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 (ex n j)) →
  ∃ y, IsRat d y (tOfScale s + 1) (s.lam ^ 256) ∧
      ArithmeticCore.Scale3.GoodApprox 𝒮 (invLogPow s a) (invLogPow s a) y (fun p => (𝒮 p).T.G j) V

end ArithmeticCore.E.Admissible9
