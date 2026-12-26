/- Reading edition
Defines geometric and analytic conditions on cone frames, disc energies, boundary
factorizations and variations that lead to a lower bound for admissible weights.
-/

import P.Hyperbolicity.S.SmoothConeHolomorphicDiskFrames

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

def columnMinor {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def chartFrame2 {n N : ℕ} (χ : ComplexVec n → ComplexVec N) (t : ComplexVec n) : Fin (n + 1) → ComplexVec N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (restrictToVar j)

def GramExistenceAndDeterminantChange : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → ComplexVec N, (k.factorial : ℝ) * blockMinGram B = normSq2 (columnMinor B) ∧ (0 < blockMinGram B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, blockMinGram (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * blockMinGram B) ∧
  ∀ y : ComplexVec N, y ≠ 0 → (∀ V : Fin k → ComplexVec N,
      blockMinGram (Fin.cons y V : Fin (k + 1) → ComplexVec N) ≤ normSq2 y ^ (k + 1) * ((∑ j, projectiveMetricSq y (V j)) / k) ^ k) ∧
    ∀ V, leviForm2 (fun z => Real.log (normSq2 z)) y V = projectiveMetricSq y V ∧ 0 ≤ projectiveMetricSq y V ∧ projectiveMetricSq y V ≤ normSq2 V / normSq2 y ∧
      ∀ c a : ℂ, c ≠ 0 → projectiveMetricSq (c • y) (c • V + a • y) = projectiveMetricSq y V

def ConeGeometry3 : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.periodPoints2 | normSq2 y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.periodPoints2, ∀ V,
    C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.periodPoints2, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.periodPoints2 ∧ ∀ V, C.IsTangent2 y V → C.IsTangent2 (c • y) V) ∧
    (∃ V : Fin n → ComplexVec N, C.IsFrame2 y (Fin.cons y V)) ∧
    (∀ B, C.IsFrame2 y B → ∀ V, C.IsTangent2 y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → ComplexVec N, C.IsFrame2 y (Fin.cons y V) → ∃ χ : ComplexVec n → ComplexVec N, AnalyticAt ℂ χ 0 ∧
      chartFrame2 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IsFrame2 (χ t) (chartFrame2 χ t)) ∧
    ∀ (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.IsFrame2 (χ t) (chartFrame2 χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.periodPoints2] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def MetricMatrixExists : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.IsLogGramMetricMatrix K

def FormRepresentationInput : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), isScaleInvariantSmooth φ →
  (∃ H : ComplexVec N → Fin N → Fin N → ℂ, ContinuousOn H C.periodPoints2 ∧ ∀ y ∈ C.periodPoints2, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.tripleForm δ φ y V = realQuadraticForm (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.periodPoints2, |φ y| ≤ b ∧ ∀ V, |C.tripleForm δ φ y V| ≤ b * projectiveMetricSq y V ∧ |leviForm2 φ y V| ≤ b * projectiveMetricSq y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.tripleForm δ φ (c • y) (c • V + a • y) = C.tripleForm δ φ y V) ∧
  (∀ (X : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IsFrame2 (X t) (B t)) → ContDiffAt ℝ 2 (fun t => weightedLogGramPotential δ φ (X t) (B t)) z ∧
      leviForm2 (fun t => weightedLogGramPotential δ φ (X t) (B t)) z 1 = C.tripleForm δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (B z)) →
      C.weightedGreenEnergy δ φ X = Real.circleAverage (fun z => weightedLogGramPotential δ φ (X z) (B z)) 0 1 - weightedLogGramPotential δ φ (X 0) (B 0)

def DiscEnergyMeanValueBound : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → ComplexVec N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball a s) → ∫ z in ball a s, normSq2 (deriv X z) / normSq2 (X z) ≤ L →
    s ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) ≤ b * ∫ z in ball a s, normSq2 (deriv X z) / normSq2 (X z)

def DiscRescalingEstimates : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), isScaleInvariantSmooth φ → ∃ b, ∀ x X,
  C.IsAdmissibleDisc x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.IsAdmissibleDisc x (fun z => X (r * z)) ∧
    diskEnergy (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, normSq2 (deriv X z) / normSq2 (X z) ∧
    |C.weightedGreenEnergy δ φ X - C.weightedGreenEnergy δ φ fun z => X (r * z)| ≤ b * diskEnergy X * (-Real.log r)

def DiscBezoutIdentity : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), IsAdmissibleFunction f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, IsAdmissibleFunction g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def DiscIdempotentTrivialization : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), IsAdmissibleFunction P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, IsAdmissibleFunction U ∧ IsAdmissibleFunction W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def RescaledDiscFrameExistence : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → ComplexVec N), IsAdmissibleFunction X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.IsBoundedDualFrame T (fun z => X (r * z)) B L

def SmallPenaltyMaximizerExistence : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (D : ℝ), isScaleInvariantSmooth φ →
  x ∈ C.periodPoints2 → C.hasTangentGrowthBound x D → C.LowerBoundCondition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.isExtremalDisk δ φ ε x X ∧
    ε * (1 + diskEnergy X) ≤ η ∧ C.weightedGreenEnergy δ φ X ≤ D

def Regular2 : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (ε : ℝ) (X : ℂ → ComplexVec N),
  isScaleInvariantSmooth φ → 0 < ε → C.isExtremalDisk δ φ ε x X →
    ∃ Y, IsAdmissibleFunction Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.periodPoints2

def AnalyticCircleDecomposition : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def PositiveMatrixSpectralFactorization : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def GaussianWitnessBoundaryNormalization : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.IsBoundedDualFrame T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.IsBoundedDualFrame T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (exp (η z) • X z) = 1) ∧ diskEnergy (fun z => exp (η z) • X z) ≤ diskEnergy X

def Certificate : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), C.isAdmissibleWeight2 δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.isFrameCertificate δ φ e σ c

def LogHermitianFormLeviLowerBound : Prop := ∀ (N R : ℕ) (c : ComplexVec N → Fin R → Fin R → ℂ) (S : Set (ComplexVec N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → ComplexVec N) (η : ℂ → ComplexVec R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * projectiveMetricSq (X z) (deriv X z) ≤ leviForm2 (fun t => Real.log (realQuadraticForm (Matrix.of (c (X t))) (η t))) z 1

def NormalizedDiscFrameEstimates : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), C.isAdmissibleWeight2 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.IsBoundedDualFrame T X B L → (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) → ∃ b : ℂ → Fin n → ComplexVec N, isBoundedAnalyticDisk T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (b z j) ≤ n ∧ ∑ j, projectiveMetricSq (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ blockMinGram (Fin.cons (X z) (b z) : Fin (n + 1) → ComplexVec N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X t) (t • b t j)) z 1 ≤ A * (1 + diskEnergy X)

def AdmissibleCondition2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec N, ∀ y B L, C.IsFrame2 y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : ComplexVec (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.periodPoints2 ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def Consequences2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.IsBoundedDualFrame T X B L →
  isBoundedAnalyticDisk T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.IsTangent2 (X z) (V z)) → ∃ Y, C.IsRegularFamily ρ T' X V Y

def WeightedDiscVariationBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ρ T : ℝ), isScaleInvariantSmooth φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.IsBoundedDualFrame T X B L → isBoundedAnalyticDisk T V → C.IsRegularFamily ρ T X V Y →
    CircleIntegrable (fun t => C.weightedGreenEnergy δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weightedGreenEnergy δ φ (Y t)) 0 s ≤
      C.weightedGreenEnergy δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 + η)

def energySecondVariation {N : ℕ} (X V : ℂ → ComplexVec N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (normSq2 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / normSq2 (X z)) • deriv X z) -
    projectiveMetricSq (X z) (V z) * normSq2 (deriv X z)) / normSq2 (X z)

def RescaledEnergyVariationBound : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.IsBoundedDualFrame T X B L → isBoundedAnalyticDisk T V → C.IsRegularFamily ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => diskEnergy fun z => exp (-t * a z) • Y t z) 0 s ≤ diskEnergy X + s ^ 2 * (energySecondVariation X V a + η)

def EnergyVariationCorrection : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → ComplexVec N) (A : ℝ), isBoundedAnalyticDisk T X → isBoundedAnalyticDisk T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1 ∧ projectiveMetricSq (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    energySecondVariation X V a ≤ (∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X t) (V t)) z 1) + 2 * A * diskEnergy X

def NearMaximizerWeightLowerBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), 0 ≤ δ → C.isAdmissibleWeight2 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.IsBoundedDualFrame T X B L → C.IsAdmissibleDisc x X →
    (∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X + θ) →
      -C.weightedGreenEnergy δ φ X - A * ε * (1 + diskEnergy X) - η ≤ φ x

def AdmissiblePotentialLowerBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (D : ℝ), 0 ≤ δ →
  C.isAdmissibleWeight2 δ φ → x ∈ C.periodPoints2 → C.hasTangentGrowthBound x D → C.LowerBoundCondition δ x → -D ≤ φ x

end ArithmeticCore.Hyperbolic2
