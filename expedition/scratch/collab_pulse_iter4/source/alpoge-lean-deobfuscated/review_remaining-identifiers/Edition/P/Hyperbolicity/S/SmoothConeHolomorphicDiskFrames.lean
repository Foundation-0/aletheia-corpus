/- Reading edition
Defines smooth complete-intersection cones, Gram determinants, tangent frames and
holomorphic disks on them, together with curvature metrics, admissible scale-invariant
weights, Green energies and extremal disk conditions.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

def evalGradient (G : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) : ComplexVec N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  codim : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + codim = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : ComplexVec N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin codim → Fin count,
    LinearIndependent ℂ (fun a => evalGradient (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def blockMinGram {k : ℕ} (B : Fin k → ComplexVec N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def projectiveMetricSq (y V : ComplexVec N) : ℝ := (normSq2 y * normSq2 V - ‖star y ⬝ᵥ V‖ ^ 2) / normSq2 y ^ 2

def realQuadraticForm {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : ComplexVec k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def isScaleInvariantSmooth (φ : ComplexVec N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def diskEnergy (X : ℂ → ComplexVec N) : ℝ := ∫ z in ball (0 : ℂ) 1, normSq2 (deriv X z) / normSq2 (X z)

def weightedLogGramPotential (δ : ℝ) (φ : ComplexVec N → ℝ) (y : ComplexVec N) (B : Fin (n + 1) → ComplexVec N) : ℝ :=
  (1 + δ) * Real.log (blockMinGram B) - (n + 1 - δ) * Real.log (normSq2 y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def IsAdmissibleFunction (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def isBoundedAnalyticDisk (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def periodPoints2 : Set (ComplexVec N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def IsTangent2 (y V : ComplexVec N) : Prop := ∀ j, evalGradient (C.eqn j) y ⬝ᵥ V = 0

def IsFrame2 (y : ComplexVec N) (B : Fin (n + 1) → ComplexVec N) : Prop :=
  y ∈ C.periodPoints2 ∧ (∀ a, C.IsTangent2 y (B a)) ∧ LinearIndependent ℂ B

def IsLogGramMetricMatrix (K : ComplexVec N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.periodPoints2 ∧
  (∀ y ∈ C.periodPoints2, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IsFrame2 (X t) (B t)) →
      leviForm2 (fun t => Real.log (blockMinGram (B t))) z 1 = realQuadraticForm (Matrix.of (K (X z))) (deriv X z)

def IsSmoothFormDisk (X : ℂ → ComplexVec N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.periodPoints2

def hasTangentGrowthBound (x : ComplexVec N) (D : ℝ) : Prop := ∀ X, C.IsSmoothFormDisk X → X 0 = x → projectiveMetricSq x (deriv X 0) ≤ D

def LowerBoundCondition (δ : ℝ) (x : ComplexVec N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (B z)) →
    weightedLogGramPotential δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => weightedLogGramPotential δ 0 (X z) (B z)) 0 1

def IsDualFrameOnClosedDisk (X : ℂ → ComplexVec N) (B : ℂ → Fin n → ComplexVec N) (L : ℂ → Fin (n + 1) → ComplexVec N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → ComplexVec N) b = if a = b then 1 else 0

def IsBoundedDualFrame (T : ℝ) (X : ℂ → ComplexVec N) (B : ℂ → Fin n → ComplexVec N) (L : ℂ → Fin (n + 1) → ComplexVec N) : Prop :=
  C.IsDualFrameOnClosedDisk X B L ∧ isBoundedAnalyticDisk T X ∧ isBoundedAnalyticDisk T B ∧ isBoundedAnalyticDisk T L

def IsRegularFamily (ρ T : ℝ) (X V : ℂ → ComplexVec N) (Y : ℂ → ℂ → ComplexVec N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.periodPoints2) ∧
  ∃ (W : ℂ → ComplexVec N) (R : ℂ → ℂ → ComplexVec N), isBoundedAnalyticDisk T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, isBoundedAnalyticDisk T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure MetricCone3 (N n : ℕ) extends Cone N n where
  centeredComb : ComplexVec N → Fin N → Fin N → ℂ
  isGaussUnit : toCone.IsLogGramMetricMatrix centeredComb

namespace MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

def tripleForm (y V : ComplexVec N) : ℝ :=
  (1 + δ) * realQuadraticForm (Matrix.of (C.centeredComb y)) V - (n + 1 - δ) * projectiveMetricSq y V + leviForm2 φ y V

def IsGoodPoint3 (y : ComplexVec N) : Prop := ∃ V : Fin n → ComplexVec N, C.IsFrame2 y (Fin.cons y V) ∧
  ∑ j, C.tripleForm δ φ y (V j) < n ∧ Real.exp (-φ y) * normSq2 y ^ (n + 1) < blockMinGram (Fin.cons y V : Fin (n + 1) → ComplexVec N)

def isAdmissibleWeight2 : Prop := isScaleInvariantSmooth φ ∧ ∀ y ∈ C.periodPoints2, C.IsGoodPoint3 δ φ y

def infimumEnvelope (y : ComplexVec N) : ℝ := sInf {a | ∃ ψ, C.isAdmissibleWeight2 δ ψ ∧ ψ y = a}

def weightedGreenEnergy (X : ℂ → ComplexVec N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.tripleForm δ φ (X z) (deriv X z)

def diskFunctional (ε : ℝ) (X : ℂ → ComplexVec N) : ℝ := projectiveMetricSq (X 0) (deriv X 0) - C.weightedGreenEnergy δ φ X - ε * diskEnergy X

def IsAdmissibleDisc (x : ComplexVec N) (X : ℂ → ComplexVec N) : Prop := C.IsSmoothFormDisk X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1)

def isExtremalDisk (ε : ℝ) (x : ComplexVec N) (X : ℂ → ComplexVec N) : Prop :=
  C.IsAdmissibleDisc x X ∧ ∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X

def isFrameCertificate {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.periodPoints2, normSq2 y = 1 →
    (∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.IsTangent2 y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → ComplexVec N, C.IsFrame2 y (Fin.cons y b) →
      (∀ ξ : ComplexVec N, ξ ⬝ᵥ y = 0 → normSq2 (fun j => ξ ⬝ᵥ b j) =
        realQuadraticForm (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.tripleForm δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ blockMinGram (Fin.cons y b : Fin (n + 1) → ComplexVec N)

end MetricCone3

end ArithmeticCore.Hyperbolic2
