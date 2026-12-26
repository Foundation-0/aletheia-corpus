/- Reading edition
Defines period representations and formulates conditions on holomorphic branches, weighted
approximation, polynomial representation, and the existence of large linearly independent
families.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

def evalAt4 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : ComplexVec n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure PeriodRepresentation (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  additional_joint_input_proof : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  hDisc7 : additional_joint_input_proof ≠ 0
  hBezout4 : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C additional_joint_input_proof

namespace PeriodRepresentation
variable (Z : PeriodRepresentation n)

def periodPoints2 : Set (ComplexVec n × ℂ) := {p | evalAt4 Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.additional_joint_input_proof ≠ 0}

def IsLocalSection (U : Set (ComplexVec n)) (t : ComplexVec n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.periodPoints2

def isHolomorphicOnBranches (h : ComplexVec n × ℂ → ℂ) : Prop := ∀ U t, Z.IsLocalSection U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def scaledEvalPower (a : ℕ) (ξ : ComplexVec n) : ℝ := (‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ / (2 + normSq2 ξ) ^ a) ^ a

def isViscosityPshOnBranches (w : ComplexVec n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.IsLocalSection U t → IsExpBounded2 U (fun ξ => w (ξ, t ξ)) ∧ isViscosityPsh U fun ξ => w (ξ, t ξ)

def hasLocalMongeAmpereBound (w : ComplexVec n × ℂ → ℝ) : Prop := ∀ U t, Z.IsLocalSection U t → IsExpBounded2 U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, isViscosityMongeAmpereBound (ball y r) c fun ξ => w (ξ, t ξ)

def hasUniformWeightedMassBound (a : ℕ) (w : ComplexVec n × ℂ → ℝ) (h : ComplexVec n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.IsLocalSection U t →
  mass2 U (fun ξ => Z.scaledEvalPower a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def normalizedPolynomialEval {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : ComplexVec n × ℂ) : ι → ℂ :=
  fun i => evalAt4 (S i) p / MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e

end PeriodRepresentation

def RootMonodromy : Prop := ∀ (n N e : ℕ) (Z : PeriodRepresentation n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.periodPoints2.Nonempty ∧ (∀ p ∈ Z.periodPoints2, ∀ U t, Z.IsLocalSection U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.periodPoints2] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.periodPoints2, Z.scaledEvalPower a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + normSq2 p.1) ^ a ∧ ∃ t, Z.IsLocalSection (ball p.1 (Z.scaledEvalPower a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.scaledEvalPower a p.1), ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ∧
      ‖Z.normalizedPolynomialEval S e (ξ, t ξ) - Z.normalizedPolynomialEval S e p‖ ≤ 1 / 2

def HolomorphicRootNeighborhood : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ (Ω : Set (ComplexVec (n + 1))) (root : ComplexVec (n + 1) → ℂ) (a : ℕ),
  isPseudoconvexDomain Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.periodPoints2 ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.periodPoints2, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.scaledEvalPower a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def weightedHolomorphicApproximation : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ a : ℕ, ∀ (U : Set (ComplexVec n)) (t : ComplexVec n → ℂ) (y₀ : ComplexVec n)
  (r : ℝ), Z.IsLocalSection U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : ComplexVec n × ℂ → ℝ) (l : ℝ) (g : ComplexVec n → ℂ),
    Z.isViscosityPshOnBranches w → 0 < l → isTestFunctionOn (ball y₀ r) g → ∃ h, Z.isHolomorphicOnBranches h ∧
      Z.hasUniformWeightedMassBound a (fun p => w p + l * Real.log (1 + normSq2 p.1)) h ∧
      ENNReal.ofReal l * mass2 (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ)) ≤
        C * mass2 (ball y₀ r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))

def polynomialGrowthRepresentation : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ e : ℕ, ∀ h, Z.isHolomorphicOnBranches h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.periodPoints2, ‖h p‖ ≤ B * (1 + normSq2 p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.periodPoints2, evalAt4 S p = MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e * h p

def independentHolomorphicFamily : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (w : ComplexVec n × ℂ → ℝ), 0 < n → Z.hasLocalMongeAmpereBound w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → ComplexVec n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.isHolomorphicOnBranches (h i) ∧ Z.hasUniformWeightedMassBound a (fun p => m * w p + τ * m * Real.log (1 + normSq2 p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.periodPoints2, ∑ i, c i * h i p = 0) → c = 0

def LowerDegreeGradientBound : Prop := ∀ (n N e a : ℕ) (Z : PeriodRepresentation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e) → ∃ E E' : ℕ, ∀ (h : ComplexVec n × ℂ → ℂ) (w : ComplexVec n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.isHolomorphicOnBranches h → Z.hasUniformWeightedMassBound a w h →
    (∀ p ∈ Z.periodPoints2, w p ≤ A + j * Real.log (1 + normSq2 p.1) - i * Real.log (normSq2 (Z.normalizedPolynomialEval X e p))) → ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
      ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ E * h p‖ ^ 2 * normSq2 (Z.normalizedPolynomialEval X e p) ^ i ≤ B * (1 + normSq2 p.1) ^ (j + E')

def independentPolynomialFamily : Prop := ∀ (n N e b : ℕ) (Z : PeriodRepresentation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : ComplexVec n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e) → Z.hasLocalMongeAmpereBound w →
  (∀ p ∈ Z.periodPoints2, w p ≤ A + a * Real.log (1 + normSq2 p.1) - b * Real.log (normSq2 (Z.normalizedPolynomialEval X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
        ‖evalAt4 (S i) p‖ ^ 2 * normSq2 (Z.normalizedPolynomialEval X e p) ^ (b * m) ≤ B * (1 + normSq2 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end ArithmeticCore.Hyperbolic2
