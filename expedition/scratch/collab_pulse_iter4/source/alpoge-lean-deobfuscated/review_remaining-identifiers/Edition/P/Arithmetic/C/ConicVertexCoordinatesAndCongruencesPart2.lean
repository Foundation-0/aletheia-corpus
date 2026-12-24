/- Reading edition
Defines integer coordinates and exponents attached to vertex inputs of the conic
parametrization and states the certificate and congruence transfer properties these
coordinates are expected to satisfy modulo pⁿ.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductionsPart2
import P.Arithmetic.C.ConstantTupleReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial ConstantTuple2

section NullstellensatzBounds
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def vertexCoordValue (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => vertexInput (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def vertexCoordExponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end NullstellensatzBounds

def RuleSystemBaseWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : RuleParameters ι φ s k), 1 ≤ k →
  ∀ l, (ruleSystem ι κ φ n s k x).τ l ≤ 1

def conicApproxCertificate : Prop := GridEvaluationLogHeightBound → ConstantTupleScaleBounds → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : RuleParameters ι φ s k),
    (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) * (integerLogHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, SmallHeight k ((Q + 1) * importedConstantSizeC k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → ApproximatesRuleData x g τ γ →
    AdmissibleCoordinates (ruleSystem ι κ φ n s k x) Q J q (vertexCoordValue (s := s) (k := k) n y w ρ pl) (vertexCoordExponent (s := s) (k := k) n e pl)

def conicCongruenceTransfer : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  scaledCongruence q ((p : ℤ) ^ n) y e z →
  (∀ v, scaledCongruence q ((p : ℤ) ^ n) (vertexCoordValue (s := s) (k := k) n y w ρ pl v) (vertexCoordExponent (s := s) (k := k) n e pl v)
      (vertexInput (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end ArithmeticCore.E.PositivelyHomogeneous
