/- Reading edition
Defines positive characteristic curve hypotheses and formulates implications from a
multiplication rank bound to bounded congruence pairs and then to pointwise nonvanishing.
-/

import P.Arithmetic.B.BoundedCurveCongruenceStatements

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial D

section
variable {K : Type} [Field K]
structure CurveDifferentialHypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  ternaryWittCoeff : LaurentPoly a (a * N) G
  curvePolynomialIrreducible : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  hDegEq7 : Δ.natDegree ≤ a * N * (N - 1)
  hShape3 : LaurentPoly a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  laurentBound : LaurentPoly a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  height_bound_of_offdiag : coeffwiseDerivative2 c = coeffwiseDerivative2 G ^ p * htPos2 p - G ^ (p - 1) * coeffwiseDerivative2 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeffwiseDerivative2 G)) →
    h.natDegree + N < Δ.natDegree

def pPlusCeilDivTwice (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def Condition (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  LaurentPoly a ((p * Δ.natDegree : ℕ) - k) R ∧ LaurentPoly a ((p * Δ.natDegree : ℕ) - k - pPlusCeilDivTwice p N) R'
end

def k1_2 (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def wittDen (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def pairedCongruenceClosure : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ →
  (∀ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' →
    DegreeCompatible p G b c Δ (jacobianDeterminant G q - derivative G * htPos2 p * qDouble + coeffwiseDerivative2 G * X ^ (p - 1) * qs) (jacobianDeterminant G qs) (jacobianDeterminant G qDouble)
      (jacobianDeterminant G R - derivative G * htPos2 p * R') (jacobianDeterminant G R')) ∧
  (∀ w q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → DegreeCompatible p G b c Δ (w * q) (w * qs) (w * qDouble) (w * R) (w * R')) ∧
  (∀ q qs qDouble R R' q₂ qsTwo hRTwo R₂ R₂' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → DegreeCompatible p G b c Δ q₂ qsTwo hRTwo R₂ R₂' →
    DegreeCompatible p G b c Δ (q + q₂) (qs + qsTwo) (qDouble + hRTwo) (R + R₂) (R' + R₂')) ∧
  DegreeCompatible p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def differentialNondivisibility : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * jacobianDeterminant G R - R * jacobianDeterminant G R' - derivative G * htPos2 p * R' ^ 2

def CurveDifferentialRankLowerBound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p)))))

def existsBoundedNondivisiblePair : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' ∧ Condition p a N Δ ((k1_2 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def boundedPairOfRankBound : Prop := CurveDifferentialRankLowerBound → existsBoundedNondivisiblePair

def existsPointwiseNonvanishingPair : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, evalBivariate8 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' ∧ Condition p a N Δ (k1_2 p N : ℤ) R R' ∧
      evalBivariate8 R t0 s0 + evalBivariate8 R' t0 s0 * t1 ≠ 0
def pointwisePairOfNondivisibility : Prop := existsBoundedNondivisiblePair → pairedCongruenceClosure → differentialNondivisibility → existsPointwiseNonvanishingPair

def boundedCongruenceRepresentatives : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → Condition p a N Δ 0 R R' →
    ∃ q' hqPrimeData qThird : K[X][X], DegreeCompatible p G b c Δ q' hqPrimeData qThird R R' ∧ LaurentPoly a (wittDen p a N : ℕ) q' ∧
      LaurentPoly a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) hqPrimeData ∧ LaurentPoly a ((wittDen p a N : ℤ) - 2 * p) qThird

end ArithmeticCore.EffectiveDiophantineBounds
