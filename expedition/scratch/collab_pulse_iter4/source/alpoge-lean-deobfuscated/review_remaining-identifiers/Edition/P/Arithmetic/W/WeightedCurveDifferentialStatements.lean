/- Reading edition
Defines weighted degree bounds, curve hypotheses and paired polynomial congruences, then
formulates their closure properties, a differential obstruction and bounds for monic
factors.
-/

import P.Arithmetic.W.WittLiftAuxiliaryStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section
variable {K : Type} [Field K]
def LaurentPoly (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def coeffwiseDerivative2 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def jacobianDeterminant (G u : K[X][X]) : K[X][X] := derivative G * coeffwiseDerivative2 u - coeffwiseDerivative2 G * derivative u
abbrev htPos2 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure CurveDifferentialHypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  ternaryWittCoeff : LaurentPoly a (a * N) G
  curvePolynomialIrreducible : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  hDegEq7 : Δ.natDegree = a * N * (N - 1)
  hShape3 : LaurentPoly a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  laurentBound : LaurentPoly a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  height_bound_of_offdiag : coeffwiseDerivative2 c = coeffwiseDerivative2 G ^ p * htPos2 p - G ^ (p - 1) * coeffwiseDerivative2 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeffwiseDerivative2 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def DegreeCompatible (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs qDouble R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * qDouble - b ^ p * coeffwiseDerivative2 G ^ p * qs - R'

def Condition (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  LaurentPoly a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ LaurentPoly a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def k1_2 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def WeightedMulStatement : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), LaurentPoly a n u → LaurentPoly a m v → LaurentPoly a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), LaurentPoly a n u → LaurentPoly a n v → LaurentPoly a n (u + v) ∧ LaurentPoly a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → LaurentPoly a n u → LaurentPoly a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), LaurentPoly a n u → LaurentPoly a (n - 1) (coeffwiseDerivative2 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), LaurentPoly a n u → LaurentPoly a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → LaurentPoly a (a * N) G → LaurentPoly a n u →
    LaurentPoly a n (u %ₘ G) ∧ LaurentPoly a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (LaurentPoly a (n + h.natDegree) (C h * u) ↔ LaurentPoly a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), LaurentPoly a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def pairedCongruenceClosure : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  CurveDifferentialHypotheses p a N G b c Δ →
  (∀ q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' →
    DegreeCompatible p G b c Δ (jacobianDeterminant G q - derivative G * htPos2 p * qDouble + coeffwiseDerivative2 G * X ^ (p - 1) * qs) (jacobianDeterminant G qs) (jacobianDeterminant G qDouble)
      (jacobianDeterminant G R - derivative G * htPos2 p * R') (jacobianDeterminant G R')) ∧
  (∀ w q qs qDouble R R' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → DegreeCompatible p G b c Δ (w * q) (w * qs) (w * qDouble) (w * R) (w * R')) ∧
  (∀ q qs qDouble R R' q₂ qsTwo hRTwo R₂ R₂' : K[X][X], DegreeCompatible p G b c Δ q qs qDouble R R' → DegreeCompatible p G b c Δ q₂ qsTwo hRTwo R₂ R₂' →
    DegreeCompatible p G b c Δ (q + q₂) (qs + qsTwo) (qDouble + hRTwo) (R + R₂) (R' + R₂')) ∧
  DegreeCompatible p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def differentialNondivisibility : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CurveDifferentialHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * jacobianDeterminant G R - R * jacobianDeterminant G R' - derivative G * htPos2 p * R' ^ 2

def FactorizationDegreeBound : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → LaurentPoly a (a * N : ℕ) G → LaurentPoly a (a * G₁.natDegree : ℕ) G₁ ∧ LaurentPoly a (a * G₂.natDegree : ℕ) G₂

end ArithmeticCore.D
