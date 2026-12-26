/- Reading edition
Defines polynomial charts with a primitive element and Bézout identity, and states the
algebraic and encoding conditions needed to construct verifiable chart certificates.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
public import P.AbelianHeights.P.PolynomialEliminationInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

def substituteLastLinearForm {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure PrimitiveElementChart (n : ℕ) where
  coefficients4 : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  numerator8 : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  offset21 : MvPolynomial (Fin (n + 1)) ℤ
  denominator5 : MvPolynomial (Fin (n + 1)) ℤ

namespace PrimitiveElementChart

variable {n : ℕ} (s : PrimitiveElementChart n)

def isBaseVariable (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def isBaseOrLastVariable (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def mainEquation : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def coordinateEquation (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.numerator8 x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.mainEquation (s.coordinateEquation '' s.others)

def CoordDual : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.isBaseVariable v) ∧
    (∀ v ∈ s.remainder.vars, s.isBaseOrLastVariable v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.isBaseVariable v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.numerator8 x).vars, s.isBaseOrLastVariable v) ∧
    (∀ v ∈ s.discriminant.vars, s.isBaseVariable v) ∧
    s.offset21 * s.mainEquation +
      s.denominator5 * pderiv (Fin.last n) s.mainEquation = s.discriminant

def RectangleRepresentation (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.CoordDual ∧ substituteLastLinearForm s.coefficients4 s.mainEquation ∈ P ∧
    (∀ x ∈ s.others, substituteLastLinearForm s.coefficients4 (s.coordinateEquation x) ∈ P) ∧
    substituteLastLinearForm s.coefficients4 s.leading ∉ P ∧ substituteLastLinearForm s.coefficients4 s.denominator ∉ P ∧
    substituteLastLinearForm s.coefficients4 s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.isBaseOrLastVariable v) →
      f.degreeOf (Fin.last n) < s.degree → substituteLastLinearForm s.coefficients4 f ∈ P → f = 0

def IsEliminationCertificate (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ target8 : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.CoordDual ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.mainEquation * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      substituteLastLinearForm s.coefficients4 Δ ^ N * substituteLastLinearForm s.coefficients4 e ^ N ∈ Ideal.ofList (ρ ++ target8)) ∧
    substituteLastLinearForm s.coefficients4 Δ ∉ Ideal.ofList (ρ ++ target8)

end PrimitiveElementChart

def PolynomialEncodingCompleteness : Prop :=
  interpretationLemmas →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : SparsePoly, c.toMvPolynomial2 n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List SparsePoly) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (SparsePoly.toMvPolynomial2 n)) →
      ∃ cs : List SparsePoly, cs.length = l.length ∧ (SparsePoly.sumProducts (cs.zip l)).toMvPolynomial2 n = f

def MinimalPrimePowerMultiplier : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def CharZeroMinimalPrimeExistence : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def IntegralLinearPrimitiveElement : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def AlgebraicGeneratorPolynomialData : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def PrimeChartExistence : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : PrimitiveElementChart n, s.RectangleRepresentation P

def PrimeChartFromGeneratorData : Prop :=
  IntegralLinearPrimitiveElement → AlgebraicGeneratorPolynomialData → PrimeChartExistence

def PrimeChartEquationSaturation : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : PrimitiveElementChart n), s.RectangleRepresentation P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def ChartSaturationFromDivision : Prop :=
  substitutionEliminationBound → pseudoDivisionBound2 → PrimeChartEquationSaturation

def ValidChartExistence : Prop :=
  ∀ (n : ℕ) (ρ target8 : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ target8) → c = 0) →
    ∃ (s : PrimitiveElementChart n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.IsEliminationCertificate Δ ρ target8

def ValidChartFromMinimalPrime : Prop :=
  MinimalPrimePowerMultiplier → CharZeroMinimalPrimeExistence → PrimeChartExistence → PrimeChartEquationSaturation →
    ValidChartExistence

def CheckedChartCertificateExistence : Prop :=
  ∀ (n : ℕ) (ρ target8 : List SparsePoly),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ target8).map (SparsePoly.toMvPolynomial2 n)) → c = 0) →
    ∃ s : ChartCertificate2, s.check n ρ target8 = true ∧
      (s.substitutedDelta n).toMvPolynomial2 n ∉ Ideal.ofList ((ρ ++ target8).map (SparsePoly.toMvPolynomial2 n))

def CheckedCertificateFromValidChart : Prop :=
  interpretationLemmas → PolynomialEncodingCompleteness → ValidChartExistence → CheckedChartCertificateExistence

def ReductionFromCheckedCertificates : Prop :=
  interpretationLemmas → PolynomialEncodingCompleteness → CheckedChartCertificateExistence → checkCover_complete

end ArithmeticCore.AbelianHeights2
