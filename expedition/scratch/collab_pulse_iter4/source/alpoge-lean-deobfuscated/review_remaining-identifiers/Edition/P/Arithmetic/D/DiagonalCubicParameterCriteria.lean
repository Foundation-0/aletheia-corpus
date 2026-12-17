/- Reading edition
Defines a diagonal cubic family, universal solutions and valuation criteria for parameter
finiteness, derivation integrality and exclusion of intermediate fields carrying specified
regular pluriforms.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 IntermediateField

namespace ArithmeticCore.DiagonalCubicParameters

def sexticDiagonalCubic {A : Type} [CommRing A] (t u v x y z : A) : A := (u ^ 2 + (t ^ 6 - 1) * v ^ 2) * x ^ 3 +
  (t ^ 6 - 1) * (u ^ 2 + 2 * (t ^ 6 - 1) * v ^ 2) * y ^ 3 + (t ^ 6 - 1) ^ 2 * (u ^ 2 + 3 * (t ^ 6 - 1) * v ^ 2) * z ^ 3

def DivisorialExtensionExclusion (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop := ∀ (K' : Type) [Field K']
  [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', IsDivisorial2 k n O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), 0 < p → ¬ HasValuativeForms k E p

def UniversalSolution (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t u x y : K) : Prop :=
  adjoin k {t, u, x, y} = ⊤ ∧ AlgebraicIndependent k ![t, x, y] ∧ sexticDiagonalCubic t u 1 x y 1 = 0

def Integral : Prop := ∀ (k : Type) [Field k] [CharZero k], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t u x y : K),
  UniversalSolution k t u x y ∧ ∀ P : MvPolynomial (Fin 4) k, aeval ![t, u, x, y] P = 0 ↔ sexticDiagonalCubic (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P

def UniversalSolutionExclusion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  UniversalSolution k t u x y → DivisorialExtensionExclusion k K 3

def FiniteSolutionParameters : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∃ u v x y z : F, (u ≠ 0 ∨ v ≠ 0) ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ sexticDiagonalCubic t u v x y z = 0}.Finite

def SexticDiagonalCubicSolutionNonDensity : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  ∃ P : MvPolynomial (Fin 4) F, ¬ sexticDiagonalCubic (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P ∧
    ∀ a : Fin 4 → F, sexticDiagonalCubic (a 0) (a 1) 1 (a 2) (a 3) 1 = 0 → eval a P = 0

def SolutionValuationSquareBound : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) (t u v x y z : F), O.valuation 6 = 1 →
  (u ≠ 0 ∨ v ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → sexticDiagonalCubic t u v x y z = 0 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2

def FiniteSquareBoundParameters : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2}.Finite

def IsUniformizerOn {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (S : Set Ω) (π : Ω) : Prop :=
  π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a ∈ S, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def TranscendentalUniformizer : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (ϖ : Ω), Transcendental L ϖ →
  (∃ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) ∧ O.valuation ϖ < 1) ∧
    ∀ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) → O.valuation ϖ < 1 → IsUniformizerOn O (adjoin L {ϖ}) ϖ

def RadicalUniformizerTransfer : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (n : ℕ), 0 < n →
  IsUniformizerOn O (Set.range (algebraMap M Ω)) ϖ → r ^ n ∈ Set.range (algebraMap M Ω) →
    O.valuation r ^ n = O.valuation ϖ → IsUniformizerOn O (adjoin M {r}) r

def QuadraticUniformizerPreservation : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (j : ℤ),
  O.valuation 2 = 1 → IsUniformizerOn O (Set.range (algebraMap M Ω)) ϖ → r ^ 2 ∈ Set.range (algebraMap M Ω) →
    O.valuation r = O.valuation ϖ ^ j → IsUniformizerOn O (adjoin M {r}) ϖ

def DivisorialComap : Prop := ∀ (k K Ω : Type) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω] (n : ℕ) (O : ValuationSubring Ω), IsDivisorial2 k n O →
    IsDivisorial2 k n (O.comap (algebraMap K Ω))

def SubfieldUniformizerDichotomy : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (ξ : Ω)
  [FiniteDimensional (adjoin L {ξ}) Ω] (O : ValuationSubring Ω) (S : Subfield Ω), (∀ a : L, algebraMap L Ω a ∈ O) →
    (∀ a ∈ S, a ∈ O) ∨ ∃ π ∈ S, IsUniformizerOn O S π

def DerivationIntegralityUnderAlgebraicExtension : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
  (M M' : IntermediateField k Ω) (π : Ω) (D : Derivation k Ω Ω), (∀ a : k, algebraMap k Ω a ∈ O) → M ≤ M' →
  (∀ a ∈ M', IsAlgebraic M a) → π ∈ M → IsUniformizerOn O M' π → (∀ a ∈ M, a ∈ O → D a ∈ O) → ∀ a ∈ M', a ∈ O → D a ∈ O

def QuarticRadicalDerivationIntegrality : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (O : ValuationSubring Ω) (ξ w : Ω)
  (q : Polynomial L) (D : Derivation L Ω Ω), (∀ a : L, algebraMap L Ω a ∈ O) → Transcendental L ξ → q.natDegree ≤ 4 →
    w ^ 2 = Polynomial.aeval ξ q → D ξ = w → ∀ a ∈ adjoin L {ξ, w}, a ∈ O → D a ∈ O

def UniformJacobianDenominator : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (g : Fin p → E) (D₀ : Fin p → Derivation k E E) (D : Derivation L Ω Ω), L.FG → HasTrdeg2 L Ω 1 →
  IsTranscendenceBasis k g → (∀ a i, D₀ a (g i) = if a = i then 1 else 0) → (∃ i, D (g i) ≠ 0) → ∃ ψ : Ω, ψ ≠ 0 ∧
    ∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ z : Fin p → E, (∀ i, (z i : Ω) ∈ O ∧ D (z i) ∈ O) →
      ψ * ((Matrix.of fun a i => D₀ a (z i)).det : E) ∈ O

def ValuativeFormsAlgebraicityCriterion : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (D : Derivation L Ω Ω), L.FG → HasTrdeg2 L Ω 1 → D ≠ 0 → HasValuativeForms k E p →
    (∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ a ∈ E, a ∈ O → D a ∈ O) → ∀ a ∈ E, IsAlgebraic L a

def TwoQuarticPresentations : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t u x y s : Ω),
  AlgebraicIndependent k ![t, x, y] → sexticDiagonalCubic t u 1 x y 1 = 0 → s ^ 3 = t ^ 6 - 1 → ∃ l : Fin 2 → Ω,
    AlgebraicIndependent k ![t, l 0, l 1] ∧ ∀ i, ∃ (ξ w : Ω) (q : Polynomial (adjoin k {s, t, l i})),
      Transcendental (adjoin k {s, t, l i}) ξ ∧ q.natDegree ≤ 4 ∧ w ≠ 0 ∧ w ^ 2 = Polynomial.aeval ξ q ∧
        ∀ a ∈ ({u, x, y} : Set Ω), a ∈ adjoin (adjoin k {s, t, l i}) {ξ, w}

def ValuativeFormsAlgebraicOverParameter : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  UniversalSolution k t u x y → ∀ (K' : Type) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
  [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', IsDivisorial2 k 3 O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), HasValuativeForms k E p →
      ∀ a ∈ E, IsAlgebraic (adjoin k {algebraMap K K' t}) a

def CubicRatioSquareObstruction : Prop := ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (T r : κ) (x y β : K), T ≠ 0 →
  AlgebraicIndependent κ ![x, y] → β ∈ adjoin κ {x, y} →
    β ^ 2 * (x ^ 3 + algebraMap κ K (2 * T) * y ^ 3 + algebraMap κ K (3 * T ^ 2)) =
      algebraMap κ K r * (x ^ 3 + algebraMap κ K T * y ^ 3 + algebraMap κ K (T ^ 2)) → β = 0

def ParameterFieldRelativelyClosed : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  UniversalSolution k t u x y → ∀ a : K, IsAlgebraic (adjoin k {t}) a → a ∈ adjoin k {t}

def CompatibleValuationExtension : Prop := ∀ (κ K K' : Type) [Field κ] [CharZero κ] [Field K] [Field K'] [Algebra κ K] [Algebra κ K']
  [Algebra K K'] [IsScalarTower κ K K'] [FiniteDimensional K K'] (O : ValuationSubring K) (O₁ : ValuationSubring K'),
  (∀ a : K, IsAlgebraic κ a → a ∈ Set.range (algebraMap κ K)) →
  (∀ a : κ, algebraMap κ K a ∈ O ↔ algebraMap κ K' a ∈ O₁) → ∃ O' : ValuationSubring K',
    (∀ a : K, algebraMap K K' a ∈ O' ↔ a ∈ O) ∧ ∀ a : K', IsAlgebraic κ a → (a ∈ O' ↔ a ∈ O₁)

def DivisorialPowerObstruction : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  UniversalSolution k t u x y → ∀ (ϖ : K) (e : ℕ), (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k K c) → 1 < e →
    ∃ O : ValuationSubring K, IsDivisorial2 k 3 O ∧ O.valuation ϖ < 1 ∧ ∀ a : K, O.valuation a ^ e ≠ O.valuation ϖ

def UniformizerPluriformExclusion : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t : Ω)
  (E M : IntermediateField k Ω) (p : ℕ), Transcendental k t → t ∈ M → E ≤ M → (∀ a ∈ M, IsAlgebraic (adjoin k {t}) a) →
  (∀ (O : ValuationSubring Ω) (ϖ : Ω), (∀ a : k, algebraMap k Ω a ∈ O) → (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k Ω c) →
    O.valuation ϖ < 1 → IsUniformizerOn O M ϖ) → 0 < p → ¬ HasValuativeForms k E p

end ArithmeticCore.DiagonalCubicParameters
