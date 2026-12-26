/- Reading edition
Defines regularity of rational tangent systems, compatible tangent bases, state reduction
and tangent dichotomy statements, plus recursive level and error constants that bound
heights through a descent tower.
-/

import P.Vojta.Q.QuantitativeDescentImplicationsPart2
import P.Arithmetic.S.SharpInequalityTangentReductionPart2
import P.Arithmetic.T.TangentHeightReductionFrameworkPart2
import P.Arithmetic.E.ExplicitRelativeHeightInequality

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht expTower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def isRegularAtPoint : Prop := IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsCompatible4 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evaluationHom2 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def CharZeroFieldReduction : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  isRegularAtPoint 𝓛 c a → ∃ v, IsCompatible4 𝓛 c a v

def PowerSeriesLifting : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  IsRegularSystemAt T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def RegularStateReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.Size2 g → isRegularAtPoint 𝓛 c a → HasBoundedRelation g h (a ∘ 𝓛.e) → ∃ (system2 : RationalPolynomialData (Fin d) 0) (c' : system2.γ → k),
    system2.Size2 ((g + 2) ^ (d + 3)) ∧ isRegularAtPoint system2 c' a ∧ system2.s + 1 = 𝓛.s ∧ height2 c' ≤ height2 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def zeroDimHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Size2 g → isRegularAtPoint 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height2 c

def SmallAuxPolynomialOrFormalTangentLifts : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.Size2 g → isRegularAtPoint 𝓛 c a →
  IsCompatible4 𝓛 c a v → (∀ i, Bounded2 g (ξ i)) → HasBoundedRelation (G g) (G g * height2 c) (a ∘ 𝓛.e) ∨ IsHeightRelation ξ a v

def BoundedTangentCoordinateExtension : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.Size2 g →
  isRegularAtPoint 𝓛 c a → IsCompatible4 𝓛 c a v → (∀ i, Bounded2 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (system2 : RationalPolynomialData (Fin 𝓛.s) r) (c' : system2.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ system2.s = 𝓛.s ∧ system2.Size2 (2 * g + 1) ∧
    height2 c' = height2 c ∧ IsTangentFrameAt system2 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ x l = aeval a P

def charpolyCoeffHeightComparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (lmulCharpolyCoeffs k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded2 e P → ht (aeval (lmulCharpolyCoeffs k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def TangentHeightMonotonicity : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → HasHeightGap (x ∘ f) (V.submatrix id f) g → HasHeightGap x V g'

def HeightComparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Size2 (2 ^ 2 ^ L) →
  isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L : ℕ) * (height2 c + logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k) ≤ ht x₀ →
  HasBoundedRelation (2 ^ 2 ^ factorialTowerBound d n L) (ht x₀ / (Q + 1)) (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e)

def descend_point_through_preimmersion (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => importedProjectiveLevelBound d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L

def descentHeightConstant (d n : ℕ) : ℕ := 2 * descend_point_through_preimmersion d n d (d + n + 2)
def descentLevelConstant (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => factorialTowerBound d n L + d + 3)^[d] (d + n + 2)

def StateReductionOfLift : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → RegularStateReduction
def ZeroDimensionalHeightBound : Prop := ∀ b G G', FourPointHypotheses.ForwardStep b G G' → Lang2.ImplicitDerivativeHeightBound G → boundedAlgebraicRelation b G → zeroDimHeightBound b G'
def FormalTangentLiftDichotomyReduction : Prop := PowerSeriesLifting → ∀ b G G', FourPointHypotheses.ForwardStep b G G' → QuotientHeightBound G → boundedAlgebraicRelation b G →
  SmallAuxPolynomialOrFormalTangentLifts b G'
def HeightIterationStep : Prop := heightScaleProperties → GrowthIterationProperties → CharZeroFieldReduction → (∀ d, SmallAuxPolynomialOrFormalTangentLifts d (importedProjectiveLevelBound d 3)) → BoundedTangentCoordinateExtension →
  charpolyCoeffHeightComparison → TangentHeightMonotonicity → InvariantTangentHeightBound → TowerExponentBound → HeightComparison
def TowerHeightBound : Prop := heightScaleProperties → RegularStateReduction → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3)) → charpolyCoeffHeightComparison → HeightComparison →
  ∀ d n : ℕ, sourceRelativeAt d n (descentHeightConstant d n) (descentLevelConstant d n)
def descentConstantsTowerBound : Prop := GrowthIterationProperties → ∀ d n : ℕ,
  descentHeightConstant d n ≤ expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  descentLevelConstant d n ≤ expTower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ArithmeticCore.UniformExplicitBoundsForm
