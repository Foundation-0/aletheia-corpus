/- Reading edition
Defines a matrix power normalization condition, a subgroup counting principle and
quantitative reduction statements with explicit dimension-dependent exponents for primes
greater than three.
-/

import P.PureShimura.G.GaloisInvariantMatrixUnitsAndDelta
import P.PureShimura.A.AdelicUnitGroupMembership
import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations
import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.PadicQuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel PureShimura2.LatticeModel.Reduction16 PureShimura2.Datum2
open PureShimura2.L (harm)
open PureShimura2.Transfer4 (logT queryKey Lower2)
def mul_supported (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def BoundedPowerCorrection : Prop := ∀ n (L : LieLattice2 n) (q : ℕ) [Fact q.Prime] (x : (SquareMatrix n ℚ_[q])ˣ), (killingMatrix2 L ℚ).det ≠ 0 → harm L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (SquareMatrix n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ mul_supported n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ mul_supported n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime]
def FieldInequalityAt {X : Prop} {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (_ : X = forAllLargePrimeData Q) (e : Environment D C p)
    (c : ℕ) : Prop := Q e c
def natSmulCancels (e : Environment D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), CommutingPairData e P γ θ g N N₁ → g.1 ∈ LinearGroup D p →
  (∀ t ∈ T, LevelBounded N₂ t ∧ ∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ LinearGroup D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def On2 (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime] (e : Environment D C p), 3 < p → Q e
def SmallPointGapAndCounting : Prop := On2 fun e => ∀ c₁ c₂ c₃ c₄ lastConst, FieldInequalityAt (rfl : compatibleLevelsExist = forAllLargePrimeData _) e c₁ → FieldInequalityAt (rfl : LatticeModel.AdaptedPolynomialBasis = forAllLargePrimeData _) e c₂ → FieldInequalityAt (rfl : RationalImageAndCanonicalHeightBound = forAllLargePrimeData _) e c₃ →
  FieldInequalityAt (rfl : PigeonholeBound = forAllLargePrimeData _) e c₄ → FieldInequalityAt (rfl : BoundedStabilizerCard = forAllLargePrimeData _) e lastConst → natSmulCancels e (2 * c₄ + lastConst + 1)
def ReductionFromSubgroupCounting : Prop := On2 fun {D C p _} e => ∀ c c₁ c₂ c₃, E.SourceSlot D → natSmulCancels e c → FieldInequalityAt (rfl : compatibleLevelsExist = forAllLargePrimeData _) e c₁ → FieldInequalityAt (rfl : LatticeModel.AdaptedPolynomialBasis = forAllLargePrimeData _) e c₂ →
  0 < c₃ → FieldInequalityAt (rfl : BoundedThetaSetupExists = forAllLargePrimeData _) e c₃ → ∀ (P : CoordinateFamily e) b γ u t θ N (w : ℕ → IntGL D.n) w' 𝔱 U x, ExpansionTermIndex P b γ → C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ →
    Nat.Coprime N p → LatticeModel.thetaChar D t θ N → ad D.L ℝ P.y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 → HasTaggedMatrixLimit (fun M => (w M).1) w' → BoxTagIndex e γ θ w'⁻¹ 𝔱 →
    x ∈ D.subspaceSlice U P.y → (∀ z ∈ 𝔱, w' *ᵥ alpha_coroot p z ∈ padicSpan p U) → (∀ M, logT p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → QuantitativeReduction.segmentLocalData (mul_supported D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def exponentBoxCard (n : ℕ) : ℕ := (4 * Params.K n + 1) ^ n
def vanishingDegreeBound (n k : ℕ) : ℕ := (n * (exponentBoxCard n * (4 * Params.K n) + 1) ^ (4 * Params.K n) + 1 + 1) * (4 * Params.K n) * exponentBoxCard n + n * (n * (k * (exponentBoxCard n * (4 * Params.K n))))
def coordinateSubspace (n k : ℕ) : ℕ := ((2 * vanishingDegreeBound n k + 3) * vanishingDegreeBound n k * 2 * k + 1) * (n * n + 1)
def DeltaBoundFromSubgroupCounting : Prop := On2 fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.SourceSlot D → natSmulCancels e c → FieldInequalityAt (rfl : LatticeModel.AdaptedPolynomialBasis = forAllLargePrimeData _) e c₂ → FieldInequalityAt (rfl : BoundedThetaSetupExists = forAllLargePrimeData _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (coordinateSubspace D.n (mul_supported D.n) + (coordinateSubspace D.n (mul_supported D.n) + 1) * coordinateSubspace D.n (mul_supported D.n)) ≤ c' →
  ∀ (P : CoordinateFamily e) b γ u E f x w 𝔱 δ₀ δ, ExpansionTermIndex P b γ → C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ → SourceHypotheses.shareChannel C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    QuantitativeReduction.hasBoundedIntegralGenerator p (p ^ c') δ

end PureShimuraBounds2.PadicQuantitativeReduction
