/- Reading edition
Defines lifts of symmetries to a rational representation and local factor networks with
bounded denominators, then states transfer, rank-drop, index-closure and
period-realization principles with their input implications.
-/

import P.PureShimura.M.ModularFunctionBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily)

section
variable {D : Datum2} {m : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ) (z : SquareMatrix m ℝ)
def rhoCombination (x : Vec2 D.n ℝ) : SquareMatrix m ℝ := ∑ k, x k • realSquareMatrix (ρ k)
def Lift (h : SquareMatrix D.n ℝ) (A : SquareMatrix m ℝ) : Prop := Aᵀ * realSquareMatrix ψ * A = realSquareMatrix ψ ∧ A * realSquareMatrix a = realSquareMatrix a * A ∧ ∀ x, A * rhoCombination ρ x = rhoCombination ρ (h *ᵥ x) * A
structure HasLocalFactorNetwork (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (e : Fin 2 → SquareMatrix m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : isIrreducibleDatum D ∧ y ∈ D.X ∧ |(killingMatrix2 D.L ℤ).det| ≤ X ∧ ∀ i, reindexRat (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ IsPositiveDefiniteAt ρ ψ z y
  hCommutant2 : ∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  lieCenter : ∀ i (c : SquareMatrix m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, hasBoundedDenominator X (ρ k)) ∧ hasBoundedDenominator X ψ ∧ hasBoundedDenominator X ψ⁻¹ ∧ hasBoundedDenominator 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, hasBoundedDenominator X (t i) ∧ hasBoundedDenominator X (e i)
  trace_height_bound : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, reindexRat (t i) v = v → (rhoCombination ρ v ^ 2 * realSquareMatrix (e i)).trace = q * hPolar D y v) ∧
    ∀ v, |(rhoCombination ρ v ^ 2).trace| ≤ X * hPolar D y v
def shareChannel {D₀ : Datum2} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → SquareMatrix m₀ ℚ) (backMap a₀ : SquareMatrix m₀ ℚ) (z₀ : SquareMatrix m₀ ℝ)
    (e₀ : Fin 2 → SquareMatrix m₀ ℚ) (e : Fin 2 → SquareMatrix m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] SquareMatrix m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (hasBoundedDenominator 1 b.1 → hasBoundedDenominator X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * backMap = backMap * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (realSquareMatrix a₀) P → z = Polynomial.aeval (realSquareMatrix (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def HasIntertwiningLift (h : SquareMatrix D.n ℝ) (e e' : SquareMatrix m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ realSquareMatrix e' * A = A * realSquareMatrix e
def doubledPeriodMatrix (y : Vec2 D.n ℝ) : SquareMatrix m ℝ := (2 : ℝ) • rhoCombination ρ y + z
def LiftsCompatibly {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : SquareMatrix m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : SquareMatrix m ℤ), 0 < N → 3 ∣ N →
  sameValueAt (d * N) g 1 → (Transfer4.queryKey g)ᵀ * ψ * Transfer4.queryKey g = ψ → Transfer4.queryKey g * (1 - e) = 1 - e →
  (∀ c, hMem8 c ∈ Intertwining2 ρ a φ → e * c * e * Transfer4.queryKey g = Transfer4.queryKey g * (e * c * e)) → ∃ (G : SquareMatrix m ℤ) (γ : IntGL D.n), sameValueAt N G 1 ∧ sameValueAt N γ.1 1 ∧
    Lift ρ ψ a (realSquareMatrix (queryKey γ)) (realSquareMatrix (Transfer4.queryKey G)) ∧ Transfer4.queryKey G * e = Transfer4.queryKey g * e ∧ (∀ c ∈ Intertwining2 ρ a φ, c * hMem8 (Transfer4.queryKey G) = hMem8 (Transfer4.queryKey G) * c) ∧
      ∃ γ', queryKey γ * φ = φ * γ'
end
def UniformBoundStatement3 (P : ℕ → ∀ (D : Datum2) {m : ℕ}, (Fin D.n → SquareMatrix m ℚ) → SquareMatrix m ℚ → SquareMatrix m ℚ → SquareMatrix m ℝ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) →
    (Fin 2 → SquareMatrix m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : Datum2) ρ ψ a z y t e X q, D.n ≤ n →
  HasLocalFactorNetwork (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def linearGrowth : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ → IsPositiveDefiniteAt ρ₀ backMap z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → ∃ m ρ ψ a z e, HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e ((X + 2) ^ c) q ∧
    shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e ((X + 2) ^ c)
def BoundedResidueBasisDegree : Prop := UniformBoundStatement3 fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ FrameworkConditions D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, IsPositiveDefiniteAt ρ ψ z y) ∧
  (∀ B α i, neatCompatibleMonoid D B α → ∃ e', HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e' ∧ hasBoundedDenominator ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.level2 3,
    queryKey γ * α * t i * α⁻¹ = α * t i * α⁻¹ * queryKey γ → HasIntertwiningLift ρ ψ a (realSquareMatrix (queryKey γ * α)) (e i) e') ∧
  ∀ γ ∈ D.level2 3, ∃ A : SquareMatrix m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (Transfer4.queryKey A)ᵀ * ψ * Transfer4.queryKey A).trace ≤ (X + 2) ^ c ∧ Transfer4.queryKey A * a = a * Transfer4.queryKey A ∧
    ∀ x, realSquareMatrix (Transfer4.queryKey A) * rhoCombination ρ x = rhoCombination ρ (act2 γ x) * realSquareMatrix (Transfer4.queryKey A)
def boundedResidueOfInputs : Prop := QuadraticFieldExtensionBound → NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → nearbyBoundedFixedPoint → BoundedThetaSetupExists → BoundedResidueBasisDegree
def rankDropBound : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q → shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, neatCompatibleMonoid D B (α i) ∧ l i * α i = α i * t i ∧ HasIntertwiningLift ρ ψ a (realSquareMatrix (α i)) (e i) (e' i)) →
    nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def rankDropBoundOfInputs : Prop := QuadraticFieldExtensionBound → EmbeddingConjugacy → BoundedResidueBasisDegree → rankDropBound
def IsPrimrecBoundedIndex {m : ℕ} (a : SquareMatrix m ℚ) (u : Fin 2 → SquareMatrix m ℝ) (j : SquareMatrix m ℝ) (e : Fin 2 → SquareMatrix m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (realSquareMatrix (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, realSquareMatrix (e i) *ᵥ v = v → realSquareMatrix (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def ClassificationStatement : Prop := UniformBoundStatement3 fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0) → ∃ u : Fin 2 → SquareMatrix m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ FrameworkConditions D ∧ h i *ᵥ y = x ∧
    HasIntertwiningLift ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → IsPrimrecBoundedIndex a u (doubledPeriodMatrix ρ z x) e'
def indexClosureOfInputs : Prop := QuadraticFieldExtensionBound → BoundedResidueBasisDegree → ClassificationStatement
def symplecticPeriodRealization : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : SquareMatrix m ℚ) (X : ℕ) (u : Fin 2 → SquareMatrix m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → hasBoundedDenominator X ψ → hasBoundedDenominator X ψ⁻¹ → hasBoundedDenominator 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ u i ^ 2 = -1) → (∃ Q : SquareMatrix m ℝ, Q.PosDef ∧ (realSquareMatrix a)ᵀ * Q = -(Q * realSquareMatrix a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → CoordinateFamily g) (Z : Fin 2 → Set (MatrixFamily g ℤ)), (∀ i, τ i ∈ Siegel2.siegelProof g ∧
    Siegel2.hcLe2 (τ i) ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' Z i) ∧ ∀ A ∈ Z i, symplecticTrace A ≤ (X + 2) ^ c ∧ Siegel2.IsInfinitesimallySymplectic A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : SquareMatrix m ℝ) (e : Fin 2 → SquareMatrix m ℚ) (B : ℕ), Q.PosDef → j * realSquareMatrix a = realSquareMatrix a * j → jᵀ * realSquareMatrix ψ + realSquareMatrix ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ hasBoundedDenominator B (e i) ∧ j * realSquareMatrix (e i) = realSquareMatrix (e i) * j ∧
        j ^ 2 * realSquareMatrix (e i) = -realSquareMatrix (e i) ∧ Q * realSquareMatrix (e i) = realSquareMatrix ψ * j * realSquareMatrix (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → IsPrimrecBoundedIndex a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ Siegel2.SymplecticIndex g) (Fin m ⊕ Siegel2.SymplecticIndex g) ℚ, Db ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (Siegel2.hcLe2 (τ 0)) =
          fromBlocks j 0 0 (Siegel2.hcLe2 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def ResiduePowerLifting : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ →
  FixedLocusEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight2 H₀ y' s₀ → FixedLocusEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ Intertwining2 ρ₀ a₀ φ₀, b * hMem8 e₁ = hMem8 e₁ * b) →
  DualityCondition ρ₀ backMap a₀ (reindexRat φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q → shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X → neatCompatibleMonoid D X α →
    l * α = α * t i → HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e' → FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) → hasBoundedDenominator 1 φ → φ * ι' = α * ι * φ₀ → AdmissibleExtension H₀ H ι' X X →
    ExponentVector H ι' s₀ s → HasCompatibleGaloisLift H X (s j) l' → FixedLocusEmbedding H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ hasBoundedDenominator d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ hMem8 e'' ∈ Intertwining2 ρ a (φ * φ') ∧ (∀ x, complexRho ρ (hMem8 (φ * φ') *ᵥ x) * hMem8 e'' = 0 → x = 0) ∧
      LiftsCompatibly ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ IsTrivialOn H (realSquareMatrix l'), ∀ b ∈ Intertwining2 ρ a (φ * φ'), hMem8 e'' * b * hMem8 e'' * complexRho ρ (permutationTags (reindexRat φ x + reindexRat (α * ι) c₀)) =
        complexRho ρ (permutationTags (reindexRat φ x + reindexRat (α * ι) c₀)) * (hMem8 e'' * b * hMem8 e'')
def residueLiftingOfInputs : Prop := boundedIntegralKernelStatement → boundedUnitGenerators → BoundedResidueBasisDegree → ResiduePowerLifting
def fieldConstructionOfInputs : Prop := QuadraticFieldExtensionBound → NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → nearbyBoundedFixedPoint → BoundedThetaSetupExists → AuxiliaryPolynomialExistence4 → GlobalPositivityFromOnePoint → linearGrowth → BoundedResidueBasisDegree → rankDropBound → ClassificationStatement → symplecticPeriodRealization → subdatumConstruction → ResiduePowerLifting → boundedFieldConstruction

end PureShimura2.ModularFunctionBounds
