/- Reading edition
Defines the theta series in real coordinates, field-of-definition and integral size
predicates, commuting Lie domains, and the propositional hypotheses chained together to
bound kernel levels and descend dimension.
-/

import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ComplexSubfield := IntermediateField ℚ ℂ
abbrev intStep (𝔩 : Lie g) : Set (MatrixFamily g ℚ) := (𝔩 : Set (MatrixFamily g ℚ))
def realOrder (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def Support2 (M : ℕ) (k : ComplexSubfield) (τ : CoordinateFamily g) : Prop := τ ∈ siegelProof g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, valueRatio M c₀ τ c ∈ k
def HasIntegralHeightBound (M : ℕ) (k : ComplexSubfield) (τ : CoordinateFamily g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * thetaConstantAtLevel M τ i ∈ k ∧ IsIntegral ℤ (s * thetaConstantAtLevel M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * thetaConstantAtLevel M τ i)‖ ≤ Real.exp η
def Invariant2 (k : ComplexSubfield) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def IsCommutingModCentralizer (𝔥 : Lie g) (τ : CoordinateFamily g) : Prop := IsAdmissibleExtension 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ partner τ
def KernelTestBounds (τ : CoordinateFamily g) (N : ℕ) : Prop := ∃ 𝔥, IsCommutingModCentralizer 𝔥 τ ∧ PrimePowerOrbitLocalSpec (intStep 𝔥) N
def IsOptimalLieSubalgebra (𝔩 : Lie g) (τ : CoordinateFamily g) : Prop := IsMinimalLie 𝔩 τ ∧ 𝔩 ≤ partner τ ∧ lieLocus 𝔩 τ = lieLocus (partner τ) τ
def RationalSlTwoFrame (𝔫 : Lie g) (t : MatrixFamily g ℤ) (τ : CoordinateFamily g) : Prop := intToRat t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * intToRat t = intToRat t * A → hcLe2 τ * toR A = toR A * hcLe2 τ

def uniformKernelLevelBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ (τ : CoordinateFamily g) k η, Support2 M k τ → HasIntegralHeightBound M k τ η →
  ∃ N, KernelTestBounds τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def uniformDimensionDescent : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ (τ : CoordinateFamily g) k 𝔫 X, Support2 M k τ → IsMinimalLie 𝔫 τ → 𝔫 ≤ partner τ → 𝔫 ≠ ⊥ →
  PrimePowerOrbitLocalSpec (intStep 𝔫) X → ∃ (τ₁ : CoordinateFamily g) (k₁ : ComplexSubfield), Support2 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (partner τ₁) < Module.finrank ℚ (partner τ) ∧ ∀ N₁, KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ c
def uniformHeightOrSubspace : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ (τ : CoordinateFamily g) k N, Support2 M k τ → KernelTestBounds τ N →
  HasIntegralHeightBound M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    ThetaMatrixArithmetic.isPerfect (intStep 𝔫) ∧ 𝔫 ≤ partner τ ∧ TorsionMatrixCompatibility 𝔫 τ ∧ PrimePowerOrbitLocalSpec (intStep 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def ThetaHolomorphicAtIdentity : Prop := ∀ g, ∀ τ ∈ siegelProof g, ThetaMatrixArithmetic.IsHolomorphicAtIdentity (-J (Fin g) ℤ) (-hcLe2 τ) (realOrder τ)
def ThetaStandardAndRational : Prop := ∀ g, ThetaMatrixArithmetic.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ siegelProof g, ThetaMatrixArithmetic.thetaChar (-J (Fin g) ℤ) (-hcLe2 τ) (realOrder τ) ∧
  ∀ y : SymplecticIndex g → ℚ, realOrder τ (fun i => (y i : ℝ)) = exceptionRateNNReal τ y
def ThetaSymplecticStatement : Prop := ∀ g, ∀ τ ∈ siegelProof g, ThetaMatrixArithmetic.riemannQuarticRelation g (-J (Fin g) ℤ) (realOrder τ)
def hOneLe11 : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (τ : CoordinateFamily g) k σ, Support2 M k τ → Invariant2 k σ →
  ∃ u, GaloisCompatibleData σ τ τ u ∧ (CongruentMod 4 (u 4) 1 ∨ CongruentMod 4 (u 4) (-1))
def HodgeDecomposition : Prop := ∀ g σ (τ : CoordinateFamily g) u, GaloisCompatibleData σ τ τ u → (CongruentMod 4 (u 4) 1 ∨ CongruentMod 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → ThetaMatrixArithmetic.commutesModWithEndos (-hcLe2 τ) N (u N)
def ValuationFieldModels : Prop := ∀ g σ (τ : CoordinateFamily g) u (N : ℕ), GaloisCompatibleData σ τ τ u → 0 < N →
  ThetaMatrixArithmetic.IsGaloisCompatible (-J (Fin g) ℤ) (realOrder τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, IsOptimalLieSubalgebra 𝔩 τ → ThetaMatrixArithmetic.normalizesModN (intStep 𝔩) N (u N)
def hTwoLeShift : Prop := ∀ g (γ : SubFamily g) (τ : CoordinateFamily g), (∀ N, KernelTestBounds τ N → KernelTestBounds (act2 γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  Support2 M k τ → Support2 M k (act2 γ.1 τ) ∧ ∀ η, HasIntegralHeightBound M k τ η → HasIntegralHeightBound M k (act2 γ.1 τ) η
def IntegerRelationBound : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : CoordinateFamily g) k η, IsReduced3 c τ → Support2 M k τ →
  HasIntegralHeightBound M k τ η → ∀ i j, |hcLe2 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def FactorNormBound : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ →
  (∀ N, IsReduced3 c τ → PrimePowerOrbitLocalSpec (intStep 𝔩) N → ThetaMatrixArithmetic.Small2 (intStep 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → ThetaMatrixArithmetic.Small2 (intStep 𝔩) X → ∃ N : ℕ, PrimePowerOrbitLocalSpec (intStep 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def PeriodMatrixStructure : Prop := ∀ g, ∀ τ ∈ siegelProof g, (∃ N, KernelTestBounds τ N) ∧ (∀ 𝔥, IsCommutingModCentralizer 𝔥 τ → hFinMod 𝔥 τ = sd τ) ∧ (∃ 𝔩, IsOptimalLieSubalgebra 𝔩 τ) ∧
  (∀ 𝔩, IsOptimalLieSubalgebra 𝔩 τ → ∀ A ∈ partner τ, ∃ B ∈ 𝔩, hcLe2 τ * toR (A - B) = toR (A - B) * hcLe2 τ) ∧
  ∀ 𝔫 : Lie g, ThetaMatrixArithmetic.isPerfect (intStep 𝔫) → 𝔫 ≤ partner τ → TorsionMatrixCompatibility 𝔫 τ → IsMinimalLie 𝔫 τ
def TorsionLevelPolynomialBound : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), IsReduced3 c τ → IsOptimalLieSubalgebra 𝔩 τ →
  PrimePowerOrbitLocalSpec (intStep 𝔩) N → N ≤ X → ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) X → ∃ N', KernelTestBounds τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def kernelLevelFromProductAndThetaBounds : Prop := ThetaBaseExistence → AdaptedPolynomialBasis → GramDeterminantBounds → SpecialLieStructure → MinimalLieDomainProperties → ThetaStandardAndRational → ThetaSymplecticStatement → ThetaMatrixArithmetic.ThetaScalingInvariance → ThetaMatrixArithmetic.ThetaBoundsFromHalfPeriods → ThetaMatrixArithmetic.EffectiveLieBound →
  hOneLe11 → HodgeDecomposition → ValuationFieldModels → hTwoLeShift → IntegerRelationBound → PeriodMatrixStructure → TorsionLevelPolynomialBound → uniformKernelLevelBound

def HeightSizeComparisons : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : MatrixFamily g ℤ), TorsionMatrixCompatibility 𝔫 τ → 0 < X → intToRat t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • intToRat (J (Fin g) ℤ) - intToRat t) * Y).trace = 0) → ∃ τ₁ ∈ lieLocus 𝔫 τ, RationalSlTwoFrame 𝔫 t τ₁
def AdjointPairs : Prop := ∀ g (u u' : ℕ → MatrixFamily g ℤ) (𝔩 liePrime : Lie g), (∀ N, 0 < N → CongruentMod N (u' N * u N) 1) →
  IsModularlyIntertwined u (intStep 𝔩) (intStep liePrime) → Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 →
  IsModularlyIntertwined u' (intStep liePrime) (intStep 𝔩) ∧ ∀ X D, PrimePowerOrbitLocalSpec (intStep 𝔩) X → PrimePowerOrbitLocalSpec (intStep liePrime) D → PrimePowerOrbitLocalSpec (intStep liePrime) X
def hMulLe17 : Prop := ∀ g σ (τ τ₁ : CoordinateFamily g) u 𝔫 t X, GaloisCompatibleData σ τ τ u → IsMinimalLie 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X → τ₁ ∈ lieLocus 𝔫 τ →
  RationalSlTwoFrame 𝔫 t τ₁ → ∃ nPrime t' τ₁' u₁, IsMinimalLie nPrime τ ∧ PrimePowerOrbitLocalSpec (intStep nPrime) X ∧ τ₁' ∈ lieLocus nPrime τ ∧ GaloisCompatibleData σ τ₁ τ₁' u₁ ∧
    RationalSlTwoFrame nPrime t' τ₁' ∧ (t' * t').trace = (t * t).trace
def CentralizerConjugationBound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : SubFamily g) D v, IsReduced3 c τ → TorsionMatrixCompatibility 𝔫 τ →
  TorsionMatrixCompatibility 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ lieLocus 𝔫 τ → IsReduced3 c (act2 γ.1 τ') → IsCellProjection 𝔷 D v →
  ∀ a b i j, |((γ.1 * map_mem2 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def ProjectionFiberUnique : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, TorsionMatrixCompatibility 𝔫 τ₁ → τ₂ ∈ lieLocus 𝔫 τ₁ → RationalSlTwoFrame 𝔫 t τ₁ → RationalSlTwoFrame 𝔫 t τ₂ → τ₂ = τ₁
def hBetaLe5 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : CoordinateFamily g) (X Y : ℕ), IsReduced3 c τ → ∃ S : Finset (CoordinateFamily g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : SubFamily g), IsMinimalLie 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X → τ' ∈ lieLocus 𝔫 τ → RationalSlTwoFrame 𝔫 t τ' →
    |(t * t).trace| ≤ Y → IsReduced3 c (act2 γ.1 τ') → act2 γ.1 τ' ∈ S
def ValuationMatrixBounds : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) (S : Finset (CoordinateFamily g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, Invariant2 k σ → ∃ (τ' : CoordinateFamily g) (u : _) (γ : SubFamily g), GaloisCompatibleData σ τ τ' u ∧ act2 γ.1 τ' ∈ S) →
  ∃ k₁, Support2 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def StepDescentProperty : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, IsMinimalLie 𝔫 τ → 𝔫 ≤ partner τ → 𝔫 ≠ ⊥ → τ₁ ∈ lieLocus 𝔫 τ → RationalSlTwoFrame 𝔫 t τ₁ → partner τ₁ < partner τ
def relationAxioms : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ partner τ → τ₁ ∈ lieLocus 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
  KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def uniformDescentFromAuxiliaryBounds : Prop := ThetaBaseExistence → AdaptedPolynomialBasis → GramDeterminantBounds → LieDomainTransportByIsomorphism → QuadraticProjectionBound → hOneLe11 → hTwoLeShift → HeightSizeComparisons → hMulLe17 → hBetaLe5 → ValuationMatrixBounds → StepDescentProperty → relationAxioms → uniformDimensionDescent
def ValuationBoundStatement : Prop := (∀ g M d (τ : CoordinateFamily g), 0 < M → τ ∈ siegelProof g → (BoundedAlgebraicDegree ⊥ M d τ → 0 < d ∧ ∃ k, Support2 M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def TorsionBoundReduction : Prop := PeriodMatrixStructure → ValuationBoundStatement → uniformKernelLevelBound → uniformDimensionDescent → uniformHeightOrSubspace → torsionLevelFromThreeBounds

end Siegel2.ThetaAndLieBounds
