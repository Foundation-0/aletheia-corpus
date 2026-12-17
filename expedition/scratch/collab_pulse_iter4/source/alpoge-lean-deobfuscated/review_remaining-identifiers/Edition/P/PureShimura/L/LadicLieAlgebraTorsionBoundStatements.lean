/- Reading edition
States conditional Prop-valued statements about the complex span of ℓ-adic logarithms of
Galois matrices, center-character detection, and model descent, and records how they
assemble into bounded torsion and primitive element estimates.
-/

import P.PureShimura.L.LieTheoreticInputStatements
import P.PureShimura.E.ExtendedGaloisImageStatements
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix Complex
open Lie (monoElt)
open E (ComplexSubfield absoluteGaloisGroup IsMinimalFlat)

structure Place2 (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def HasTaggedMatrixLimit {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def IsFixedByInertia (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : Datum2} (C : D.ThetaFamilyData) (k : ComplexSubfield) (y : Vec2 D.n ℝ) {l : ℕ} [Fact l.Prime] (P : Place2 l)
def traceOrthogonalCenter : RationalSubspace D.n := D.partner y ⊓ D.lieCenter (D.partner y)
def projective_height_properties : Condition D.n ℂ := Submodule.span ℂ {z | ∃ u g x, absoluteGaloisGroup C k y u ∧ HasTaggedMatrixLimit u g ∧ IsMatrixLogarithm g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def hSignSq : Condition D.n ℂ := degreeBlock (D.shiftDerivation (D.partner y)) ⊓ (projective_height_properties C k y P ⊔ degreeBlock (traceOrthogonalCenter y))
variable (U : RationalSubspace D.n)
def SpecialSet2 {m : ℕ} (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ) : Prop := ∀ x ∈ degreeBlock U, (∀ x' ∈ degreeBlock U, σ (monoElt D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def isAdmissible (𝔢 : RationalSubspace D.n) : Prop := IsMinimalFlat D 𝔢 y ∧ D.IsMinimalLie U y ∧ 𝔢 ⊔ U = D.shiftDerivation (D.partner y) ∧ 𝔢 ≤ D.lieCenter U ∧
  ∃ (m : ℕ) (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ ∧ Set.InjOn σ (degreeBlock U)
variable {g : ℕ} (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : Vec2 D.n R) : Siegel2.MatrixFamily g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure UniformResiduesBelowDepth (τ : Siegel2.CoordinateFamily g) (i : Siegel2.MatrixFamily g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ Siegel2.IsInfinitesimallySymplectic i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (permutationTags (countable_algebraicClosure_rat x))) p = 0
  hcLe2 : ∀ a ∈ project2 U, y - a ∈ project2 (D.lieCenter U) → Siegel2.hcLe2 τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, Siegel2.toR i}
def SpectralOrderBound (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), IsFixedByInertia r a
def CongruenceCompatible (u : ℕ → SquareMatrix D.n ℤ) (v : ℕ → Siegel2.MatrixFamily g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : Siegel2.MatrixFamily g ℤ),
  matrixCentralizer a ∈ U → matrixCentralizer b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → Siegel2.intToRat A = (d : ℚ) • ρ (matrixCentralizer a) →
    Siegel2.intToRat B = (d : ℚ) • ρ (matrixCentralizer b) → Siegel2.CongruentMod N (v N * A) (B * v N)
end
variable (S : Scheme2)
def ForAllPrimes (Q : ∀ (D : Datum2) (_ : Vec2 D.n ℝ) (_ : ComplexSubfield) (l : ℕ) [Fact l.Prime], Place2 l → Prop) : Prop :=
  ∀ (D : Datum2) y k (l : ℕ) [Fact l.Prime] (P : Place2 l), (S.C D).Support2 k y → Q D y k l P
def CoordinateFamily (Q : ∀ D : Datum2, Vec2 D.n ℝ → ComplexSubfield → ℝ → Prop) : Prop := ∀ D U₀, Top.boundedSubspaceWithPrime D U₀ → ∃ c : ℕ, ∀ y ∈ project2 U₀, ∀ k η,
  (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def DetectsCenterCharacters {D : Datum2} (y : Vec2 D.n ℝ) (V : Condition D.n ℂ) : Prop := V ≤ degreeBlock (D.partner y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → Vec2 D.n ℂ)
  (ω : Fin s → Vec2 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ degreeBlock (traceOrthogonalCenter y), monoElt D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ degreeBlock (traceOrthogonalCenter y) ⊓ (V ⊔ degreeBlock (D.shiftDerivation (D.partner y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ degreeBlock (traceOrthogonalCenter y), ∑ i, m i * ω i z = 0

def factorial_power_intertwined_mod_subgroup : Prop := ForAllPrimes S fun D y k _ _ P => Top.IsVariableOrZero D → D.IsSpecialPoint y → DetectsCenterCharacters y (projective_height_properties (S.C D) k y P)

def CoordinateDenominatorBound : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (Place2 l) ∧ ∀ (P : Place2 l) (τ : ℂ ≃+* ℂ), ∃ v : Transfer4.RulePiece l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def poincareSeriesConvergence : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, isAdmissible y U 𝔢) ∧ D.partner y = traceOrthogonalCenter y ⊔ D.shiftDerivation (D.partner y) ∧
  degreeBlock (traceOrthogonalCenter y) ≤ Submodule.span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, isAdmissible y U 𝔢 → IsSemisimpleSubalgebra D.L (degreeBlock 𝔢) ∧ IsSemisimpleSubalgebra D.L (degreeBlock U) ∧
    ∀ N N' N'', D.PrimePowerOrbitLocalSpec (traceOrthogonalCenter y) N → D.PrimePowerOrbitLocalSpec 𝔢 N' → D.PrimePowerOrbitLocalSpec U N'' → D.KernelTestBounds y (N * N' * N'')
def NormalizerConjugation : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y U 𝔢, isAdmissible (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : Siegel2.CoordinateFamily g), ∃ i r, UniformResiduesBelowDepth y U ρ τ i ∧ SpectralOrderBound U ρ r
def Over {g : ℕ} (k : ComplexSubfield) (τ : Siegel2.CoordinateFamily g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, Siegel2.GaloisCompatibleData σ τ τ v
def ModPSpanWitness : Prop := ∀ g, ∃ c : ℕ, ∀ (k : ComplexSubfield) (τ : Siegel2.CoordinateFamily g) (𝔩 : Siegel2.Lie g), Over k τ → Siegel2.IsMinimalLie 𝔩 τ → 𝔩 ≤ Siegel2.partner τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ Siegel2.PrimePowerOrbitLocalSpec (𝔩 : Set (Siegel2.MatrixFamily g ℚ)) b ∧ ∀ A, Siegel2.intToRat A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ w = v N},
      Siegel2.CongruentMod N (b • A) B
def ModelDescentOverBoundedField : Prop := ∀ (D : Datum2) g, ∃ c : ℕ, ∀ y k U N ρ (τ : Siegel2.CoordinateFamily g) i r, (S.C D).Support2 k y → UniformResiduesBelowDepth y U ρ τ i → SpectralOrderBound U ρ r → D.PrimePowerOrbitLocalSpec U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : Siegel2.CoordinateFamily g'), ∃ i', ∃ k' : ComplexSubfield, UniformResiduesBelowDepth y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, matrixCentralizer a ∈ U → ∃ A, Siegel2.intToRat A = (c.factorial : ℚ) • ρ' (matrixCentralizer a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).GaloisCompatibleData σ y y u → ∃ v, Siegel2.GaloisCompatibleData σ τ' τ' v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ CongruenceCompatible U ρ' u v
def LadicLieAlgebraProperties : Prop := ForAllPrimes S fun D y k _ _ P => DetectsCenterCharacters y (projective_height_properties (S.C D) k y P) ∧ Lie.Sub D.L (projective_height_properties (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → projective_height_properties (S.C D) k' y P = projective_height_properties (S.C D) k y P
def PrimeToPTorsionGeneration : Prop := ForAllPrimes S fun D y k _ _ P => ∀ U 𝔢, isAdmissible y U 𝔢 → let 𝔰 := hSignSq (S.C D) k y P
  IsSemisimpleSubalgebra D.L 𝔰 ∧ 𝔰 ≤ projective_height_properties (S.C D) k y P ∧ (∀ a, Intertwining2 D.L a (degreeBlock (traceOrthogonalCenter y) ⊔ degreeBlock 𝔢 ⊔ 𝔰) → Intertwining2 D.L a (degreeBlock U)) ∧
    ∀ m (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ → ∀ x ∈ degreeBlock U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(degreeBlock U ⊓ (𝔰 ⊔ degreeBlock 𝔢)))
def ConditionalRationalTorsionBound : Prop := CoordinateFamily S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ IsFixedByInertia b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : Place2 l), l ≠ p → ∃ e,
    DiagonalTorsion D.L P.O b (degreeBlock (traceOrthogonalCenter y)) (hSignSq (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def boundedPrimitiveElementStatement : Prop := CoordinateFamily S fun _ y _ X => ∀ U 𝔢 g ρ (τ : Siegel2.CoordinateFamily g), isAdmissible y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, SpectralOrderBound U ρ r ∧ (r : ℝ) ≤ X
def ValuationCenterCountBound : Prop := CoordinateFamily S fun D y _ X => ∃ N, D.PrimePowerOrbitLocalSpec (traceOrthogonalCenter y) N ∧ (N : ℝ) ≤ X
def existsGradedFamily : Prop := CoordinateFamily S fun D y _ X => ∀ U 𝔢, isAdmissible y U 𝔢 → ∃ N, D.PrimePowerOrbitLocalSpec U N ∧ (N : ℝ) ≤ X

def modelDescentFromInputs : Prop := WeylCompleteReducibility → ChainPropagationBound → GaloisTransportOfRealizations → LinearGroup.SelfCorrespondencePreservesLeafSpace → ModelDescentOverBoundedField S
def ladicLieAlgebraFromInputs : Prop := LogarithmExistence → GaloisTransportOfLieDomains → GaloisTransportOfHomomorphisms → StabilizerFixesCentralizerModLevel → LinearGroup.SelfCorrespondencePreservesLeafSpace → Top.boundedAffineSubspaceLift → factorial_power_intertwined_mod_subgroup S → LadicLieAlgebraProperties S
def MainImplication3 : Prop := WeylCompleteReducibility → TraceFormReductiveCriterion → UniformConjugationBound → LogarithmExistence → CoordinateDenominatorBound → poincareSeriesConvergence → NormalizerConjugation → ModPSpanWitness → GaloisTransportOfRealizations → LinearGroup.SiegelModelExists → SourceHypotheses.UnipotentClosureVanishing S → E.hLambdaR S → ModelDescentOverBoundedField S →
  LadicLieAlgebraProperties S → PrimeToPTorsionGeneration S
def torsionBoundFromInputs : Prop := LogarithmExistence → E.BoundedFrobeniusPrime → E.AdicNormalSubgroupNonvanishing → SourceHypotheses.uniformPrimeForSubspacePoints → E.EffectiveConductorInertiaBound S → E.DiscriminantBoundOfDefinition S → E.unipotentGrowth S → E.ValuationCenterCountBound S → poincareSeriesConvergence → LadicLieAlgebraProperties S → PrimeToPTorsionGeneration S → ConditionalRationalTorsionBound S
def primitiveElementBoundFromInputs : Prop := WeylCompleteReducibility → CoordinateDenominatorBound → PrimeToPTorsionGeneration S → ConditionalRationalTorsionBound S → boundedPrimitiveElementStatement S
def ValuationCenterFromZeroFree : Prop := CoordinateDenominatorBound → poincareSeriesConvergence → ConditionalRationalTorsionBound S → ValuationCenterCountBound S
def AlternativeImplication : Prop := CoordinateDenominatorBound → poincareSeriesConvergence → NormalizerConjugation → ModPSpanWitness → LocalLogApproximationAndSeparation → LinearGroup.SelfCorrespondencePreservesLeafSpace → E.uniformPeriodWitnessBound S → ModelDescentOverBoundedField S → PrimeToPTorsionGeneration S → ConditionalRationalTorsionBound S → boundedPrimitiveElementStatement S → existsGradedFamily S
def kernelLevelFromProductAndThetaBounds : Prop := poincareSeriesConvergence → E.uniformPeriodWitnessBound S → ValuationCenterCountBound S → existsGradedFamily S → Top.DomainConstantBound S

end PureShimura2.BinaryPolynomial2
