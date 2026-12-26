/- Reading edition
States the arithmetic and Lie-theoretic input propositions, including ℓ-adic span, torus
decomposition and stabilizer bounds, and assembles them conditionally into a uniform
period witness bound.
-/

import P.PureShimura.E.ExtendedGaloisImageStatements
import P.PureShimura.T.TorusCentralizerAndCoreReduction
import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex NumberField Filter Topology
open Transfer4 (RulePiece queryKey Lower2 Eqv logT IsAdaptedPoint ForwardStep)
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E hiding EffectiveConductorInertiaBound ValuationCenterCountBound LinearDescentOfTrivialTorsionFiber combinedStabilizerBound boundedAffineSubspaceLift Ext ValuationCenterFromZeroFree DescendedFunctionFromExt LiftingFromDescendedFunction StabilizerBoundFromExt PeriodWitnessFromExt hLambdaR FrobeniusApproximation consequencesOfThetaComparison LatticeExpression SeparatedByPoints
open Top (IsVariableOrZero boundedSubspaceWithPrime)
variable (S : Scheme2)

def EffectiveConductorInertiaBound : Prop := ∀ D, Top.IsVariableOrZero D → ∃ c n : ℕ, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u → sameValueAt N (u N) 1
def boundedAffineSubspaceLift : Prop := ∀ D₁ : Datum2, isIrreducibleDatum D₁ → (¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D₁.L D₁.y₀ g m)) →
  ∃ (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), boundedSubspaceWithPrime D (LinearMap.range ι.mulVecLin) ∧ hasBoundedRepresentationData D ∧ AdmissibleExtension D₁ D ι 1 X
def ValuationCenterCountBound : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : RulePiece p) y γ, PadicFrobeniusLift.tailComplementSum v → SourceHypotheses.Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  SourceHypotheses.Good (S.C D) v y → (S.C D).GaloisCompatibleData v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → IntGL D.n) (δ η : SquareMatrix D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, reindexRat η x = x) ∧ (∃ j, Lower2 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, logT p M → w M ∈ D.level2 3 ∧ (∀ M', logT p M' → M ∣ M' → sameValueAt M (w M).1 (w M').1) ∧
      Eqv p M (queryKey (w M).1 * δ) (queryKey (γ M ^ e * (w M).1))
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → Lower2 N δ → x ∈ D.X → (∀ y ∈ D.X, reindexRat δ y = y ↔ y = x) →
  ∃ k, (S.C D).Support2 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).HasIntegralHeightBound k x ((N + 2) ^ c)
def combinedStabilizerBound : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → D.IsMinimalLie U y →
  D.PrimePowerOrbitLocalSpec U B → IsConjugateAtLevel D U → x ∈ D.subspaceSlice (D.lieCenter U) y → RationalSlTwoFrame D (D.lieCenter U) t x → |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).Support2 k' x ∧ (S.C D).HasIntegralHeightBound k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).GaloisCompatibleData σ y y u → (S.C D).GaloisCompatibleData σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def UnipotentApproximationInput : Prop := ∀ (D : Datum2) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : Vec2 D.n ℚ_[l]), D.IsMinimalLie U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : Vec2 D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ UniformResiduesBelowDepth D l M, (∀ a ∈ D.lieCenter U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ FormAlgebra ε (toPadicSquareMatrix α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.boundedFullFrameExists ∧ Lie.PeriodRepresentationOfChartBounds ∧ Lie.DefiningMatrixHeightBound ∧ Lie.NormalizedKillingSubalgebraExists ∧ Lie.uniformThetaSelfBound ∧ ClassificationStatement ∧ ColumnTransferFromRankEmbeddings
  selectionMatrix : boundedAffineSubspaceLift ∧ FieldOfDefinitionTransfer S ∧ MinimalStratumDescent S ∧ Top.boundedQuotientFamily
  hIgnore : SourceHypotheses.uniformPrimeForSubspacePoints ∧ PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S ∧ LatticeModel.BoundedSplitDataTransport S ∧ SourceHypotheses.UnipotentClosureVanishing S ∧ SourceHypotheses.GaloisPreservesIntegerSteps S ∧ EffectiveConductorInertiaBound S
  w : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S ∧ SubdataAndModularForms.boundedSectionSpan ∧ SubdataAndModularForms.heightSubmodule ∧ SubdataAndModularForms.boundedIntegralityClosure
  ar : UniformDedekindZetaZeroFreeRegion ∧ BoundedFrobeniusPrime ∧ DiscriminantBoundOfDefinition S ∧ unipotentGrowth S ∧ LAdicDensity ∧ SemisimpleTorsionApproximation ∧ ArithmeticElementsLiftToSiegel ∧ UnipotentApproximationInput

section
variable {l : ℕ} [Fact l.Prime] {D : Datum2}
def HasTaggedMatrixLimit {n : ℕ} (u : ℕ → SquareMatrix n ℤ) (g : SquareMatrix n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def BoxInputIndex {n : ℕ} (L : LieLattice2 n) (g : SquareMatrix n ℚ_[l]) (a : Vec2 n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def lAdicLieSpan (C : D.ThetaFamilyData) (k : ComplexSubfield) (y : Vec2 D.n ℝ) : Submodule ℚ_[l] (Vec2 D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.boundedIntegralGeneratorData D, ∃ u g a, absoluteGaloisGroup C k y u ∧ HasTaggedMatrixLimit u g ∧ BoxInputIndex D.L g a ∧ b = toPadicSquareMatrix ω *ᵥ a}
end
def LAdicLieSpanContains : Prop := ∀ (D : Datum2) y k U, (S.C D).Support2 k y → IsMinimalFlat D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ lAdicLieSpan l (S.C D) k y

section
variable (D : Datum2) (Γ : Subgroup (IntGL D.n))
def isAutomorphicOfWeight (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := f ∈ D.polynomialGrowthFunctions ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def GradingRep (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.level2 M ≤ Γ ∧ Γ ≤ D.level2 3
def IsSeparatedSet (Z : ℕ) (Ξ : Finset (Vec2 D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((act2 γ y' - y) ⬝ᵥ D.twistedKillingForm y *ᵥ (act2 γ y' - y)) < 1 → γ = 1 ∧ y' = y
def holdsAfterForwardStep (U : RationalSubspace D.n) (x : Vec2 D.n ℝ) (δ : ℕ) : Prop := D.TorsionMatrixCompatibility U x ∧ D.hFinMod U x < complexDimension2 D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.hFinMod U x + 1) → Vec2 D.n ℝ → ℂ), (∀ i, isAutomorphicOfWeight D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.subspaceSlice U x, ∑ i, a i * f i y = 0
def absoluteConstsBounded (Ξ : Set (Vec2 D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → RationalSubspace D.n) (x : Fin m → Vec2 D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, holdsAfterForwardStep D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ orbitSet Γ (D.subspaceSlice (U i) (x i))
end

abbrev SymplecticGrowth (D₀ D : Datum2) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : Datum2} (Γ : Subgroup (IntGL D.n)) (M : ℕ) (A : Finset (SymplecticGrowth D₀ D))
abbrev ControlAssignment (D₀ : Datum2) (M : ℕ) := Submonoid (SquareMatrix D₀.n (ZMod (M ^ 3)))
def CommensuratesWithLevel (𝒢 : ControlAssignment D₀ M) : Prop := ∀ γ₀ ∈ D₀.level2 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * queryKey γ₀.1 = queryKey γ.1 * β
def IsAdmissibleIsogenyFamily (n : ℕ) (X : ℝ) : Prop := isIrreducibleDatum D ∧ D.n ≤ n ∧ GradingRep D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : SymplecticGrowth D₀ D) (Y : ℕ), AdmissibleExtension D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, AdmissibleExtension D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.boundedIntegralGeneratorData D₀, ∃ ω' ∈ W.boundedIntegralGeneratorData D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, boundedIntegralGeneratorData D ⊤ z ∧ v = queryKey z *ᵥ α *ᵥ matrixCentralizer x}
def IsAdmissibleField (𝒢 : ControlAssignment D₀ M) (k : ComplexSubfield) (X : ℝ) (y : Vec2 D₀.n ℝ) : Prop := (S.C D₀).Support2 k y ∧ (S.C D₀).HasIntegralHeightBound k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, absoluteGaloisGroup (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def DerivationTools (p p' E Z R : ℕ) (x : Vec2 D₀.n ℝ) : Prop := ∀ g : SymplecticGrowth D₀ D → SquareMatrix D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ Lower2 (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ IsSeparatedSet D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = reindexRat (α * g α) x
end
def indexedSchemeStabilizerBound : Prop := ∀ D₀, hasBoundedRepresentationData D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (SymplecticGrowth D₀ D)) 𝒢 k x y x' p p' (v : RulePiece p) (v' : RulePiece p')
  (E Z δ R : ℕ), IsAdmissibleIsogenyFamily Γ M A n X → CommensuratesWithLevel Γ M A 𝒢 → IsAdmissibleField S M 𝒢 k X x → IsAdmissibleField S M 𝒢 k X y → IsAdmissibleField S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → ForwardStep (S.C D₀) v E (M ^ 3) x y → ForwardStep (S.C D₀) v' E (M ^ 3) y x' →
  absoluteConstsBounded D Γ {b | ∃ α ∈ A, b = reindexRat α x} δ → DerivationTools Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def AllIntegral {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : Datum2)
def toFamily2 (U : RationalSubspace D.n) : RationalSubspace D.n := Submodule.span ℚ {b | ∃ ω ∈ W.boundedIntegralGeneratorData D, ∃ a ∈ U, b = ω *ᵥ a}
def hScaledBound (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) : RationalSubspace D.n := D.lieCenter U ⊓ LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin
structure FrameworkConditions (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (B : ℕ) : Prop where
  map9 : IsMinimalFlat D U y ∧ ∃ N ≤ B, D.PrimePowerOrbitLocalSpec (toFamily2 D U) N
  fix_advice : RationalSlTwoFrame D (D.lieCenter U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ hScaledBound D U t, ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def IsEquivariantEmbedding (U : RationalSubspace D.n) (e : SquareMatrix D.n ℂ) : Prop := e * e = e ∧ eᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ degreeBlock (toFamily2 D U) ∧ ∀ a ∈ toFamily2 D U, ∀ b ∈ V, hMem8 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure DiagonalTorsion (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (E : ℕ) (x : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (δ : SquareMatrix D.n ℚ) : Prop where
  tor : D.IsAdmissibleExtension 𝔱 x ∧ D.lieCenter 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, Lower2 N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.subspaceSlice (toFamily2 D U) y ∧ 𝔱 ≤ toFamily2 D U ⊔ hScaledBound D U t
def IsAnalyticallyIrreducible (K : ComplexSubfield) (e : SquareMatrix D.n ℂ) (𝔱 : RationalSubspace D.n) : Prop := ∀ ν ∈ degreeBlock 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ degreeBlock 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def DegreeCompatible {G : Type} [Group G] (ρ : G → ℕ → SquareMatrix D.n ℤ) : Prop := ∀ g, sameValueAt 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → sameValueAt N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → sameValueAt N' (ρ g N') (ρ g N)) ∧ (∀ h, sameValueAt N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, sameValueAt N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, boundedIntegralGeneratorData D ⊤ z → sameValueAt N (ρ g N * z) (z * ρ g N)
end
def IsTrivialModOnSubspace {n : ℕ} (V : RationalSubspace n) (u : ℕ → SquareMatrix n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : Datum2} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure ExplicitAbc (U : RationalSubspace D.n) (U' : RationalSubspace D'.n) (β : SymplecticGrowth D D') (e : SquareMatrix D.n ℂ) (e' : SquareMatrix D'.n ℂ) : Prop where
  fac : IsEquivariantEmbedding D U e ∧ IsEquivariantEmbedding D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ degreeBlock U, ψ *ᵥ a = e' *ᵥ hMem8 β *ᵥ a
def respectsWeights (p E : ℕ) (δ : SquareMatrix D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {hMem8 δ}, π * π = π →
  ∀ a, AllIntegral (ψ *ᵥ a) → AllIntegral (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def HasIntegralScaling (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, AllIntegral ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def ForAllBoundedTuples (Q : ℕ → ∀ {D D' : Datum2}, Matrix (Fin D'.n) (Fin D.n) ℂ → SquareMatrix D.n ℂ → Vec2 D.n ℝ → RationalSubspace D.n → Vec2 D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' shiftedIndexPrime, boundedSubspaceWithPrime D U₀ → hasBoundedRepresentationData D → boundedSubspaceWithPrime D' shiftedIndexPrime → ∃ c : ℕ, ∀ y ∈ project2 U₀, ∀ y' ∈ project2 shiftedIndexPrime, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → (S.C D').Support2 k y' → (S.C D').HasIntegralHeightBound k y' η → FrameworkConditions D y U t B → IsMinimalFlat D' U' y' →
    (∃ N ≤ B, D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N) → ExplicitAbc ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u →
      (S.C D').GaloisCompatibleData σ y' y' u' → LinearGroup.congruentIntertwinerOn u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def geomProduct : Prop := ForAllBoundedTuples S fun c _ _ ψ _ _ _ _ X => ∃ N, HasIntegralScaling ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def SubdomainIdempotentDecomposition : Prop := ∀ f : ℕ, ForAllBoundedTuples S fun c D _ ψ e y U t X => ∀ (K : ComplexSubfield) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : RulePiece p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, logT p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ DiagonalTorsion D y U t E x 𝔱 δ ∧ respectsWeights ψ p E δ ∧ IsAnalyticallyIrreducible D K e 𝔱 ∧
      ForwardStep (S.C D) v E M x y ∧ ForwardStep (S.C D) v E M y x
def uniformLevelBound : Prop := ∀ D D' : Datum2, hasBoundedRepresentationData D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  FrameworkConditions D y U t B → IsMinimalFlat D' U' y' → (∃ N ≤ B, D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N) → ExplicitAbc ψ U U' β e e' → ∃ (K : ComplexSubfield) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → DiagonalTorsion D y U t E x 𝔱 δ → respectsWeights ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' tPrime δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → DiagonalTorsion D y U t E x' tPrime δ' →
    respectsWeights ψ p' E δ' → IsAnalyticallyIrreducible D K e tPrime → IsLeast {N | HasIntegralScaling ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : Datum2) (Γ : _) (M : ℕ) (A : Finset (SymplecticGrowth D D₁)) (𝒢 : _) (Y d R : ℕ), IsAdmissibleIsogenyFamily Γ M A n Y ∧ CommensuratesWithLevel Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ absoluteConstsBounded D₁ Γ {b | ∃ α ∈ A, b = reindexRat α x} d ∧ DerivationTools Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', DegreeCompatible D (G := G) ρ → ((∀ g, IsTrivialModOnSubspace 𝔱 (ρ g)) ∨ (∀ g, IsTrivialModOnSubspace tPrime (ρ g)) ∨ (DegreeCompatible D' ρ' ∧
          ∀ g, IsModularlyIntertwined (ρ g) U U ∧ IsTrivialModOnSubspace (hScaledBound D U t) (ρ g) ∧ LinearGroup.congruentIntertwinerOn (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def hSizeBound8 : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → ∃ c : ℕ, ∀ y ∈ project2 U₀, ∀ k η U, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → IsMinimalFlat D U y →
  ∃ N, D.PrimePowerOrbitLocalSpec (toFamily2 D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def TorusDecompositionFacts : Prop := ∀ (D : Datum2) U y, IsMinimalFlat D U y → IsConjugateAtLevel D (toFamily2 D U) ∧ ∀ e V x 𝔱, IsEquivariantEmbedding D U e → D.IsAdmissibleExtension V y → (∀ a ∈ V, ∀ b ∈ toFamily2 D U, ad D.L ℚ a *ᵥ b ∈ toFamily2 D U) →
  x ∈ D.subspaceSlice V y → D.IsAdmissibleExtension 𝔱 x → D.lieCenter 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ degreeBlock 𝔱) ∧ ∃ (ε : SquareMatrix D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (hMem8 '' W.boundedIntegralGeneratorData D) ∧ (∀ ω ∈ W.boundedIntegralGeneratorData D, ∃ z : ℂ, ε * hMem8 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • permutationTags x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ degreeBlock 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ degreeBlock 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ degreeBlock 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ degreeBlock 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (degreeBlock 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((degreeBlock 𝔱).map ε.mulVecLin) ≤ 7))

def ValuationCenterFromZeroFree : Prop := Ext S → ValuationCenterCountBound S
def ExtImpliesTorusDecomposition : Prop := Ext S → TorusDecompositionFacts
def StabilizerBoundFromExt : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → combinedStabilizerBound S
def LinearDescentAssembly : Prop := combinedStabilizerBound S → LinearDescentOfTrivialTorsionFiber S
def LAdicSpanAssembly : Prop := Ext S → LinearDescentOfTrivialTorsionFiber S → TorusDecompositionFacts → LAdicLieSpanContains S
def MainImplication7 : Prop := Ext S → ValuationCenterCountBound S → LAdicLieSpanContains S → TorusDecompositionFacts → hSizeBound8 S
def SecondAssemblyReduction : Prop := Ext S → ValuationCenterCountBound S → LAdicLieSpanContains S → TorusDecompositionFacts → SubdomainIdempotentDecomposition S
def levelBoundFromInputs : Prop := Ext S → TorusDecompositionFacts → uniformLevelBound
def ExtImpliesSchemeStabilizerBound : Prop := Ext S → indexedSchemeStabilizerBound S
def StabilizerBoundImplication : Prop := LinearDescentOfTrivialTorsionFiber S → SubdomainIdempotentDecomposition S → uniformLevelBound → indexedSchemeStabilizerBound S → geomProduct S
def reductionToFiniteFamilyBounds : Prop := Ext S → TorusDecompositionFacts → combinedStabilizerBound S → hSizeBound8 S → geomProduct S → uniformPeriodWitnessBound S
theorem derive_uniform_period_witness_bound (x : Ext S) (h1 : ValuationCenterFromZeroFree S) (h2 : ExtImpliesTorusDecomposition S) (h3 : StabilizerBoundFromExt S) (h4 : LinearDescentAssembly S) (h5 : LAdicSpanAssembly S) (h6 : MainImplication7 S)
    (h7 : SecondAssemblyReduction S) (hKernel8 : levelBoundFromInputs S) (hComm10 : ExtImpliesSchemeStabilizerBound S) (hZNonneg9 : StabilizerBoundImplication S) (hFinal27 : reductionToFiniteFamilyBounds S) : uniformPeriodWitnessBound S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  hFinal27 x (h2 x) (h3 x.w.1) (h6 x (h1 x) r (h2 x)) (hZNonneg9 (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (hKernel8 x (h2 x)) (hComm10 x))
end PureShimura2.GeometricPointStabilizers
