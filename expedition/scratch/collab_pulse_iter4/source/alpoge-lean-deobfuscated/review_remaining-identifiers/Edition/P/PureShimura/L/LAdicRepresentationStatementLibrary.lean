/- Reading edition
Defines the propositions used in the ℓ-adic branch, covering compatible ℓ-adic
representation systems, neat matrices, bounded prime choices, idempotent denominators,
centralizer conjugation and Galois twists, and states how they combine.
-/

import P.PureShimura.G.GeometricStabilizerLieReduction
import P.PureShimura.R.RootSystemBlocksAndLocalBounds
import P.Siegel.G.GaloisReductionDefinitions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix NumberField Module
open L (harm)
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 Condition productCoeff RootDecomposition)
open SubdataAndModularForms (hMem8 hasBoundedRepresentationData)
open PureShimura2.Top (IsVariableOrZero boundedSubspaceWithPrime)
variable (S : Scheme2)

abbrev IsIntegralAutomorph := RingAut ℂ
abbrev hgLe2 (k : ComplexSubfield) : Subgroup IsIntegralAutomorph := fixingSubgroup IsIntegralAutomorph (k : Set ℂ)
def ContainsNumberFieldGaloisGroup (N : Subgroup IsIntegralAutomorph) : Prop := ∃ k : ComplexSubfield, FiniteDimensional ℚ k ∧ hgLe2 k ≤ N
def IsFixedByInertia (r : ℕ) (N : Subgroup IsIntegralAutomorph) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ → σ ∈ N
def EffectiveBoundStatement : Prop := ∃ c : ℕ, ∀ (N : Subgroup IsIntegralAutomorph) (τ : IsIntegralAutomorph) (r : ℕ) (𝓑 : Finset ℕ), ContainsNumberFieldGaloisGroup N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → IsFixedByInertia r N →
  ∃ (p : ℕ) (v : RulePiece p), PadicFrobeniusLift.tailComplementSum v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def NumberFieldGaloisIndex : Prop := ∀ (k : ComplexSubfield) [NumberField k], (hgLe2 k).index = finrank ℚ k ∧ IsFixedByInertia (discr k).natAbs (hgLe2 k)
def FrobeniusValuationExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : RulePiece l) (F : ComplexSubfield) [NumberField F], ∃ v : Place2 l, (∃ τ, v.IsProductDecomp τ ∧ PadicLevelBounds.IsRelated2 F τ w.σ) ∧
  (w.σ ∈ hgLe2 F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.IsProductDecomp τ ∧ τ u = ζ * u)
def DiscreteValueAndLogHeightBounds : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : Place2 l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def IsNeat {n : ℕ} (g : SquareMatrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def UnipotentCriterion : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : SquareMatrix n ℚ_[l]), EntriesBounded2 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → IsNeat (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : Place2 l) (g : SquareMatrix n ℂ), RationalPeriodMap v.toVal (v.ν l ^ 2) (g - 1) → IsNeat g) ∧
  ∀ (g : SquareMatrix n ℂ) (m : ℕ), IsUnit g → IsNeat g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def BoundedIndexNonvanishingSubgroup : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure CompatibleLAdicSystem {D : Datum2} (C : D.ThetaFamilyData) (k : ComplexSubfield) (y : Vec2 D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], hgLe2 k →* SquareMatrix D.n ℚ_[l]
  ex : ∀ σ : hgLe2 k, ∃ u, C.GaloisCompatibleData σ.1 y y u
  lim : ∀ (σ : hgLe2 k) u, C.GaloisCompatibleData σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], hHeightAux4 D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    EntriesBounded2 ‖(N : ℚ_[l])‖ (ϱ l σ - toPadicSquareMatrix (queryKey (u N)))
  exists_finite_valuation_conditions : ∀ N : ℕ, 0 < N → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ ∀ σ ∈ hgLe2 k', ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt N (u N) 1
def CompatibleSystemsExist : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y, C.Support2 k y → Nonempty (CompatibleLAdicSystem C k y)
def binaryEncode {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : SquareMatrix n ℂ) (g : SquareMatrix n ℚ_[l]) : ℕ := spectrumCard (ε * g.map i + (1 - ε))
def curve_valuation_ratio_cases (D : Datum2) (s : SquareMatrix D.n ℂ) : Subalgebra ℂ (SquareMatrix D.n ℂ) := Algebra.adjoin ℂ (insert s (hMem8 '' W.boundedIntegralGeneratorData D))
def ModularFunctionAlgebra (D : Datum2) (V : RationalSubspace D.n) (a : Vec2 D.n ℂ) : Prop := a ∈ lieNormalizer D.L (degreeBlock V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ degreeBlock V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ curve_valuation_ratio_cases D (ad D.L ℂ a)
def IdempotentsBoundedDenominator {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (SquareMatrix n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → RationalPeriodMap v 1 ((d : ℂ) • π)
section
variable {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} (R : CompatibleLAdicSystem C k y)
def CompatibleLAdicSystem.natSmulCancels (N : ℕ) (σ τ : hgLe2 k) : Prop := ∀ (l : ℕ) [Fact l.Prime], EntriesBounded2 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def CompatibleLAdicSystem.Top (i : ℚ_[3] →+* ℂ) (σ : hgLe2 k) : Prop := R.natSmulCancels 9 σ 1 ∧ ∀ ε, HasExactLevel D ε → ∀ τ, R.natSmulCancels 9 τ 1 → binaryEncode i ε (R.ϱ 3 τ) ≤ binaryEncode i ε (R.ϱ 3 σ)
def CompatibleLAdicSystem.AdmissibleFrame (σ : hgLe2 k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : Place2 l) a, l ≠ p → BoxInputIndex D.L (R.ϱ l σ) a →
  IdempotentsBoundedDenominator v.toVal d (curve_valuation_ratio_cases D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, IsMinimalFlat D U y → ModularFunctionAlgebra D (toFamily2 D U) (v.κ ∘ a)
end
def BoundedSplitPrimeForPairs : Prop := ∀ D D', IsVariableOrZero D → IsVariableOrZero D' → ∃ c : ℕ, ∀ y y' k η (R : CompatibleLAdicSystem (S.C D) k y) (R' : CompatibleLAdicSystem (S.C D') k y') i (N r : ℕ) (s : hgLe2 k),
  (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → (S.C D').Support2 k y' → (S.C D').HasIntegralHeightBound k y' η → 0 < N → 0 < r → IsFixedByInertia r (hgLe2 k) →
  R.natSmulCancels 9 s 1 → R'.natSmulCancels 9 s 1 → ∃ (p : ℕ) (v : RulePiece p) (σ : hgLe2 k), PadicFrobeniusLift.tailComplementSum v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.natSmulCancels N σ s ∧ R'.natSmulCancels N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def HasBoundedProjectiveCoords {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → IntGL n) (W : SquareMatrix n ℚ_[l]) : Prop := ∀ M, logT p M → EntriesBounded2 ‖(M : ℚ_[l])‖ (W - toPadicSquareMatrix (queryKey (w M).1))
def LocalAlignmentMatrices : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y (R : CompatibleLAdicSystem C k y) (σ : hgLe2 k) p (v : RulePiece p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.GaloisCompatibleData σ.1 y y γ → SourceHypotheses.shareChannel C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, HasBoundedProjectiveCoords p w W ∧ hHeightAux4 D.L W ∧ CommutesWithGenerators D W ∧
    W * toPadicSquareMatrix δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ indexMap2 a = W *ᵥ indexMap2 a
def CentralizerSeparabilityBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : SquareMatrix D.n ℚ) (N N' q : ℕ), harm D.L η → realMatrix η * ad D.L ℝ x = ad D.L ℝ x * realMatrix η →
  (∀ ω ∈ W.boundedIntegralGeneratorData D, η * ω = ω * η) → Lower2 (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → IdempotentsBoundedDenominator v d (curve_valuation_ratio_cases D (hMem8 η))
def CentralIdempotentDecomposition : Prop := ∀ D : Datum2, (∀ 𝔱 δ, D.lieCenter 𝔱 = 𝔱 → Lie.isAutomorphismMatrix D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.boundedIntegralGeneratorData D, δ * ω = ω * δ) ∧
  ∃ s : Finset (SquareMatrix D.n ℂ), (∀ ε, ε ∈ s ↔ HasExactLevel D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (hMem8 '' W.boundedIntegralGeneratorData D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def ComponentProjectionExists : Prop := ∀ n (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : centralizerSet n K), (periodPoints2 L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → lieNormalizer L T ≤ T → Nonempty (RootDecomposition L T)
def GenericElementIsStrip : Prop := ∀ (D : Datum2) U y a, D.IsMinimalLie (toFamily2 D U) y → a ∈ lieNormalizer D.L (degreeBlock (toFamily2 D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, HasExactLevel D ε → ∀ b ∈ degreeBlock (toFamily2 D U), spectrumCard (ε * ad D.L ℂ (a + b)) ≤ spectrumCard (ε * ad D.L ℂ a)) → ModularFunctionAlgebra D (toFamily2 D U) a
def BoundedDiagonalTorsion : Prop := ∀ (D : Datum2) U y, D.IsMinimalLie U y → D.IsMinimalLie (toFamily2 D U) y ∧ D.lieCenter (toFamily2 D U) = D.lieCenter U ∧ ∀ e, IsEquivariantEmbedding D U e → Condition D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ lieNormalizer D.L (degreeBlock (toFamily2 D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.boundedIntegralGeneratorData D, ∃ z : ℂ, e * hMem8 ω = z • e) ∧ (degreeBlock U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.level2 3, (∀ a ∈ toFamily2 D U, queryKey γ.1 *ᵥ a ∈ toFamily2 D U) → hMem8 (queryKey γ.1) * e = e * hMem8 (queryKey γ.1)
def TopElementMaximizesSpectrum : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → ∀ y ∈ project2 U₀, ∀ k η (R : CompatibleLAdicSystem (S.C D) k y) i σ, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : Place2 l) ε τ, HasExactLevel D ε → R.natSmulCancels (l ^ 2) τ 1 → binaryEncode v.κ ε (R.ϱ l τ) ≤ binaryEncode i ε (R.ϱ 3 σ)
def BoundedIdempotentDenominators : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ project2 U₀, ∀ k η (R : CompatibleLAdicSystem (S.C D) k y),
  (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : RulePiece p) (σ : hgLe2 k) i, PadicFrobeniusLift.tailComplementSum v → v.σ = σ → ¬ p ∣ r → R.natSmulCancels N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.AdmissibleFrame σ p d
def StripCentralizerStructure : Prop := ∀ (D : Datum2) U y a, D.IsMinimalLie (toFamily2 D U) y → IsConjugateAtLevel D (toFamily2 D U) → ModularFunctionAlgebra D (toFamily2 D U) a →
  let 𝔰 := degreeBlock (toFamily2 D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ degreeBlock (D.lieCenter (toFamily2 D U))
def BoundedInvariantProjector : Prop := ∀ D : Datum2, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.IsMinimalLie (toFamily2 D U) y → IsConjugateAtLevel D (toFamily2 D U) → ModularFunctionAlgebra D (toFamily2 D U) a →
  IdempotentsBoundedDenominator v d (curve_valuation_ratio_cases D (ad D.L ℂ a)) → D.IsCellProjection (toFamily2 D U) N P → RationalPeriodMap v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def FixedVectorCommutation : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (g : SquareMatrix D.n ℚ_[l]) γ (t : Vec2 D.n ℤ), (∀ j : ℕ, EntriesBounded2 (‖(l : ℚ_[l])‖ ^ j) (g - toPadicSquareMatrix (queryKey (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (indexMap2 (matrixCentralizer t)) *ᵥ a = 0 → ad D.L ℚ_[l] (indexMap2 (matrixCentralizer t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  SourceHypotheses.weightedSimplex l γ t
def PrimeToPTorsionGeneration : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y U t B, FrameworkConditions D y U t B → IsConjugateAtLevel D (toFamily2 D U) → LatticeModel.GeneralPosition2 D (toFamily2 D U ⊔ hScaledBound D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.PrimePowerOrbitLocalSpec (toFamily2 D U ⊔ hScaledBound D U t) N) ∧ D.shiftDerivation (toFamily2 D U ⊔ hScaledBound D U t) = toFamily2 D U ∧
  ∀ x, D.IsAdmissibleExtension (toFamily2 D U ⊔ hScaledBound D U t) x → x ∈ D.subspaceSlice (toFamily2 D U) y
def HasPrimeLocalData {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) {p : ℕ} (v : RulePiece p) (E : ℕ) (x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n)
    (𝔱 : RationalSubspace D.n) (δ₀ : SquareMatrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisCompatibleData v.σ y y γ ∧ SourceHypotheses.shareChannel C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  Transfer4.Sub p E (toFamily2 D U ⊔ hScaledBound D U t) t y x γ w 𝔱
def BoundedLocalDataPrimes : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → hasBoundedRepresentationData D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ project2 U₀, ∀ k η U t (B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  FrameworkConditions D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : ComplexSubfield), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ IsFixedByInertia r (hgLe2 k₁) ∧
    ∀ k' (R : CompatibleLAdicSystem (S.C D) k' y) p (v : RulePiece p) (σ : hgLe2 k') d, k₁ ≤ k' → PadicFrobeniusLift.tailComplementSum v → v.σ = σ → ¬ p ∣ r → R.natSmulCancels N₀ σ 1 → R.AdmissibleFrame σ p d →
      ∃ E x w 𝔱 δ₀, HasPrimeLocalData (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def UnitOrbitFiniteness : Prop := ∀ n n' (L : LieLattice2 n) (L' : LieLattice2 n') T (_ : RootDecomposition L T) (e : SquareMatrix n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (SquareMatrix n' ℂ)),
  (killingMatrix2 L ℂ).det ≠ 0 → productCoeff L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → harm L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : LieLattice2 n) (e : SquareMatrix n ℂ)
def boundFn (g : SquareMatrix n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def neatCompatibleMonoid : Submonoid (SquareMatrix n ℂ) := .closure {g | boundFn L e g ∧ IsNeat g}
variable (𝔰 eligibleC : centralizerSet n ℂ)
def eligible : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def exists_lattice_matrix_factorization : Set (Vec2 n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def goodSet4 : Set (SquareMatrix n ℂ) := {g ∈ neatCompatibleMonoid L e | 𝔰.map g.mulVecLin = 𝔰}
def isTwistedConj (τ : IsIntegralAutomorph) (ω g : SquareMatrix n ℂ) : Prop := 𝔰.map g.mulVecLin = eligibleC ∧ ∀ ν ∈ exists_lattice_matrix_factorization L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def GaloisCompatibility (K : ComplexSubfield) : Prop := ∀ ω ∈ goodSet4 L e 𝔰, ∃ τ ∈ hgLe2 K, isTwistedConj L e 𝔰 𝔰 τ ω 1
end
def uniformly (P : ℕ → ∀ {n : ℕ}, LieLattice2 n → SquareMatrix n ℂ → centralizerSet n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : LieLattice2 n) e 𝔰, (killingMatrix2 L ℂ).det ≠ 0 → Condition L e →
  eligible L e 𝔰 → P c L e 𝔰
def WellFormed : Prop := uniformly fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ goodSet4 L e 𝔰 ∧ ∀ ω ∈ goodSet4 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' goodSet4 L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (exists_lattice_matrix_factorization L e 𝔰)
def GaloisTwistNormalization : Prop := uniformly fun _ _ L e 𝔰 => ∀ eligibleC K a a', boundFn L e a → boundFn L e a' →
  (∀ ω ∈ goodSet4 L e 𝔰, ∃ τ ∈ hgLe2 K, ∃ g ∈ neatCompatibleMonoid L e, isTwistedConj L e 𝔰 eligibleC τ ω (a' * g * a)) → GaloisCompatibility L e eligibleC K
def TorusRealizesGoodSet : Prop := uniformly fun _ _ L e 𝔰 => ∀ ω ∈ goodSet4 L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ integerAdjointEigenspaceSum L h) ∧
  ∀ g : SquareMatrix _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def LocalGaloisTwistExistence : Prop := uniformly fun _ n L e 𝔰 => ∀ ω ∈ goodSet4 L e 𝔰, ∀ (K : ComplexSubfield) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ exists_lattice_matrix_factorization L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : Place2 l) (τ : IsIntegralAutomorph) (a : Vec2 n ℚ_[l]) (eligibleC : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.IsProductDecomp τ ∧ v.κ ∘ a ∈ eligibleC ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ eligibleC) ∧
    ∃ g ∈ neatCompatibleMonoid L e, isTwistedConj L e 𝔰 eligibleC τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : LieLattice2 n)
def tensor2 (a : Vec2 n ℚ_[l]) : centralizerSet n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def IsCongruenceAdjointElement (V : centralizerSet n ℚ_[l]) (v : SquareMatrix n ℚ_[l]) : Prop := harm L v ∧ EntriesBounded2 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def truncWittVars (a : Vec2 n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ tensor2 L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def HasIntegralGrading (π : SquareMatrix n ℚ_[l]) (V : centralizerSet n ℚ_[l]) : Prop := EntriesBounded2 1 π ∧ π * π = π ∧ πᵀ * killingMatrix2 L ℚ_[l] = killingMatrix2 L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def UniformPowerComparison (c : ℕ) (V T : centralizerSet n ℚ_[l]) (g : SquareMatrix n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def hsCompat (l : ℕ) [Fact l.Prime] (U : RationalSubspace n) : centralizerSet n ℚ_[l] := Submodule.span ℚ_[l] (indexMap2 '' (U : Set (Vec2 n ℚ)))
end
def ForallWithPeriodPoints (P : ∀ {n : ℕ} (_ : LieLattice2 n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime],
  (periodPoints2 L).Nonempty → P L l
def CentralizerConjugacyUnderPerturbation : Prop := ForallWithPeriodPoints fun L l _ => ∀ (V : centralizerSet _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ tensor2 L a, V ⊓ tensor2 L a ≤ tensor2 L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ tensor2 L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, IsCongruenceAdjointElement L V v ∧ (V ⊓ tensor2 L a).map v.mulVecLin = V ⊓ tensor2 L a'
def LocalIntegrality2 : Prop := ForallWithPeriodPoints fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* SquareMatrix _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, hHeightAux4 L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, BoxInputIndex L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, hHeightAux4 L g → EntriesBounded2 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), BoxInputIndex L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def CentralizerConjugationToTorus : Prop := ForallWithPeriodPoints fun L l _ => ∀ (a : Vec2 _ ℚ_[l]) π V T' g g' (c : ℕ), truncWittVars L a → HasIntegralGrading L π V → a ∈ lieNormalizer L V → UniformPowerComparison c V (tensor2 L a) g →
  EntriesBounded2 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ tensor2 L x) →
  finrank ℚ_[l] ↥(V ⊓ tensor2 L a) ≤ finrank ℚ_[l] T' → ∃ v, IsCongruenceAdjointElement L V v ∧ (V ⊓ tensor2 L a).map v.mulVecLin = T'
def NilpotentBracketExists : Prop := ForallWithPeriodPoints fun {n} L l _ => n < l → ‖(killingMatrix2 L ℚ_[l]).det‖ = 1 → ∀ π (V : centralizerSet _ ℚ_[l]), HasIntegralGrading L π V → (∃ x ∈ V, ¬ V ≤ tensor2 L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def UnipotentConjugationSeparation : Prop := ForallWithPeriodPoints fun {n} L l _ => 2 * n < l → ‖(killingMatrix2 L ℚ_[l]).det‖ = 1 → ∀ (a : Vec2 _ ℚ_[l]) π V g s, truncWittVars L a → HasIntegralGrading L π V →
  a ∈ lieNormalizer L V → hHeightAux4 L g → hHeightAux4 L s → (∀ x ∈ tensor2 L a, g *ᵥ x = x ∧ s *ᵥ x = x) → UniformPowerComparison 0 ⊤ (tensor2 L a) s → ¬ UniformPowerComparison (2 * n) V (tensor2 L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    EntriesBounded2 (l ^ n) u ∧ EntriesBounded2 (l ^ n) u⁻¹ ∧ EntriesBounded2 1 (u⁻¹ * g * u) ∧ ¬ EntriesBounded2 1 (u⁻¹ * s * u)

structure SemisimpleElementData (D : Datum2) (𝔱 : RationalSubspace D.n) (B : ℕ) (a : Vec2 D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)})
  right_base_of_compatible_forms : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  evalRight : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def FixesCombinedOffsets : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ 𝔱 x δ N, D.IsAdmissibleExtension 𝔱 x → D.lieCenter 𝔱 = 𝔱 → D.Hom D δ → Lower2 N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, SemisimpleElementData D 𝔱 ((N + 2) ^ c) a f d
def rankInvariant : Prop := ∀ (D : Datum2) 𝔱 B a f d tPrime B' a' f' d', SemisimpleElementData D 𝔱 B a f d → SemisimpleElementData D tPrime B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ tPrime
def intervalProjection2 {n : ℕ} (e : SquareMatrix n ℂ) (𝔱 : RationalSubspace n) : centralizerSet n ℂ := (degreeBlock 𝔱).map e.mulVecLin
def BoundedSymplecticDiagonalization : Prop := ∀ (D : Datum2) U y e 𝔱 B a f d, D.IsMinimalLie U y → IsEquivariantEmbedding D U e → SemisimpleElementData D 𝔱 B a f d → 𝔱 ≤ toFamily2 D U ⊔ D.lieCenter U →
  Nonempty (RootDecomposition D.L (degreeBlock 𝔱)) ∧ eligible D.L e (intervalProjection2 e 𝔱) ∧ intervalProjection2 e 𝔱 ≤ degreeBlock 𝔱 ∧ intervalProjection2 e 𝔱 = intervalProjection2 e (𝔱 ⊓ toFamily2 D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ exists_lattice_matrix_factorization D.L e (intervalProjection2 e 𝔱), ∀ i, ν i ∈ F
def heightsStatementFromUniform : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.IsAdmissibleExtension 𝔱 x → SemisimpleElementData D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : SquareMatrix D.n ℚ) (q : ℕ) (A : SquareMatrix D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ Lower2 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • queryKey A ∧ UniformPowerComparison 0 ⊤ (hsCompat l 𝔱) (toPadicSquareMatrix s)
def ForAllMinimalIdeals (Q : ℕ → ∀ {D : Datum2} {C : D.ThetaFamilyData} {k y}, CompatibleLAdicSystem C k y → RationalSubspace D.n → Vec2 D.n ℤ → ℕ → Prop) : Prop := ∀ D : Datum2, ∃ c : ℕ,
  ∀ k y (R : CompatibleLAdicSystem (S.C D) k y) U t B, (S.C D).Support2 k y → FrameworkConditions D y U t B → Q c R U t B
def AdaptedValuationEstimates : Prop := ForAllMinimalIdeals S fun c D C k y R U t B => ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀, v.σ = σ → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    HasBoundedProjectiveCoords p w W → UniformPowerComparison c (hsCompat l (toFamily2 D U)) ((hsCompat l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def SchemeClass {D : Datum2} {C : D.ThetaFamilyData} {k y} (R : CompatibleLAdicSystem C k y) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (e : SquareMatrix D.n ℂ) (K : ComplexSubfield) (N : ℕ) (s : hgLe2 k) : Prop :=
  0 < N ∧ ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.natSmulCancels N σ s → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K
def ZetaTheory : Prop := ForAllMinimalIdeals S fun _ D _ k _ R U t _ => ∀ e (K : ComplexSubfield) (G₀ : Subgroup (hgLe2 k)), IsEquivariantEmbedding D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, SchemeClass R U t e K N s
def FieldEnlargementBound : Prop := ∀ f : ℕ, ForAllMinimalIdeals S fun c D C k y R U t B => ∀ e (K : ComplexSubfield) [NumberField K] p (v : RulePiece p) (σ : hgLe2 k) (E : ℕ) x w 𝔱 δ₀, IsEquivariantEmbedding D U e →
  finrank ℚ K ≤ f → v.σ = σ → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K →
  ∃ N, SchemeClass R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def uniformPrimeIndexedPeriodBound : Prop := ∀ D' : Datum2, ForAllMinimalIdeals S fun c D C k y R U t _ => ∀ y' (R' : CompatibleLAdicSystem (S.C D') k y') U' β e e' ψ (K : ComplexSubfield) p (v : RulePiece p) (σ : hgLe2 k)
  (E d m : ℕ) x w 𝔱 δ₀, IsMinimalFlat D' U' y' → ExplicitAbc ψ U U' β e e' → v.σ = σ → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K → R'.AdmissibleFrame σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ indexMap2 (β *ᵥ a) = toPadicMatrix β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ indexMap2 a) →
  ∀ M, logT p M → ∃ x' tPrime δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ DiagonalTorsion D y U t ((E + d) ^ c) x' tPrime δ ∧ respectsWeights ψ p ((E + d) ^ c) δ ∧ IsAnalyticallyIrreducible D K e tPrime ∧
    ForwardStep C v ((E + d) ^ c) M x' y ∧ ForwardStep C v ((E + d) ^ c) M y x'

def ExtImpliesSplitPrimes : Prop := Ext S → BoundedSplitPrimeForPairs S
def ExtImpliesIdempotentBounds : Prop := Ext S → LAdicLieSpanContains S → BoundedIdempotentDenominators S
def ExtImpliesLocalDataBounds : Prop := Ext S → TorusDecompositionFacts → BoundedLocalDataPrimes S
def ChartAnalyticityImplication : Prop := UnipotentApproximationInput → TorusDecompositionFacts → AdaptedValuationEstimates S
def ZetaZerosReduction : Prop := BoundedFrobeniusPrime → LAdicLieSpanContains S → TorusDecompositionFacts → ZetaTheory S
def FieldEnlargementReduction : Prop := BoundedFrobeniusPrime → TorusDecompositionFacts → AdaptedValuationEstimates S → FieldEnlargementBound S
def UniformPeriodBoundReduction : Prop := SourceHypotheses.GaloisPreservesIntegerSteps S → TorusDecompositionFacts → uniformPrimeIndexedPeriodBound S
def MainImplication7 : Prop := TorusDecompositionFacts → BoundedSplitPrimeForPairs S → BoundedIdempotentDenominators S → hSizeBound8 S
def SecondAssemblyReduction : Prop := BoundedSplitPrimeForPairs S → BoundedIdempotentDenominators S → BoundedLocalDataPrimes S → ZetaTheory S → FieldEnlargementBound S → uniformPrimeIndexedPeriodBound S → SubdomainIdempotentDecomposition S
theorem baseChange_of_component_inputs (a : ExtImpliesSplitPrimes S) (b : ExtImpliesIdempotentBounds S) (c : ExtImpliesLocalDataBounds S) (d : ChartAnalyticityImplication S) (e : ZetaZerosReduction S) (f : FieldEnlargementReduction S) (g : UniformPeriodBoundReduction S) (h : MainImplication7 S)
    (i : SecondAssemblyReduction S) (x : Ext S) (r : LAdicLieSpanContains S) (t : TorusDecompositionFacts) : hSizeBound8 S ∧ SubdomainIdempotentDecomposition S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.hIgnore.2.2.2.2.1 t)⟩
end PureShimura2.EffectiveLieBound
