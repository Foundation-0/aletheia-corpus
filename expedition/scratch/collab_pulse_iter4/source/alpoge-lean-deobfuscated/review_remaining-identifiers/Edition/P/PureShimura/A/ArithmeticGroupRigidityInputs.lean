/- Reading edition
Formulates lattice covering bounds, unitary representation extension, Steinberg-type
generation, sl2 exponential identities and unipotent closure statements as propositions,
then chains them into implications toward counting and period setups.
-/

import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.F.FixedVectorSubspacesAndCommutators
import P.PureShimura.E.ExtendedGaloisImageStatements
import P.PureShimura.T.TensorPowerMatrixMinors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Filter Topology RealInnerProductSpace

structure DegreeCompatible (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [pairing2 : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] DegreeCompatible.nm DegreeCompatible.pairing2 DegreeCompatible.cp
def DegreeCompatible.Invariant2 {G : Type} [Group G] (R : DegreeCompatible G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def ForAllLattices (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def fundamentalDomainCoveringBound : Prop := ForAllLattices fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def boundedFrameRescaling : Prop := ForAllLattices fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : DegreeCompatible Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.Invariant2 {α | α.1 ∈ Λ j} v} ∧ R.Invariant2 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.Invariant2 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.Invariant2 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def SubgroupClosureAndRationality : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : DegreeCompatible Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.Invariant2 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.Invariant2 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def HeisenbergMatrixCoefficient : Prop := ∀ (G : Type) [Group G] (R : DegreeCompatible G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.Invariant2 (Set.range x) u₀ → (∀ w, R.Invariant2 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def PrimeToPTorsionGeneration : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : DegreeCompatible G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def sl2TripleExpIdentities : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : SquareMatrix n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : SquareMatrix n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : Datum2) {r : ℕ} [Fact r.Prime]
def adExp (Z : Vec2 D.n ℚ_[r]) : SquareMatrix D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure ReducedBoundProperties (Z : Fin 3 → Fin 3 → Vec2 D.n ℚ_[r]) (a : Vec2 D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (Vec2 D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  isActiveSlot : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def boundedSteinbergGeneratorsExist : Prop := ∀ D₀, isIrreducibleDatum D₀ → hasBoundedFullSymmetricFrame D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, isIrreducibleDatum D → D.n ≤ n →
  AdmissibleExtension D₀ D ι X X → ∃ Z a, ReducedBoundProperties D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def boundedRationalInteriorBall : Prop := ∀ (D : Datum2) (r : ℕ) [Fact r.Prime] (S : Submonoid (SquareMatrix D.n ℚ_[r])) (N : Set (Vec2 D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], adExp D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.isAutomorphismMatrix D.L g → E.FormAlgebra ε g 1 → g ∈ closure (S : Set (SquareMatrix D.n ℚ_[r]))
def DerivationKernelCondition : Prop := ∀ (D : Datum2) (M : ℕ) (τ : SquareMatrix D.n ℚ), isIrreducibleDatum D → 0 < M → D.EquivariantBasisChanges D τ → (∃ x ∈ D.X, reindexRat τ x = x) → ¬ IsOfFinOrder τ →
  FrameworkConditions D ⊆ closure (realSquareMatrix '' Submonoid.closure (insert τ (queryKey '' D.level2 M)))
def DerivationKernelReduction : Prop := QuadraticFieldExtensionBound → FiniteGrowthAlgebra.invariantSubspaceClosed → DerivationKernelCondition
def closedUnipotentSubgroupFull : Prop := ∀ (D : Datum2) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), isIrreducibleDatum D → 3 < r → ReducedBoundProperties D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = adExp D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = adExp D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.level2 (3 * r ^ j), ∃ g ∈ S, g.1 = E.toPadicSquareMatrix (queryKey γ)) ∧
      FrameworkConditions D ⊆ closure (realSquareMatrix '' {α ∈ E.UniformResiduesBelowDepth D r 3 | ∃ g ∈ S, g.1 = E.toPadicSquareMatrix α})
def unipotentClosureOfInputs : Prop := sl2TripleExpIdentities → boundedRationalInteriorBall → E.SemisimpleTorsionApproximation → DerivationKernelCondition → closedUnipotentSubgroupFull
def OrbitCountingBound : Prop := forAllPeriodPoints fun c D X => ∃ (p : ℕ → Vec2 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ i, 0 < m i ∧ approxClosure D 1 (act2 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, approxClosure D 1 y (p i) → m i ≤ {γ ∈ D.level2 3 | approxClosure D c (act2 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def coverCountingOfInputs : Prop := ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → latticePointPackingBound → boundedBasisAndDisplacement → BoundedThetaSetupExists → fundamentalDomainCoveringBound → boundedFrameRescaling → SubgroupClosureAndRationality → HeisenbergMatrixCoefficient → PrimeToPTorsionGeneration → sl2TripleExpIdentities → boundedSteinbergGeneratorsExist → E.ArithmeticElementsLiftToSiegel → closedUnipotentSubgroupFull → OrbitCountingBound → pairReduction

structure BoundedRepresentation (D : Datum2) (J : Vec2 D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → Vec2 D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  hCompact2 : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.exceptionRateNNReal D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def adaptedChevalleyGeneratorsExist : Prop := ∀ D J m (A : SquareMatrix m ℤ) e f, BoundedRepresentation D J A e f → ∃ e' f', BoundedRepresentation D J A e' f' ∧
  ∀ i, ad D.L ℂ (permutationTags J) *ᵥ e' i = 0 ∨ ad D.L ℂ (permutationTags J) *ᵥ e' i = I • e' i
def PreservesInvariantSubspaces (D : Datum2) (g : SquareMatrix D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ FrameworkConditions D, ∀ w ∈ W, EntrywiseAnalyticAt.G.rho2 (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, EntrywiseAnalyticAt.G.rho2 (Fin m) (g.map ofReal) *ᵥ w ∈ W
def CongruenceZariskiDensity : Prop := ∀ (D : Datum2) (α : SquareMatrix D.n ℚ) (q : ℕ), D.EquivariantBasisChanges D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → PreservesInvariantSubspaces D (realSquareMatrix α)
def boundedRepresentatives : Prop := ∀ D J m (A : SquareMatrix m ℤ) e f, BoundedRepresentation D J A e f → ∀ g, hasFamilySizeWithAdvice D g → PreservesInvariantSubspaces D g → g ∈ FrameworkConditions D
def periodSetupOfClosedGroup : Prop := QuadraticFieldExtensionBound → CongruenceZariskiDensity
def BoundedRepresentativesImplication : Prop := QuadraticFieldExtensionBound → adaptedChevalleyGeneratorsExist → boundedRepresentatives

end PureShimura2.SubdataAndModularForms
