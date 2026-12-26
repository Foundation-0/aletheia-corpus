/- Reading edition
Collects effective statements with explicit constant dependence about Lie lattices,
unipotent words, p-adic approximations, number-field discriminants, torsion characters and
orbit counts, used as inputs elsewhere.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.SpecialPoints.L.LieDataAndFieldSizeBounds

open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix)
def T.ModelProjectiveEmbeddingBounds [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] (S : Scheme2) : Prop := ∀ D₀, hasBoundedRepresentationData D₀ → ∀ n, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D₀) (PureShimuraBounds2.T.Condition n)) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∃ (r : Datum2 → ℕ → ℕ)
  (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoordinateRankEmbedding D M w (z D M) ((X + 2) ^ c) ∧ scaledOrbitSet D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (reindexRat α y)) (z D' M')
end PureShimura2.SubdataAndModularForms
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex NumberField Filter Topology
open Transfer4 (RulePiece queryKey Lower2 Eqv logT IsAdaptedPoint ForwardStep)
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E hiding EffectiveConductorInertiaBound ValuationCenterCountBound LinearDescentOfTrivialTorsionFiber combinedStabilizerBound boundedAffineSubspaceLift Ext ValuationCenterFromZeroFree DescendedFunctionFromExt LiftingFromDescendedFunction StabilizerBoundFromExt PeriodWitnessFromExt hLambdaR FrobeniusApproximation consequencesOfThetaComparison LatticeExpression SeparatedByPoints
open Top (IsVariableOrZero boundedSubspaceWithPrime)
def T.uniformLevelBound [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D D' : Datum2, hasBoundedRepresentationData D → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.affineLineGrading 8) PureShimuraBounds2.T.Condition fun n : ℕ => ∀ j : ℕ, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.affineLineGrading 8) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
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
end PureShimura2.GeometricPointStabilizers
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex MvPolynomial
open Transfer4 (queryKey Lower2 Eqv)
open W (reindexRat AdmissibleExtension isIrreducibleDatum CoordinateRankEmbedding IsBoundedAlgebraic HasBoundedRepresentative)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E (ComplexSubfield IsConjugateAtLevel RationalSlTwoFrame ColumnTransferFromRankEmbeddings)
open LinearGroup (SpannedByBounded)
def T.FixedPointDegreeSumBound [PureShimuraBounds2.T.Sc] : Prop := ∀ n s, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.Condition s)) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (D : Datum2) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → SquareMatrix D.n ℚ),
  D.n ≤ n → CoordinateRankEmbedding D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ Lower2 N (δ i j) ∧ reindexRat (δ i j) (x i) = x i) →
  (Function.Injective fun i => orbitSet (D.level2 M) (D.subspaceSlice (fixedSubspace (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.IsAdmissibleExtension (fixedSubspace (δ i)) (x i) ∧ leftKer D (D.level2 M) (fixedSubspace (δ i)) (x i) (d i)
def T.uniformPointStabilizerBound [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D : Datum2, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ x ∈ D.X, ∀ (a : Vec2 D.n ℤ) (B : ℕ), LinearGroup.IsKilledByAd D x (matrixCentralizer a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, PolynomialCertificate D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ Lower2 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0)
end PureShimura2.GeometricPointStabilizers
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)
def T.ForAllMinimalIdeals [PureShimuraBounds2.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} (_ : LieLattice2 n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c) 𝔨 PureShimuraBounds2.T.Condition fun C : ℕ => ∀ n (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), withinBounds L v c b → P c C L v b
def T.GoodReductionBound2 [PureShimuraBounds2.T.Sc] : Prop := T.ForAllMinimalIdeals (PureShimuraBounds2.T.affineLineGrading 1) fun c C n L K _ _ v b => ∀ h, residualTerm2 L c h → logT v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  RationalPeriodMap v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : Vec2 n K))
def T.NilpotentExpEstimates [PureShimuraBounds2.T.Sc] : Prop := T.ForAllMinimalIdeals (PureShimuraBounds2.T.affineLineGrading 1) fun _ C n L K _ _ v b => generatedGroup L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), ExponentVector L y g → harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, ExponentVector L y g ∧ ExponentVector L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → logT v r y → RationalPeriodMap v (b ^ C * r) (g.1 - 1)
def T.UnipotentWordTranslation [PureShimuraBounds2.T.Sc] : Prop := T.ForAllMinimalIdeals (PureShimuraBounds2.T.affineLineGrading 2) fun c C _ L K _ _ v b => ∀ V h r, residualTerm2 L c h → logT v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), logT v r m → ∃ u, UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, UniformResiduesBelowDepth L v c V h r u → u ∈ generatedGroup L K ∧ RationalPeriodMap v (b ^ C * r) (u.1 - 1) ∧ UniformResiduesBelowDepth L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', UniformResiduesBelowDepth L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def T.hasModularRealizations [PureShimuraBounds2.T.Sc] : Prop := T.ForAllMinimalIdeals (PureShimuraBounds2.T.affineLineGrading 3) fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (Vec2 n K)) (I : Set ℤ), residualTerm2 L c h → logT v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    IsBoundedApproximation v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def T.factorization3 [PureShimuraBounds2.T.Sc] : Prop := T.ForAllMinimalIdeals (PureShimuraBounds2.T.affineLineGrading 4) fun c C _ L K _ _ v b => ∀ V h h' r s, residualTerm2 L c h → logT v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → residualTerm2 L c h' → h' ∈ V → logT v s (h' - h) → b ^ C * r < 1 →
    (∀ i, IsBoundedApproximation v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ UniformResiduesBelowDepth L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', UniformResiduesBelowDepth L v c V h r u → UniformResiduesBelowDepth L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, IsBoundedApproximation v (b ^ C * r) (lo L h' i) (lo L h i) ∧ IsBoundedApproximation v (b ^ C * r) (lo L h i) (lo L h' i)
def T.UniformlyBoundedProperty [PureShimuraBounds2.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l},
    SameWeightHeightLe L l c a β B δ w t → Prop) : Prop := ∀ c, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c) 𝔨 PureShimuraBounds2.T.Condition fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition c) (PureShimuraBounds2.T.Condition C)) 𝔨 PureShimuraBounds2.T.Condition fun C' : ℕ => ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : SameWeightHeightLe L l c a β B δ w t), P C C' d
def T.boundedQuotientFamily [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 5) fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1}, ∃ u,
  UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def T.WeightOneCaseOrbitCount [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 6) fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, Lower L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def T.Sl2CaseConjugateInverse [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 2) fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ generatedGroup L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def T.Sl2CaseConjugateBounded [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 5) fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ ProductExpansionNormBounds L l → Control (padicVal l) (l ^ (C' * β)) (t⁻¹ * k * t)
def T.BoundedProjectorRealization [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 2) fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} ⊓ MulAction.stabilizer (padicGL n l) (↑(u * t) : padicGL n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (ProductExpansionNormBounds L l).relIndex S ∧ ∀ s ∈ S, Control (padicVal l) (l ^ (C' * β)) (t⁻¹ * s * t)
def T.Sl2CaseOrbitCount [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 6) fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, Lower L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def T.BoundedSymplecticDiagonalization [PureShimuraBounds2.T.Sc] : Prop := T.UniformlyBoundedProperty (PureShimuraBounds2.T.affineLineGrading 2) fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    Control (padicVal l) (l ^ (4 * a + C' * β)) g ∧ RationalPeriodMap (padicVal l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, logT (padicVal l) 1 y →
      ∃ y' ∈ lo L d.h' 0, logT (padicVal l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → logT (padicVal l) 1 ((k * t)⁻¹.1 *ᵥ y) → logT (padicVal l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura2.PadicLevelBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm)
open Transfer4 (Lower2)
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral FrameworkConditions IsEquivariantEmbedding DiagonalTorsion ExplicitAbc respectsWeights toFamily2 hScaledBound)
open SubdataAndModularForms (hMem8)
open W (isIrreducibleDatum)
def T.ForAllThetaCoordinateModels [PureShimuraBounds2.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : LieLattice2 n} (_ : LieLattice2 n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (Vec2 n K)},
    RootDecomposition L T → RootDecomposition L T' → Val K → ℝ → SquareMatrix n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.Condition n')) 𝔨 PureShimuraBounds2.T.Condition fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.Condition n')) (PureShimuraBounds2.T.Condition c)) 𝔨 PureShimuraBounds2.T.Condition fun C : ℕ =>
  ∀ (L : LieLattice2 n) (L' : LieLattice2 n') (K : Type) [Field K] [CharZero K] T T' (R : RootDecomposition L T) (R' : RootDecomposition L T') (v : Val K) b e e' ψ,
    isChartPlace L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def T.MainReduction3 [PureShimuraBounds2.T.Sc] : Prop := T.ForAllThetaCoordinateModels (PureShimuraBounds2.T.affineLineGrading 1) fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.BoundedRepresentation v e ψ (b ^ C) ∧ R.BoundedRepresentation v e e (b ^ C) ∧
  ∀ a ∈ T, residualTerm2 L c a → logT v (b ^ C) a
def T.largeEntryWitnessStatement [PureShimuraBounds2.T.Sc] : Prop := T.ForAllThetaCoordinateModels (PureShimuraBounds2.T.affineLineGrading 4) fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, IteratedContraction L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', UniformResiduesBelowDepth L v c V a r u ∧ UniformResiduesBelowDepth L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def T.embeddingDomainCorrespondence [PureShimuraBounds2.T.Sc] : Prop := ∀ n, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] T (R : RootDecomposition L T) (e : SquareMatrix n K) μ a,
  (killingMatrix2 L K).det ≠ 0 → Condition L e → R.BoxRow e → μ ∈ T → residualTerm2 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → residualTerm2 L c a →
  ∃ h x E F B, WeightControlled R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def T.polynomialClosureProperties [PureShimuraBounds2.T.Sc] : Prop := T.ForAllThetaCoordinateModels (PureShimuraBounds2.T.affineLineGrading 5) fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, residualTerm2 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, WeightControlled R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ FieldInequalityAt L v T c e ψ h hw r
def T.unitModulusIntegralCountBound [PureShimuraBounds2.T.Sc] : Prop := ∀ d, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition d) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (F : ComplexSubfield) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def T.FieldDegreeStatement [PureShimuraBounds2.T.Sc] : Prop := PureShimuraBounds2.T.ExponentVector .top (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ f, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition f) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun H : ℕ => ∃ F : ComplexSubfield, BoundedRepresentation H F ∧ FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : Place2 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.IsProductDecomp σ → ∃ τ ∈ s, IsRelated2 F σ τ
def T.FieldEnlargementBound [PureShimuraBounds2.T.Sc] : Prop := ∀ d, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition d) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (F K : ComplexSubfield) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def T.SchemeClassFromZeroBound [PureShimuraBounds2.T.Sc] : Prop := ∀ d, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition d) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (F : ComplexSubfield) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, Place2 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).IsProductDecomp ρ ∧ IsRelated2 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).IsProductDecomp ρ ∧ IsRelated2 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def T.divisorCountBounds [PureShimuraBounds2.T.Sc] : Prop := ∀ k : ℕ, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition k) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card
def T.BoundedDenominatorStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D : Datum2, isIrreducibleDatum D → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ y U t (E : ℕ) x 𝔱 δ, DiagonalTorsion D y U t E x 𝔱 δ → ∃ (R : RootDecomposition D.L (degreeBlock 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ firstRadius x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
def T.centralIdempotentDataStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D : Datum2, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.affineLineGrading 2) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : RootDecomposition D.L (degreeBlock 𝔱)) F, FrameworkConditions D y U t B → IsEquivariantEmbedding D U e →
  DiagonalTorsion D y U t E x 𝔱 δ → firstRadius x δ R F q → R.BoxRow e ∧ entriesInField F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ ProjectorTorusData D U 𝔱 t e ε μ w q'
def T.RetractionForLocalCharts [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D D' : Datum2, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition D') (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun H : ℕ => ∃ F₀ : ComplexSubfield, BoundedRepresentation H F₀ ∧ FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.IsMinimalLie U y → D'.IsMinimalLie U' y' → ExplicitAbc ψ U U' β e e' → D.PrimePowerOrbitLocalSpec (toFamily2 D U) N → D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N' →
    productCoeff D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, IsRelated2 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : RootDecomposition D.L T), R.BoxRow e →
      0 < c ∧ IsIntegralWithDenom (c * N ^ 2) e ∧ IsIntegralWithDenom (c * N' ^ 2) e'
end PureShimura2.PadicLevelBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm twistMatrix)
open Transfer4 (Lower2)
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral FrameworkConditions IsEquivariantEmbedding DiagonalTorsion ExplicitAbc respectsWeights toFamily2 hScaledBound HasIntegralScaling IsAnalyticallyIrreducible DegreeCompatible IsTrivialModOnSubspace GradingRep absoluteConstsBounded DerivationTools CommensuratesWithLevel IsAdmissibleIsogenyFamily SymplecticGrowth)
open SubdataAndModularForms (hMem8 hPolar hasBoundedRepresentationData)
open W (isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding realSquareMatrix)
def T.fixedPointOrbitBound [PureShimuraBounds2.T.Sc] : Prop := ∀ n, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.affineLineGrading 2) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (D : Datum2) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n → Set (FiniteGrowthAlgebra D.n)), D.n ≤ n →
  CoordinateRankEmbedding D 3 k z Δ → GradingRep D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ Lower2 N a.1) ∧
          ∀ γ ∈ (D.level2 3).map std_properties, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (FiniteGrowthAlgebra D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map std_properties) →
  absoluteConstsBounded D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, reindexRat δ.1.1 x = x ∧ reindexRat δ.2.1 x = x ∧ y = reindexRat g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def T.cellOrbitBoundStatement [PureShimuraBounds2.T.Sc] : Prop := ∀ n, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.affineLineGrading 3) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (D : Datum2) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : DominatesLogIterates D M δ w), D.n ≤ n → CoordinateRankEmbedding D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ Lower2 N a.1 ∧ reindexRat a.1 x = x) →
  absoluteConstsBounded D g.Γ {y | ∃ q ∈ g.CellAssignment, y = reindexRat q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)
def T.reductionExistsStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D : Datum2, isIrreducibleDatum D → ∀ f, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ (F : ComplexSubfield) [NumberField F] (ε : SquareMatrix D.n ℂ), IsTotallyRealGaloisNumberField F → Module.finrank ℚ F ≤ f → entriesInField F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ lieCenter D.L ℂ → (∀ ω ∈ lieCenter D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : Datum2) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (GaloisTransferData D D₁ F ε q)
def T.boundedAbelianFrameLift [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D D' : Datum2, isIrreducibleDatum D → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.affineLineGrading 3) PureShimuraBounds2.T.Condition fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ f, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.affineLineGrading 3) PureShimuraBounds2.T.Condition fun n : ℕ => PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.affineLineGrading 3) PureShimuraBounds2.T.Condition fun C : ℕ => ∀ P : Polynomial ℚ, ∃ (K : ComplexSubfield) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → DiagonalTorsion D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' tPrime δ' N, FrameworkConditions D y U t B → IsMinimalFlat D' U' y' →
      (∃ N ≤ B, D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N) → ExplicitAbc ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → respectsWeights ψ p E δ →
      DiagonalTorsion D y U t E x' tPrime δ' → respectsWeights ψ p' E δ' → IsAnalyticallyIrreducible D K e tPrime → IsLeast {N | HasIntegralScaling ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (BoundedReductionData ⟨y, x, x', U, 𝔱, tPrime, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
def T.ForAllPeriodSetups [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] (𝔨 : ℕ) (P : ℕ → ∀ {D D' : Datum2} {i : Support2 D D'} {c q : ℕ}, BoundedReductionData i c q → Prop) : Prop := ∀ D D' : Datum2, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) 𝔨 PureShimuraBounds2.T.Condition fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition c)) 𝔨 PureShimuraBounds2.T.Condition fun C : ℕ =>
  ∀ (i : Support2 D D') q (s : BoundedReductionData i c q), P C s
def T.conductorBoundStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := T.ForAllPeriodSetups (PureShimuraBounds2.T.affineLineGrading 6) fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : SeparationBoundData s, i.N ≤ (q * τ.N) ^ C
def T.ComponentBoundsAssembly [PureShimuraBounds2.T.Sc] : Prop := ∀ c₁, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c₁) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun C : ℕ => ∀ (D D' D₁ : Datum2) (i : Support2 D D') c q q₁ (s : BoundedReductionData i c q) (τ : SeparationBoundData s) (b : GaloisTransferData D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (killingMatrix2 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.Upper w s.w.1 → b.Upper δ δ₀ → FiniteCoords D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 i.F ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : SameWeightHeightLe D₁.L l c₁ (τ.a l) β τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) t₀), d.t₀ = t₀ ∧ b.shareChannel (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def T.heightsStatementFromUniform [PureShimuraBounds2.T.Sc] : Prop := ∀ c₁, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c₁) (PureShimuraBounds2.T.affineLineGrading 2) PureShimuraBounds2.T.Condition fun C : ℕ => ∀ (D D' D₁ : Datum2) (i : Support2 D D') c q q₁ (s : BoundedReductionData i c q) (τ : SeparationBoundData s) (b : GaloisTransferData D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 i.F ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : FiniteGrowthAlgebra D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.Upper w s.w.1 ∧ b.Upper δ δ₀ ∧ FiniteCoords D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ Lower2 (q₁ ^ C) a.1 ∧ reindexRat a.1 (reindexRat (height_mul2 ℚ b.ι) i.x) = reindexRat (height_mul2 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ genericFiberMap {δ.1, w.1} ∧
    ∀ l : pairConsistencyIndicator, (l.1 ∣ i.p * i.p' → Control (padicVal l) 1 (shiftedCoordEval l t)) ∧ (l ∉ τ.𝓛 → Control (padicVal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (shiftedCoordEval l t)) ∧ (l ∈ τ.𝓛 →
      Control (padicVal l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (shiftedCoordEval l t) ∧ ∀ β t₀ (d : SameWeightHeightLe D₁.L l c₁ (τ.a l) β τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) t₀),
        b.shareChannel (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → Control (padicVal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * shiftedCoordEval l t))
def T.liftedCellExistsStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := ∀ D D' : Datum2, ∀ c f, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.affineLineGrading 7) PureShimuraBounds2.T.Condition fun c₁ : ℕ => PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.affineLineGrading 7) PureShimuraBounds2.T.Condition fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.Condition D) (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition f)) (PureShimuraBounds2.T.Condition C)) (PureShimuraBounds2.T.affineLineGrading 7) PureShimuraBounds2.T.Condition fun C' : ℕ => ∀ (i : Support2 D D') q (s : BoundedReductionData i c q) (τ : SeparationBoundData s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : SeparationBoundData s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (LiftedCellData τ' c₁ C C' q₁)
def T.forAllGenerators [PureShimuraBounds2.T.Sc] (𝔨 : ℕ) (x : PureShimuraBounds2.T.KernelTestBounds) (P : ℕ → ∀ {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} {c₁ C C' q₁ : ℕ}, LiftedCellData τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 x (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition c₁)) 𝔨 PureShimuraBounds2.T.Condition fun C₀ : ℕ => ∀ C C', C₀ ≤ C → PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 (PureShimuraBounds2.T.KernelTestBounds.conj2 x (PureShimuraBounds2.T.Condition c)) (PureShimuraBounds2.T.Condition c₁)) (PureShimuraBounds2.T.Condition C)) (PureShimuraBounds2.T.Condition C')) 𝔨 PureShimuraBounds2.T.Condition fun k : ℕ => ∀ (D D' : Datum2) (i : Support2 D D') q (s : BoundedReductionData i c q) (τ : SeparationBoundData s) q₁ (κ : LiftedCellData τ c₁ C C' q₁), P k κ
end PureShimura2.PadicLevelBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm twistMatrix)
open Transfer4 (Lower2)
open E (ComplexSubfield)
open GeometricPointStabilizers (hScaledBound DegreeCompatible IsTrivialModOnSubspace GradingRep absoluteConstsBounded DerivationTools CommensuratesWithLevel IsAdmissibleIsogenyFamily IsSeparatedSet uniformLevelBound)
open SubdataAndModularForms (hMem8 hPolar)
open W (reindexRat realSquareMatrix)
def T.BoundedIndexPreimageSubgroup [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] : Prop := T.ForAllPeriodSetups (PureShimuraBounds2.T.affineLineGrading 1) fun C D _ i _ _ s => ∀ τ : SeparationBoundData s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* padicGL D.n l), absoluteGaloisGroup i ρ ρ' →
  IsCompatibleLadic ρ ϱ → let Γ₁ := (galoisStabilizer τ l).comap ((padicGLToComplex (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def T.DeepCongruenceInPGroup [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 2) .top fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ congruenceSubgroup3 D.L (padicVal l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  padicGLToComplex (τ.v l) k ∈ galoisStabilizer τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def T.ModularImageFiniteIndex [PureShimuraBounds2.T.Sc] : Prop := ∀ C₃ : ℕ, T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 3) (PureShimuraBounds2.T.Condition C₃) fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.CellAssignment →
    (∀ q ∈ κ.g.CellAssignment, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map std_properties) → CommensuratesWithLevel κ.g.Γ κ.M (κ.b.translateWitt R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, DegreeCompatible D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* padicGL D.n l, IsCompatibleLadic ρ ϱ →
      let Γ₁ := (galoisStabilizer τ l).comap ((padicGLToComplex (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def T.ThetaAnalyticContinuation [PureShimuraBounds2.T.Sc] : Prop := ∀ n, PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition n) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun c : ℕ => ∀ D : Datum2, D.n ≤ n → ∀ y ∈ D.X, ∀ g : FiniteGrowthAlgebra D.n, D.Hom D g.1 →
  (hPolar D y (reindexRat g.1 y - y) ≤ 1 → ∀ j ≤ n, weightedProductSum D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.level2 3).map std_properties →
    (Z + (killingMatrix2 D.L ℤ).det.natAbs + 2) ^ c * hPolar D y (reindexRat g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (matrixCentralizer a)) ∧
      ad D.L ℚ (matrixCentralizer a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * hPolar D y (countable_algebraicClosure_rat (matrixCentralizer a)) < 1 ∧ (a = 0 → g = 1)
def T.TraceProjectionValuationBound [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 3) .top fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * hMem8 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      hMem8 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).IsProductDecomp ρ ∧ IsRelated2 i.F σ ρ) → ξ ≤ 1 ∧
      (IsRelated2 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def T.BlockAnnihilationCriterion [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 4) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' →
  weightedProductSum κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.AnnihilatesBlocks (a * a'⁻¹).1
def T.BoundedSubdatumReduction [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 2) .top fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, Lower2 N d.1 ∧ κ.AnnihilatesBlocks d.1 ∧ A = hMem8 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def T.FrobeniusProjectiveFiltration [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 3) .top fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.HasLocalCellControl q₂ a → y' = a.1 *ᵥ matrixCentralizer y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.AnnihilatesBlocks (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') < 1 → y = 0
def T.ModelTransitionBounds [PureShimuraBounds2.T.Sc] : Prop := T.forAllGenerators (PureShimuraBounds2.T.affineLineGrading 5) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.SeparatedByPoints R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  DerivationTools κ.g.Γ κ.M (κ.b.translateWitt R) i.p i.p' E Z r i.x'
end PureShimura2.PadicLevelBounds
end
