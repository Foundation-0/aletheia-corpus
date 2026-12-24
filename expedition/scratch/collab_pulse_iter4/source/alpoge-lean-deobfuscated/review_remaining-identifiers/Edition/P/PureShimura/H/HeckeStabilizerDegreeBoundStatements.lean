/- Reading edition
States the Prop-level inputs for Hecke-type stabilizer degree bounds, including
modular-form space axioms, polynomially bounded degrees at fixed points, theta height
transport under rational isogenies, and implications assembling coordinate, restricted and
combined stabilizer bounds.
-/

import P.PureShimura.A.ArithmeticPointBoundInputs
import P.PureShimura.G.GradedFunctionDegreeBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex MvPolynomial
open Transfer4 (queryKey Lower2 Eqv)
open W (reindexRat AdmissibleExtension isIrreducibleDatum CoordinateRankEmbedding IsBoundedAlgebraic HasBoundedRepresentative)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E (ComplexSubfield IsConjugateAtLevel RationalSlTwoFrame ColumnTransferFromRankEmbeddings)
open LinearGroup (SpannedByBounded)
variable (S : Scheme2)
def modularFormSet (D : Datum2) (Γ : Subgroup (IntGL D.n)) (k : ℕ) : Set (Vec2 D.n ℝ → ℂ) := {f | isAutomorphicOfWeight D Γ k f}
def leftKer (D : Datum2) (Γ : Subgroup (IntGL D.n)) (U : RationalSubspace D.n) (x : Vec2 D.n ℝ) (d : ℕ) : Prop := extendedDegree (modularFormSet D Γ) (D.subspaceSlice U x) (D.hFinMod U x) d
def fixedSubspace {n : ℕ} {ι : Type} (δ : ι → SquareMatrix n ℚ) : RationalSubspace n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def ModularFormSpaceAxioms : Prop := ∀ D : Datum2, (∀ Γ, IsGradedFunctionAlgebra (modularFormSet D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, GradedFunctionFramework D.X θ 𝒯 (modularFormSet D (D.level2 M)) k₀) ∧ ∀ α Γ Γ' k f, D.EquivariantBasisChanges D α → Γ ≤ D.level2 1 → Γ' ≤ D.level2 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, queryKey γ'.1 * α = α * queryKey γ.1) → f ∈ modularFormSet D Γ k → (fun x => f (reindexRat α x) / D.idx5 (hMem8 α) x ^ k) ∈ modularFormSet D Γ' k
def BoundTransferStatement : Prop := ∀ (D : Datum2) Γ Γ' M B Z y₀ (s : Finset (IntGL D.n)), GradingRep D Γ M → GradingRep D Γ' M → Γ ≤ Γ' → B ⊆ D.X → IsIntegralZeroSet (modularFormSet D (D.level2 M)) B →
  y₀ ∈ B → LinearGroup.approxClosure D M Z → orbitSet Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ act2 a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', act2 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, DimensionAtMost (modularFormSet D Γ' (k + C)) B m → DimensionAtMost (modularFormSet D Γ k) B (s.card * m)
def InducedHomFamilyExists : Prop := ∀ (D : Datum2) M w r (z : _ → Fin r → ℂ) Δ U x, CoordinateRankEmbedding D M w z Δ → D.TorsionMatrixCompatibility U x →
  ∃ I : Fin (D.hFinMod U x + 1) → Fin r, IsHomogeneouslyDense (D.subspaceSlice U x) fun y => z y ∘ I
def ChartPointLiftsAlongMorphism : Prop := ∀ (D : Datum2) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (IntGL D.n)), CoordinateRankEmbedding D 3 w z Δ → GradingRep D Γ M → D.TorsionMatrixCompatibility U x →
  leftKer D (D.level2 3) U x d → (∀ γ ∈ D.level2 3, act2 γ '' D.subspaceSlice U x = D.subspaceSlice U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  leftKer D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def FixedPointDegreeSumBound : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : Datum2) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → SquareMatrix D.n ℚ),
  D.n ≤ n → CoordinateRankEmbedding D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ Lower2 N (δ i j) ∧ reindexRat (δ i j) (x i) = x i) →
  (Function.Injective fun i => orbitSet (D.level2 M) (D.subspaceSlice (fixedSubspace (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.IsAdmissibleExtension (fixedSubspace (δ i)) (x i) ∧ leftKer D (D.level2 M) (fixedSubspace (δ i)) (x i) (d i)
def frameTransportUnderBasisChange : Prop := ∀ (D : Datum2) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, CoordinateRankEmbedding D 3 w z Δ → 0 < M → 3 ∣ M → D.TorsionMatrixCompatibility V y →
  y₁ ∈ D.subspaceSlice (D.lieCenter V) y → leftKer D (D.level2 M) V y₁ d → leftKer D (D.level2 M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def RootExponentialParametrization : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure PolynomialCertificate (D : Datum2) (a : Vec2 D.n ℤ) (Y : ℕ) (G : SquareMatrix D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  jets : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.EquivariantBasisChanges D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} ∧ ∀ b, ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0 → α *ᵥ b = b
def uniformPointStabilizerBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : Vec2 D.n ℤ) (B : ℕ), LinearGroup.IsKilledByAd D x (matrixCentralizer a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, PolynomialCertificate D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ Lower2 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0)
def reductionStabilizerBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.TorsionMatrixCompatibility V y → SpannedByBounded V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : Vec2 D.n ℤ, ∃ x ∈ D.subspaceSlice V y, RationalSlTwoFrame D V t x ∧ eval (matrixCentralizer t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def coordinateStabilizerBound : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U B → IsConjugateAtLevel D U → 0 < M → 3 ∣ M →
  leftKer D (D.level2 M) (D.lieCenter U) y ((B + M + 2) ^ c)
def uniformRestrictedStabilizerBound : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → leftKer D (D.level2 M) U y ((B + M + 2) ^ c)
def ThetaHeightUnderHeckeBound : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → HasBoundedRepresentative η ((S.C D).θ 3 y) → D.Hom D α → Lower2 N α →
  HasBoundedRepresentative ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (reindexRat α y))
def SmallPointChartReduction : Prop := ∀ (D : Datum2) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.IntegralChangeOfBasis P c₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def QuantitativeLocalChartBound : Prop := ∀ (D : Datum2) (ch : FunctionalTranscendence.ThetaCoordinateChange D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.IntegralChangeOfBasis P c₀ y → (S.C D).Support2 k y →
  (S.C D).HasIntegralHeightBound k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => Siegel2.F.embed2 ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def ReductionFromSubgroupCounting : Prop := ∀ (D : Datum2) (ch : FunctionalTranscendence.ThetaCoordinateChange D), ∃ c : ℕ, ∀ V y (B : ℕ), D.TorsionMatrixCompatibility V y → SpannedByBounded V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.hFinMod V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.hFinMod V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ Lower2 N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      reindexRat α y ∈ D.subspaceSlice V y ∧ ρ * ‖ch.cd (reindexRat α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def SeparatingFormsExist2 : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B →
  ∃ I : Fin (D.hFinMod V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → Lower2 N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → reindexRat α y ∈ D.subspaceSlice V y → eval ((S.C D).θ 3 (reindexRat α y) ∘ I) Φ = 0) → Φ = 0
def DoubleCoverWithSmallBoundary : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.hFinMod V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B' → D.Hom D δ → Lower2 N δ → leftKer D (D.level2 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, IsBoundedAlgebraic X (P.coeff μ)) ∧ ∀ x ∈ D.subspaceSlice V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (reindexRat δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (Siegel2.F.embed2 ((S.C D).θ 3) i₀ x)
      (Siegel2.F.embed2 ((S.C D).θ 3) i₁ (reindexRat δ x))) (q i)) P = 0
def LevelSubgroupEtaleReduction : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ V x δ i₀, D.TorsionMatrixCompatibility V x → D.EquivariantBasisChanges D δ → reindexRat δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → LinearGroup.IsKilledByAd D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.hFinMod V x) → _, nhds 0 ≤ (nhdsWithin x (D.subspaceSlice V x)).map
    fun y i => Siegel2.F.embed2 θ i₀ y (I i) - Siegel2.F.embed2 θ i₀ (reindexRat δ y) (I i)
def schemeStabilizerBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).Support2 k y → D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U B → x ∈ D.subspaceSlice (D.lieCenter U) y →
  RationalSlTwoFrame D (D.lieCenter U) t x → |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).Support2 k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).GaloisCompatibleData σ y y u → (S.C D).GaloisCompatibleData σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def CoordinateStabilizerFromInputs : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → reductionStabilizerBound → uniformPointStabilizerBound → FixedPointDegreeSumBound → frameTransportUnderBasisChange → coordinateStabilizerBound
def RestrictedStabilizerFromInputs : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → SubdataAndModularForms.embeddingFactorizationBound → ColumnTransferFromRankEmbeddings → reductionStabilizerBound → ModularFormSpaceAxioms → FiniteDegreeClosureCardBound → uniformRestrictedStabilizerBound
def ThetaHeightFromAdicLift : Prop := SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → SubdataAndModularForms.boundedIntegralityClosure → ThetaHeightUnderHeckeBound S
def AnnihilatingPolyAssembly : Prop := SeparatingFormsExist2 S → HomogeneousEliminationBound → ThetaHeightUnderHeckeBound S → W.siegelKernelSpanBound → ModularFormSpaceAxioms → DoubleCoverWithSmallBoundary S
def CombinedStabilizerFromInputs : Prop := coordinateStabilizerBound → uniformPointStabilizerBound → DoubleCoverWithSmallBoundary S → LevelSubgroupEtaleReduction → DuplicationModelHeightLowerBound → DenominatorHeightBound → schemeStabilizerBound S → combinedStabilizerBound S
end PureShimura2.GeometricPointStabilizers
