/- Reading edition
States the analytic uniformization framework for theta-ratio charts as a chain of
propositions and implications. It covers admissible curves, defining prime ideals, growth
algebras, gradient transformation laws, invariant discriminants, chart reindexing and
finite chart covers.
-/

import Mathlib
import P.MixedShimura.M.MinimalLieDataForMixedFamilies
import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs
import P.Siegel.A.AlgebraicLocusUniformizationBranch
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def IsAdmissibleCurve2 (U : Uniform2 G m) (β : ℂ → Point3 G) : Prop := AnalyticOnNhd ℂ β upperHalf ∧ Set.MapsTo β upperHalf U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ upperHalf, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def ShiftChainCondition (U : Uniform2 G m) (φ : Point3 G → ℂ) : Prop := ∀ β, IsAdmissibleCurve2 U β → ExpGrowthBounded fun u => φ (β u)
def IsDefiningPrime (U : Uniform2 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def SeparatedByPoints (U : Uniform2 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = act5 γ v
structure IsAdmissibleUniformization (U : Uniform2 (g + r) m) : Prop where
  hFixes : ∀ γ ∈ U.Γ, FixesLowVectors γ ∧ (CongruentMod 4 (castBlock γ.1) 1 ∨ CongruentMod 4 (castBlock γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ siegelBlockMatrices g r
  tagCoordMap : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(hSignSq (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : SeparatedByPoints U
  conn : IsPreconnected U.Ω
structure IsGaloisCompatible2 (U : Uniform2 G m) {v1 : Point3 G} (C : LocalChartModel U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.baseForm (act5 γ v) = ε • (repMatrix ℂ γ * C.baseForm v)
  pairModel_property : ∀ i j, ShiftChainCondition U fun v => C.baseForm v i j
  projective_chart_result_of_embedding : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def HasEqualityFactorization (g r : ℕ) : Set (Point3 (g + r)) := {v | sym v ∈ siegelBlockMatrices g r}
def HeightBoundedAt (v : Point3 (g + r)) (X : ℝ) : Prop := Siegel2.AnalyticUniformization.SizeAtMost2 (upperTriangularCoords (tau2 (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(hSignSq (sym v) i j).im| ≤ X
def HasPolynomialGrowth5 (F : Point3 (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (HasEqualityFactorization g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ HasEqualityFactorization g r, ∀ X : ℝ, 1 ≤ X → HeightBoundedAt v X → ‖F v‖ ≤ C * X ^ n
def nonvanishingLocus {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def ratioCoords2 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.embed2 θ c₀ T)
def CoversThetaIndices {M : ℕ} (𝒯 : Finset (Finset (LayeredIndex g M))) (𝒰 : Finset (PreservesUpper g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def IsThetaRatioChart {M : ℕ} (U : Uniform2 (g + r) (Option (PreservesUpper g r M))) (c₀ : PreservesUpper g r M) (𝒰 : Finset (PreservesUpper g r M)) : Prop :=
  U.Γ = degree_closure_realization g r M ∧ U.Ω = sym ⁻¹' nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 ∧ U.x = fun v => ratioCoords2 (co M) c₀ 𝒰 (sym v)
structure ThetaCoordinateChange (g r M L : ℕ) (c₀ : PreservesUpper g r M) where
  n : ℕ
  U : Uniform2 (g + r) (Fin n)
  v1 : Point3 (g + r)
  C : LocalChartModel U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : PreservesUpper g r M → Fin n
  mu : IsAdmissibleUniformization U
  full : IsGaloisCompatible2 U C
  zariski_closure_is_submonoid : IsDefiningPrime U P
  indicatorWeight : U.Γ = degree_closure_realization g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.embed2 (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def TranscendenceStatement : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 G m) (Q : DefiningMatrices d (m ⊕ e))
  (S : Set (ParameterFiberPair G d e)) β, (∀ p ∈ S, MatchedBasic U Q p.1 p.2) → Lift Q.h S β →
    IsAdmissibleCurve2 U (fun u => (β u).2.1) ∧ ∀ j, ExpGrowthBounded fun u => (β u).2.2 j
def NonvanishingLocusConnected : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def ThetaRatioClosureStatement : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.coordForm θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ nonvanishingLocus X θ 𝒰 ∧ MvPolynomial.eval (ratioCoords2 θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, NonzeroScalarProportional (θ T) x) →
    ∀ W, F.Subvariety2 X (F.coordForm θ) W → (W ∩ nonvanishingLocus X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ ratioCoords2 θ c₀ 𝒰 '' nonvanishingLocus X θ 𝒰 ∧
      ∀ T ∈ nonvanishingLocus X θ 𝒰, (ratioCoords2 θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def CompatibilityData : Prop := ∀ g r : ℕ, IsOpen (HasEqualityFactorization g r) ∧ Convex ℝ (HasEqualityFactorization g r) ∧ ∃ 𝓗 : Subalgebra ℂ (Point3 (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ HasPolynomialGrowth5 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : Point3 g → ℂ, IsModerateGrowth F → (fun v => F (upperTriangularCoords (tau2 (sym v)))) ∈ 𝓗
def GrowthAlgebraImplication : Prop := hJCube → MixedShimura2.hBOne → CompatibilityData
def ThetaChartExistence : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → (∀ c₀, ∀ v ∈ HasEqualityFactorization g r, co M (sym v) c₀ ≠ 0 → ∃ f : archimedeanSum (g + r) → PreservesUpper g r M,
    Function.Injective (fderiv ℂ (fun y p => F.embed2 (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, CoversThetaIndices 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : Uniform2 (g + r) (Option (PreservesUpper g r M)), IsThetaRatioChart U c₀ 𝒰 ∧ IsAdmissibleUniformization U ∧ (U.Ω.Nonempty → ∃ P, IsDefiningPrime U P)
def ThetaChartImplication : Prop := GramDeterminantBounds → JacobiGroupLiftStatement → MixedCoordinateStatement → ComplexStructureEquivariance → MumfordTateAlgebraStatement → ActionCocycleIdentities → isBoundedMeasurable2 → uniformThetaSelfBound → NonvanishingLocusConnected → ThetaRatioClosureStatement → CompatibilityData → ThetaChartExistence
def ThetaInverseGrowth : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ heightSubmodule g, ∀ X : ℝ, 1 ≤ X → Siegel2.AnalyticUniformization.SizeAtMost2 v X →
  ‖thetaConstantAtLevel M (sym v)‖⁻¹ ≤ C * X ^ n
def ThetaInverseGrowthImplication : Prop := Siegel2.SecondAuxIndex → hLambdaBounds → ActionCocycleIdentities → ThetaInverseGrowth
def BoundedGrowthProperty : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : Uniform2 (g + r) m), IsAdmissibleUniformization U → ∀ β, IsAdmissibleCurve2 U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → HeightBoundedAt (β u) (C * Real.exp (C * u.im))
def CurveHeightBoundImplication : Prop := MixedCoordinateStatement → LiftGrowthBound → BoundedGrowthProperty
def AlgebraicDependenceStatement2 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) P (f : archimedeanSum G → m), IsDefiningPrime U P → IsPreconnected U.Ω →
  (∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act5 γ v) = φ v) → ShiftChainCondition U φ → isAlgebraicOver U.Ω (fun v p => U.x v (f p)) φ
def AlgebraicDependenceImplication : Prop := existsTranscendenceBasis → existsSeparableSystem → InverseFunctionTheorem2 → Siegel2.AnalyticUniformization.PointMorphisms → pairedRowProduct → BinaryField → IntegralScalingHeightBound → TranscendenceStatement → InvariantFunctionDescends → AlgebraicDependenceStatement2
def AdmissibleAlgebraExistence : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ 𝒰, CoversThetaIndices 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : Uniform2 (g + r) (Option (PreservesUpper g r M)),
  IsThetaRatioChart U c₀ 𝒰 → IsAdmissibleUniformization U → ∃ 𝓜 : Subalgebra ℂ (Point3 (g + r) → ℂ), (∀ F, HasPolynomialGrowth5 F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, ShiftChainCondition U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : archimedeanSum (g + r) → PreservesUpper g r M), IsDefiningPrime U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → AdmissibleFunctionAlgebra U (fun p => some (f p)) 𝓜
def AdmissibleAlgebraImplication : Prop := MixedShimura2.hBOne → NonvanishingLocusConnected → CompatibilityData → ThetaInverseGrowth → BoundedGrowthProperty → AlgebraicDependenceStatement2 → AdmissibleAlgebraExistence
def ThetaTransformation : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ heightSubmodule g, ∃ y : Fin g → LayeredIndex g M,
    (of fun j a => thetaGradient (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : SubFamily g) (ε : ℤ), ε = 1 ∨ ε = -1 → CongruentMod (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ heightSubmodule g, ∀ c₀ c : LayeredIndex g M,
    thetaConstantAtLevel M (sym v) c₀ • thetaGradient (sym (act5 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * thetaConstantAtLevel M (sym (act5 γ v)) c₀) • (den γ.1 (sym v) *ᵥ thetaGradient (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def ThetaGradientImplication : Prop := RelativeScaledBasisBound → ThetaAnalyticProperties → periodicity → transformLaw → ThetaTransformation
def mappedPoly {g r : ℕ} (M : ℕ) (c₀ : LayeredIndex g M) (y : Fin g → LayeredIndex g M) (c : Fin r → LayeredIndex g M) (v : Point3 (g + r)) : CoordinateFamily (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => thetaGradient (tau2 (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / thetaConstantAtLevel M (tau2 (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.embed2 (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (upperTriangularCoords (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def DetNonvanishing : Prop := ∀ g r M L c 𝒯, Good g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → LayeredIndex g M),
  (∀ γ ∈ degree_closure_realization g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ HasEqualityFactorization g r, thetaConstantAtLevel M (tau2 (sym v)) c₀ ≠ 0 →
    mappedPoly M c₀ y k (act5 γ v) = ε • (den γ.1 (sym v) * mappedPoly M c₀ y k v)) ∧
  (∀ v ∈ HasEqualityFactorization g r, thetaConstantAtLevel M (tau2 (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => thetaGradient (tau2 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (mappedPoly M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ degree_closure_realization g r L, ∀ v ∈ HasEqualityFactorization g r,
    thetaConstantAtLevel M (tau2 (sym (act5 γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * thetaConstantAtLevel M (tau2 (sym v)) c₀ ^ (2 * n)
def GradientMatrixImplication : Prop := GramDeterminantBounds → JacobiGroupLiftStatement → MixedCoordinateStatement → ActionCocycleIdentities → ActionDerivativeFormula → MixedShimura2.hBOne → isBoundedMeasurable2 → CompatibilityData → ThetaTransformation → DetNonvanishing
def InvariantDiscriminantExistence : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) (f : archimedeanSum G → m) 𝓜, AdmissibleFunctionAlgebra U f 𝓜 →
  ∀ (W : Point3 G → CoordinateFamily G) (ι : Point3 G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (act5 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (act5 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (act5 γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : LocalChartModel U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.baseForm v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (act5 γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.baseForm (act5 γ v) = ε • (repMatrix ℂ γ * C.baseForm v)
def InvariantDiscriminantImplication : Prop := ActionCocycleIdentities → ActionDerivativeFormula → hPos13 → InvariantDiscriminantExistence
def LocalizedChartExtension : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : Uniform2 G m) (δ : Point3 G → ℂ) (ψ : Point3 G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (act5 γ v) = δ v ∧ ψ (act5 γ v) = ψ v) →
    ∃ U' : Uniform2 G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def AnalyticityAndNormalSums : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def ChartReindexing : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) v1 (C : LocalChartModel U v1) (δ : Point3 G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → isAlgebraicOver C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (act5 γ v) = δ v ∧ ∀ k, C.B k (act5 γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : Uniform2 G (Fin n)) (C' : LocalChartModel U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.baseForm = C.baseForm ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def ChartReindexingImplication : Prop := hPos13 → LocalizedChartExtension → ChartReindexing
def DefiningPrimeExistence : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) (f : archimedeanSum G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, IsDefiningPrime U P
def DefiningPrimeImplication : Prop := AlgebraicLocusFromLocalCharts → InverseFunctionTheorem2 → BinaryField → DefiningPrimeExistence
def FiniteChartCover2 : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (c₀ : PreservesUpper g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (ThetaCoordinateChange g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ HasEqualityFactorization g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def FiniteChartCoverImplication : Prop := unipotentGrowth → MixedShimura2.hBOne → isBoundedMeasurable2 → ThetaModerateGrowth → CompatibilityData → ThetaChartExistence → AdmissibleAlgebraExistence → ThetaTransformation → DetNonvanishing → InvariantDiscriminantExistence → ChartReindexing → DefiningPrimeExistence → FiniteChartCover2

end MixedShimura2.AnalyticUniformization
