/- Reading edition
States logarithmic-derivative identities, local frames, span constancy via linear ODE
uniqueness, monodromy membership and rank estimates, then combines these inputs to prove
the analytic arc Lie algebra bound.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def importedConstantZero : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def normSeminormProps : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → matrixAnalyticOn ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, matrixAnalyticOn ℂ (logDeriv2 c i) D) ∧
    (∀ w ∈ D, ∀ i j, hNoPrimeFactor ℂ (logDeriv2 c j) w (Pi.single i 1) - hNoPrimeFactor ℂ (logDeriv2 c i) w (Pi.single j 1) =
      logDeriv2 c i w * logDeriv2 c j w - logDeriv2 c j w * logDeriv2 c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      hNoPrimeFactor ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • logDeriv2 c i (a u)) * c (a u)
def logDerivPropsFromCalculus : Prop := hNeg → MatrixInvDetDerivative → normSeminormProps
def normSubmultiplicative : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), GenericArcInDomain a Δ D → (∀ i, matrixAnalyticOn ℂ (ω i) D) → (∀ i p q, isAlgebraicFunction D fun w => ω i w p q) →
    ∃ hLeMul3 ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a hLeMul3)) ∧
      ∀ᶠ w in 𝓝 (a hLeMul3), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def localFrameFromInputs : Prop := hNeg → hPos13 → hNPos4 → normSubmultiplicative
def normMonotone : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (hLeMul3 : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a hLeMul3 →
    (∀ i, matrixAnalyticOn ℂ (ω i) {a hLeMul3}) → (∀ i k, AnalyticAt ℂ (μ i k) (a hLeMul3)) →
    (∀ᶠ w in 𝓝 (a hLeMul3), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 hLeMul3, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (hNoPrimeFactor ℂ (ω j) (a u) (Pi.single i 1) - hNoPrimeFactor ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 hLeMul3, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a hLeMul3))
def spanConstancyFromODE : Prop := importedConstantZero → normMonotone
def hBOne : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), GenericArcInDomain a Δ D → matrixAnalyticOn ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, isAlgebraicFunction D fun w => logDeriv2 c i w p q) →
    ∃ hLeMul3 ∈ Δ, ∑ i, deriv (fun t => a t i) hLeMul3 • logDeriv2 c i (a hLeMul3) = 0 ∧
      isLieSubalgebra (Submodule.span ℂ (Set.range fun i => logDeriv2 c i (a hLeMul3))) ∧
      ∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i (a hLeMul3))
def logDerivLieAlgebraFromInputs : Prop := hPos13 → hNPos4 → normSeminormProps → normSubmultiplicative → normMonotone → hBOne
def hMonoParams : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    matrixAnalyticOn ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ 𝔥) →
    (∃ hWidthBound ∈ D, c hWidthBound = 1) → ∀ w ∈ D, c w ∈ HeightAtMost2 𝔥
def monodromyMembershipFromInputs : Prop := hNeg → MatrixInvDetDerivative → importedConstantZero → normSeminormProps → hMonoParams
def truncationTailBound : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (hgZero2 : (d → ℂ) → MatrixFamily g ℂ) (σ : (d → ℂ) → Point3 g) (w z : d → ℂ),
  matrixAnalyticOn ℂ hgZero2 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (hgZero2 y).toBlocks₁₂ = sym (σ y) * (hgZero2 y).toBlocks₂₂) →
    (hgZero2 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (hNoPrimeFactor ℂ hgZero2 w z * (hgZero2 w)⁻¹) = 0
def FlagDerivativeVanishingFromInputs : Prop := hNeg → truncationTailBound
def normSliceDecomposition : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : CoordinateFamily g) (ω : d1 ⊕ d2 → MatrixFamily g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (CoordinateFamily g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def HeightSizeComparisons : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1)
  (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g))) (Γ : Subgroup (SubFamily g)) (𝔥 : Submodule ℂ (MatrixFamily g ℂ))
  (s : (d → ℂ) → Point3 g) (hgZero2 : (d → ℂ) → MatrixFamily g ℂ) (w0 : d → ℂ), IsEquivariantSheetCover h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w0 → matrixAnalyticOn ℂ hgZero2 {w0} → hgZero2 w0 = C.G (s w0) →
    (∀ᶠ w in 𝓝 w0, (w, s w, fun e : hNLeMul3 g × hNLeMul3 g => hgZero2 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ hgZero2 w * (C.G (s w))⁻¹ ∈ HeightAtMost2 𝔥) →
    ∀ γ ∈ Γ, isInertConjugate 𝔥 (conjAction3 ℂ γ)
def CoverInertConjugateImplication : Prop := hNeg → IdentityPrincipleOnCover → HeightSizeComparisons
def hMulLe17 : Prop := ∀ (g : ℕ) (Γ : Subgroup (SubFamily g)) (𝔥 : Submodule ℂ (MatrixFamily g ℂ)) (N : Set (MatrixFamily g ℚ)), isLieSubalgebra 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ norm2 𝔥, conjAction3 ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, isCommutatorInGammaSpan ℂ Γ a) →
    ∀ z ∈ minimalBreakpoints (realSpan2 N : Set (MatrixFamily g ℝ)), z.map ofReal ∈ 𝔥
def hBetaLe5 : Prop := ∀ (g : ℕ) (α : ℂ → Point3 g) (Δ : Set ℂ) (L : Submodule ℝ (MatrixFamily g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (heightSubmodule g) → ∀ hLeMul3 ∈ Δ, IsCommutatorStable (imagPartMatrix (α hLeMul3)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 hLeMul3, imagPartMatrix (α u) - imagPartMatrix (α hLeMul3) ∈ L) →
    ∀ u ∈ Δ, IsCommutatorStable (imagPartMatrix (α u)) L ∧ imagPartMatrix (α u) - imagPartMatrix (α hLeMul3) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (imagPartMatrix (α u))) = Module.finrank ℝ ↥(L ⊓ pp (imagPartMatrix (α hLeMul3)))
def CommutatorStabilityPropagationFromInputs : Prop := hOneLeJ → hJCube → ConstantFinrankOnConnected → hBetaLe5
def uniformLevelBound : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    FrameReduction C α ρ a → ∀ X : GaussianRayAgreement C α ρ a, ∃ hLeMul3 ∈ X.Δ, ∃ (S : Set (ParameterFiberPair g (d1 ⊕ d2) (hNLeMul3 g × hNLeMul3 g)))
      (Γ : Subgroup (SubFamily g)) (𝔥 : Submodule ℂ (MatrixFamily g ℂ)) (E : Submodule ℂ (CoordinateFamily g)),
      Γ ≤ U.Γ ∧ IsEquivariantSheetCover X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : hNLeMul3 g × hNLeMul3 g => X.hgZero2 w e.1 e.2) ∈ S ∧ ∀ j, logDeriv2 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => logDeriv2 X.c i (a hLeMul3)) ∧ isLieSubalgebra 𝔥 ∧ (∀ γ ∈ Γ, isInertConjugate 𝔥 (conjAction3 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α hLeMul3)) b ∈ E
def levelBoundFromInputs : Prop := PointMorphisms → LevelFourPeriodicVectorsFixed → SectionDataProperties → BlockDerivativeFormula → hBOne → hMonoParams → truncationTailBound → normSliceDecomposition → HeightSizeComparisons → uniformLevelBound
def ValuationMatrixBounds : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ heightSubmodule g → FrameReduction C α ρ a → GaussianRayAgreement C α ρ a →
    ∃ hLeMul3 ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (MatrixFamily g ℚ), (∀ b ∈ 𝔫, IsSymplecticLieSubalgebra b) ∧
      IsCommutatorStable (imagPartMatrix (α hLeMul3)) (realSpan2 (𝔫 : Set (MatrixFamily g ℚ))) ∧
      (∀ᶠ u in 𝓝 hLeMul3, imagPartMatrix (α u) - imagPartMatrix (α hLeMul3) ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ))) ∧
      Module.finrank ℝ ↥(realSpan2 (𝔫 : Set (MatrixFamily g ℚ)) ⊓ pp (imagPartMatrix (α hLeMul3))) + 2 ≤ 2 * Fintype.card d1
def bounded_projection_tensor_assembly : Prop := hOneLeJ → uniformLevelBound → CanonicalHeightBoundForInducedHom → RationalLieSubalgebraExists → RealSpanLieClosure → hHost → FinrankComplexImageBound → hMulLe17 → ValuationMatrixBounds
def arcLieBoundAssembly : Prop := RealSpanLieClosure → NormalizedEvaluationBound → ImplicitDataFromFrame → SectionDataFromImplicit → hBetaLe5 → ValuationMatrixBounds → analyticArcLieAlgebraBound

theorem analytic_arc_lie_bound_of_inputs (mon : CanonicalHeightBoundForInducedHom) (u1 : hNeg) (hLeMul3 : InverseDetDerivFromCalculus) (hFirstCond : hOneLeJ) (hSum8 : hLambdaBounds) (action_identities_hold : ActionCocycleFromCalculus) (hStep53 : SiegelAnalyticityFromInputs) (c0 : ArithmeticComputability) (hUniformizationInput : InverseFunctionTheorem2)
    (hAuxResult : LocalSolutionFromImplicit) (hEntropyLe3 : CompactFundamentalSet) (hEntropyAux : SectionCoverFromInputs) (c1 : SolutionCoverFromInputs) (hAnalyticInput2 : ComponentCoverFromAction) (hModelInput : IdentityPrincipleFromAction) (hRigidity : RationalLieSubalgebraExists) (routingDepth : RealSpanLieClosure)
    (a3 : hHost) (hDerivationInput : ConstantFinrankOnConnected) (hDescentInput : FinrankBoundFromInputs) (n0 : hPos13) (n1 : hNPos4) (hInputA2 : relationFromInverseFunction) (hRayInput : algebraicityFromClosure) (hUniformization2 : existsTranscendenceBasis)
    (hAnalyticInput3 : existsSeparableSystem) (hPeriod2 : derivativeAlgebraicityFromInputs) (hPeriod3 : EvaluationBoundFromTransfer) (hAnalyticComparison : ImplicitDataFromInputs) (hComparisonAux3 : SectionDataFromInputs) (hSmallInput : SectionDataPropertiesFromInputs) (hSmall : TransitionMatrixFromInputs) (exists_injective_family_of_distinct_fibers : importedConstantZero)
    (hUniform4 : logDerivPropsFromCalculus) (hPeriodic3 : localFrameFromInputs) (hMonodromy : spanConstancyFromODE) (b1 : logDerivLieAlgebraFromInputs) (b2 : monodromyMembershipFromInputs) (hFrame11 : FlagDerivativeVanishingFromInputs) (hFrameBound2 : normSliceDecomposition)
    (t1 : CoverInertConjugateImplication) (t2 : hMulLe17) (hEstimate13 : CommutatorStabilityPropagationFromInputs) (core : levelBoundFromInputs) (zilber_pink_of_orthogonal_to_both : bounded_projection_tensor_assembly) (analytic_arc_lie_bound : arcLieBoundAssembly) : analyticArcLieAlgebraBound :=
  have hCubicApp := hStep53 u1 hFirstCond hSum8
  have a' := hAuxResult c0 hUniformizationInput
  have hUnif := hInputA2 hUniformizationInput
  have nb := hRayInput n0
  have hAnApp := hPeriod2 n0 hAnalyticInput3
  have hMain := hUniform4 u1 (hLeMul3 u1)
  analytic_arc_lie_bound routingDepth (hPeriod3 n1 hUnif nb hUniformization2) (hAnalyticComparison c0 n1 hAnalyticInput3) (hComparisonAux3 u1 hUniformizationInput) (hEstimate13 hFirstCond hCubicApp hDerivationInput)
    (zilber_pink_of_orthogonal_to_both hFirstCond (core (c1 (action_identities_hold u1) a' (hEntropyAux a' hEntropyLe3)) (hAnalyticInput2 (action_identities_hold u1)) (hSmallInput n0 n1 hUnif nb hAnApp)
      (hSmall u1 (hLeMul3 u1) n0 hUnif nb hAnApp) (b1 n0 n1 hMain (hPeriodic3 u1 n0 n1) (hMonodromy exists_injective_family_of_distinct_fibers)) (b2 u1 (hLeMul3 u1) exists_injective_family_of_distinct_fibers hMain) (hFrame11 u1) hFrameBound2
      (t1 u1 (hModelInput (action_identities_hold u1)))) mon hRigidity routingDepth a3 (hDescentInput hFirstCond) t2)
end Siegel2.AnalyticUniformization
