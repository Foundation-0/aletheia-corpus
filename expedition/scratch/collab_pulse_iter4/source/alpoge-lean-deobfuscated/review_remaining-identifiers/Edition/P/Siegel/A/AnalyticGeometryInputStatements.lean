/- Reading edition
States the analytic inputs used for uniformization, including matrix calculus, the Siegel
action and its complex structure, adjoint representations, Laplacian constancy,
Schwarz–Pick bounds, implicit functions, and covering properties of polynomial
complements.
-/

import Mathlib
import P.Siegel.S.SiegelUniformizationSetup
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def hNeg : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), matrixAnalyticOn 𝕜 f s → matrixAnalyticOn 𝕜 f' s →
    matrixAnalyticOn 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, hNoPrimeFactor 𝕜 (fun y => f y * f' y) x v = hNoPrimeFactor 𝕜 f x v * f' x + f x * hNoPrimeFactor 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), matrixAnalyticOn 𝕜 f s → ∀ v, matrixAnalyticOn 𝕜 (fun x => hNoPrimeFactor 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', hNoPrimeFactor 𝕜 (fun y => hNoPrimeFactor 𝕜 f y v) x v' = hNoPrimeFactor 𝕜 (fun y => hNoPrimeFactor 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), matrixAnalyticOn 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ matrixAnalyticOn 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → matrixAnalyticOn 𝕜 (fun x => (f x)⁻¹) s)
def MatrixInvDetDerivative : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), matrixAnalyticOn 𝕜 f {x} → (f x).det ≠ 0 →
    hNoPrimeFactor 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * hNoPrimeFactor 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * hNoPrimeFactor 𝕜 f x v).trace
def InverseDetDerivFromCalculus : Prop := hNeg → MatrixInvDetDerivative

def hOneLeJ : Prop := ∀ (g : ℕ), ∀ τ ∈ siegelProof g, isComplexStructureAt τ (evalSup τ) ∧ isPositiveComplexStructure (evalSup τ) ∧
  ∀ a : MatrixFamily g ℝ, a.map ofReal * fromRows τ (1 : CoordinateFamily g) = 0 → a = 0
def hLambdaBounds : Prop := ∀ (g : ℕ), (∀ τ ∈ siegelProof g, sym (upperTriangularCoords τ) = τ) ∧ (∀ v : Point3 g, upperTriangularCoords (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ heightSubmodule g, act5 1 v = v) ∧ ∀ (γ : SubFamily g), ∀ v ∈ heightSubmodule g, (den γ.1 (sym v)).det ≠ 0 ∧ act5 γ v ∈ heightSubmodule g ∧
    repMatrix ℂ γ * fromRows (sym v) (1 : CoordinateFamily g) = fromRows (sym (act5 γ v)) (1 : CoordinateFamily g) * den γ.1 (sym v) ∧
    ∀ γ' : SubFamily g, act5 (γ' * γ) v = act5 γ' (act5 γ v)
def ActionCocycleIdentities : Prop := ∀ (g : ℕ) (v : Point3 g), act5 1 v = v ∧ ∀ γ : SubFamily g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (act5 γ) v ∧ sym (act5 γ v) = act2 γ.1 (sym v) ∧
    repMatrix ℂ γ * fromRows (sym v) (1 : CoordinateFamily g) = fromRows (sym (act5 γ v)) (1 : CoordinateFamily g) * den γ.1 (sym v) ∧
    ∀ γ' : SubFamily g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (act5 γ v)) * den γ.1 (sym v) ∧
      act5 (γ' * γ) v = act5 γ' (act5 γ v)
def ActionCocycleFromCalculus : Prop := hNeg → ActionCocycleIdentities
def hJCube : Prop := ∀ (g : ℕ), IsOpen (heightSubmodule g) ∧ matrixAnalyticOn ℝ (imagPartMatrix (g := g)) (heightSubmodule g) ∧
  ∀ γ : SubFamily g, AnalyticOnNhd ℂ (act5 γ) (heightSubmodule g) ∧ ∀ v ∈ heightSubmodule g, imagPartMatrix (act5 γ v) = conjAction3 ℝ γ (imagPartMatrix v)
def SiegelAnalyticityFromInputs : Prop := hNeg → hOneLeJ → hLambdaBounds → hJCube
def hMeetDist : Prop := ∀ (g : ℕ), ∀ v ∈ heightSubmodule g, ∀ w : Point3 g,
  hNoPrimeFactor ℝ imagPartMatrix v (I • w) = -(imagPartMatrix v * hNoPrimeFactor ℝ imagPartMatrix v w) ∧ hNoPrimeFactor ℝ imagPartMatrix v w ∈ pp (imagPartMatrix v)
def ComplexStructureDerivFromInputs : Prop := hNeg → hOneLeJ → hJCube → hMeetDist
def AdjointRepresentationExists : Prop := ∀ (g : ℕ), ∃ R : EquivariantPositiveMetric g (hNLeMul3 g × hNLeMul3 g),
  (∀ γ (b : MatrixFamily g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : MatrixFamily g ℝ, R.rep2 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def AdjointRepresentationFromInputs : Prop := hNeg → hOneLeJ → hLambdaBounds → hJCube → hMeetDist → AdjointRepresentationExists
def BlockDiagonalRepresentation : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : EquivariantPositiveMetric g p), ∃ R' : EquivariantPositiveMetric g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.rep2 a = blockDiagonal fun _ => R.rep2 a

def projectionMatrix {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def logGramDet {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def ProjectionTraceNonneg : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (projectionMatrix H B * A * (1 - projectionMatrix H B) * A).trace ∧
    ((projectionMatrix H B * A * (1 - projectionMatrix H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def AdjointPairs : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), matrixAnalyticOn ℝ H {u0} → matrixAnalyticOn ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, hNoPrimeFactor ℝ H u w = H u * hNoPrimeFactor ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ laplacian2 (fun u => logGramDet (H u) B) u0 ∧
    (laplacian2 (fun u => logGramDet (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, hNoPrimeFactor ℝ K u0 1 * B = B * C)
def prime_ideal_trdeg_properties : Prop := hNeg → MatrixInvDetDerivative → ProjectionTraceNonneg → AdjointPairs
def LaplacianBasicFacts : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → laplacian2 f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    laplacian2 (fun z => f z + c * f' z) u = laplacian2 f u + c * laplacian2 f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ laplacian2 (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < laplacian2 (fun t => (‖t - a‖ ^ 2)⁻¹) u
def OperatorAnticommutators : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ laplacian2 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def ConstancyFromLaplacianFacts : Prop := LaplacianBasicFacts → OperatorAnticommutators
def SchwarzPickUpperHalfPlane : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalf → Set.MapsTo f upperHalf upperHalf → ∀ u ∈ upperHalf,
  (f I).im / ackermannBound2 u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ ackermannBound2 u * (f I).im
def ProductExpansionNormBounds : Prop := ∀ (g : ℕ), ∀ v0 ∈ heightSubmodule g, ∃ C : ℝ, ∀ β : ℂ → Point3 g, AnalyticOnNhd ℂ β upperHalf →
  Set.MapsTo β upperHalf (heightSubmodule g) → β I = v0 → ∀ u ∈ upperHalf, ∀ i j, |imagPartMatrix (β u) i j| ≤ C * ackermannBound2 u ^ 3
def ImagBoundFromSchwarzPick : Prop := SchwarzPickUpperHalfPlane → ProductExpansionNormBounds

def ArithmeticComputability : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (w0 : d → ℂ) (hyPos : ℂ),
  polyEvalAt P w0 hyPos = 0 → polyEvalAt (Polynomial.derivative P) w0 hyPos ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y w0 ∧
    y w0 = hyPos ∧ (∀ᶠ w in 𝓝 w0, polyEvalAt P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (w0, hyPos), polyEvalAt P q.1 q.2 = 0 → q.2 = y q.1
def InverseFunctionTheorem2 : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def PointMapInjective : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ) (q0 : StepFiber g e), MatchedBasic U Q w0 q0 → ∃ σ : (d → ℂ) → StepFiber g e,
    AnalyticAt ℂ σ w0 ∧ σ w0 = q0 ∧ ∀ᶠ p in 𝓝 (w0, q0), MatchedBasic U Q p.1 p.2 → p.2 = σ p.1
def LocalSolutionFromImplicit : Prop := ArithmeticComputability → InverseFunctionTheorem2 → PointMapInjective
def CompactFundamentalSet : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ K : Set (StepFiber g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w0, ∀ q, MatchedBasic U Q w q → ∃ γ ∈ U.Γ, actFiber γ q ∈ K
def FiniteLocalSectionCover : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → StepFiber g e) × Set (StepFiber g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w0 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w0 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, MatchedBasic U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w0 r, ∀ q, MatchedBasic U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, actFiber γ q ∈ b.2
def SectionCoverFromInputs : Prop := PointMapInjective → CompactFundamentalSet → FiniteLocalSectionCover
def PointMorphisms : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Uniform2 g m)
  (Q : DefiningMatrices d (m ⊕ e)), IsEquivariantSheetCover Q.h (exists_two_coordinate_family U Q) U.Γ
def SolutionCoverFromInputs : Prop := ActionCocycleIdentities → PointMapInjective → FiniteLocalSectionCover → PointMorphisms
def PolynomialComplementConnected : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def LevelFourPeriodicVectorsFixed : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ p ∈ S,
    ∃ hNonzero8 ≤ Γ, IsEquivariantSheetCover h (connectedComponentIn S p) hNonzero8
def ComponentCoverFromAction : Prop := ActionCocycleIdentities → LevelFourPeriodicVectorsFixed
def recursive_bound_spec : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def CoverSurjectiveFromConnected : Prop := PolynomialComplementConnected → recursive_bound_spec
def IdentityPrincipleOnCover : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ F : ParameterFiberPair g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def IdentityPrincipleFromAction : Prop := ActionCocycleIdentities → IdentityPrincipleOnCover
def CoverIsCoveringMap : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def CoveringMapFromAction : Prop := ActionCocycleIdentities → CoverIsCoveringMap
def AnalyticLiftingUpperHalfPlane : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upperHalf →
    (∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ upperHalf, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β upperHalf ∧ β u0 = q ∧ ∀ u ∈ upperHalf, (f u, β u) ∈ S
def LiftingFromCoveringMap : Prop := ActionCocycleIdentities → CoverIsCoveringMap → AnalyticLiftingUpperHalfPlane
end Siegel2.AnalyticUniformization
