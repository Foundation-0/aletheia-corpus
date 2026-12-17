/- Reading edition
Introduces admissible mixed families, coordinate models and minimal Lie data for
monodromy, and states existence, minimality, germ propagation, compatibility and
evaluation results together with their reductions from analytic inputs.
-/

import Mathlib
import P.MixedShimura.H.HeisenbergCocycleReductionStatements
import P.Siegel.L.LieDomainGaloisTransportCriteria
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure AdmissibleMixedFamily (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + r) d e)) (Γ : Subgroup (SubFamily (g + r))) : Prop where
  cast_val_of_dvd : IsEquivariantSheetCover h S Γ
  conn : IsConnected S
  hFixes : ∀ γ ∈ Γ, FixesLowVectors γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ siegelBlockMatrices g r
  tagCoordMap : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ upperHalf, ∀ i j, |(hSignSq (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def IsCoordinateModel {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair (g + r) d e)} {Γ : Subgroup (SubFamily (g + r))} (X : MixedPeriodModel h S Γ g r) : Prop :=
  (∀ x, X.pr x = upperTriangularCoords (tau2 (sym x)) ∧ X.v x = lowerUnit (sym x) ∧ X.s₁ x = (hSignSq (sym x)).map re ∧ X.s₂ x = (hSignSq (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = castBlock γ.1.1 ∧ intToRat γ.1.1 = jacobiBlockMatrix (repMatrix ℚ (X.π γ)) (X.b γ) (X.c γ)
def SequenceQuotientData (Γ : Subgroup (SubFamily (g + r))) (A : MatrixFamily (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsParabolicInfinitesimal Y → A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)
structure MinimalLieData (B : Set (CoordinateFamily (g + r))) (Γ : Subgroup (SubFamily (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  left_combined_of_linear_input : ∀ T ∈ B, MixedShimura2.TorsionMatrixCompatibility 𝔩 T ∧ B ⊆ MixedShimura2.lieLocus 𝔩 T ∧ IsMinimalLie 𝔫 (tau2 T) ∧ ∀ T' ∈ B, tau2 T' ∈ Siegel2.lieLocus 𝔫 (tau2 T)
  span : ∀ A ∈ 𝔩, SequenceQuotientData Γ A
  shape : ∃ (v₀ : IsPowerProductForm g r ℚ) (s₀ : ReducedFourVertexData r ℚ) (B₁ : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r), s₀.IsSymm ∧ IsSplitGadget 𝔫 B₁ L ∧
    HasBoundedDuplicationModel (jacobiBlockMatrix 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  exists_pth_power_decomp : ∀ a ∈ 𝔫, a ∈ minimalBreakpoints (𝔫 : Set (MatrixFamily g ℚ))
  exists_stabilize_of_monotone : ∀ γ ∈ Γ, FixesLowVectors γ ∧ (∀ T ∈ B, act2 γ.1 T ∈ B) ∧ HasBoundedDuplicationModel (intToRat (castBlock γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, hcLe2 (tau2 T') - hcLe2 (tau2 T) ∈ project2 𝔪) → 𝔫 ≤ 𝔪
def IsModularEqualityLocus {G : ℕ} (Γ : Subgroup (SubFamily G)) (𝒵 : Set (MatrixFamily G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (hNLeMul3 G × hNLeMul3 G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * repMatrix ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : MatrixFamily G ℂ) x.1 x.2) Φ
def IsLocallyConstantAlongKernel {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, isAlgebraicFunction D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, hNoPrimeFactor ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def IsTrivialOn (γ : MatrixFamily g ℂ) (𝔫 : Lie g) : Prop := (∀ z : MatrixFamily g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * MixedShimura2.toC z = MixedShimura2.toC z * γ) ∧
  ∀ a ∈ MixedShimura2.degreeBlock 𝔫, γ * a * γ⁻¹ ∈ MixedShimura2.degreeBlock 𝔫
def IsCompatibleSymplectic (𝔫 : Lie g) (c : MatrixFamily (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ IsTrivialOn (castBlock c) 𝔫
def Upper (𝔫 : Lie g) (A : MatrixFamily (g + r) ℂ) : Prop := ∃ a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 0 a v S ∧
  (∀ z : MatrixFamily g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * MixedShimura2.toC z = MixedShimura2.toC z * a) ∧ ∀ b ∈ MixedShimura2.degreeBlock 𝔫, a * b - b * a ∈ MixedShimura2.degreeBlock 𝔫
end

def GrowthDataFromUniform : Prop := ∀ (g r : ℕ) (x : Point3 (g + r)), sym x ∈ siegelBlockMatrices g r → AnalyticAt ℂ (fun y => upperTriangularCoords (tau2 (sym y))) x ∧
  matrixAnalyticOn ℝ (fun y => lowerUnit (sym y)) {x} ∧ matrixAnalyticOn ℝ (fun y => (hSignSq (sym y)).map re) {x} ∧ matrixAnalyticOn ℝ (fun y => (hSignSq (sym y)).map im) {x} ∧
  ∀ z, hNoPrimeFactor ℝ (fun y => lowerUnit (sym y)) x (I • z) = -(hcLe2 (tau2 (sym x)) * hNoPrimeFactor ℝ (fun y => lowerUnit (sym y)) x z) ∧
    hNoPrimeFactor ℝ (fun y => (hSignSq (sym y)).map im) x (I • z) = hNoPrimeFactor ℝ (fun y => (hSignSq (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • scaledBoxBudget (lowerUnit (sym x)) (hNoPrimeFactor ℝ (fun y => lowerUnit (sym y)) x z)
def CoordinateAnalyticityFromInputs : Prop := hNeg → MatrixInvDetDerivative → GrowthDataFromUniform
def ThetaSubgroupExists : Prop := ∀ (g r : ℕ), ∀ T ∈ siegelProof (g + r),
  hodgeTracePairing (extendModuli (tau2 T)) (lowerUnit T) (lowerUnit T) ≤ -((hcLe2 T).toBlocks₁₂).trace
def CoordinateModelExists : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + r) d e)) Γ,
  AdmissibleMixedFamily h S Γ → ∃ X : MixedPeriodModel h S Γ g r, IsCoordinateModel X
def CoordinateModelFromInputs : Prop := GramDeterminantBounds → JacobiGroupLiftStatement → MixedCoordinateStatement → ActionCocycleIdentities → LiftGrowthBound → GrowthDataFromUniform → ThetaSubgroupExists → CoordinateModelExists
def MinimalLieDataExists : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + r) d e)) Γ,
  AdmissibleMixedFamily h S Γ → ∃ 𝔩 𝔫, MinimalLieData ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def MinimalLieDataFromInputs : Prop := GramDeterminantBounds → LieDomainTransportByIsomorphism → LieBlockAlgebraStatement → JacobiGroupLiftStatement → MixedCoordinateStatement → ComplexStructureEquivariance → ConjugationTransportStatement → UnipotentDecompositionStatement → ActionCocycleIdentities → CanonicalHeightBoundForInducedHom → MinimalLieSubalgebraCriterion → ApproximationRationality → MonodromyNormalizesLieAlgebra → CoordinateModelExists → hWLe3 → hPowDiv2 →
  ModPSpanWitness → MinimalLieDataExists
def MinimalLieAlgebraLeast : Prop := ∀ (g r : ℕ) (B : Set (CoordinateFamily (g + r))) Γ 𝔩 𝔫, MinimalLieData B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ liePrime, B ⊆ MixedShimura2.lieLocus liePrime T → 𝔩 ≤ liePrime
def MinimalityFromInputs2 : Prop := GramDeterminantBounds → hCoordBounds → LieDomainTransportByIsomorphism → LieBlockAlgebraStatement → JacobiGroupLiftStatement → ComplexStructureEquivariance → ConjugationTransportStatement → UnipotentDecompositionStatement → MinimalLieAlgebraLeast
def GermExistenceStatement : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : CoordinateFamily (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + r) d e)) Γ, AdmissibleMixedFamily h S Γ →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ MixedShimura2.lieLocus 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ MixedShimura2.lieLocus 𝔩 T) ∧
  ∀ (α : ℂ → Point3 (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ siegelBlockMatrices g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ MixedShimura2.lieLocus 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ MixedShimura2.lieLocus 𝔩 T
def GermPropagationFromInputs : Prop := hJCube → IdentityPrincipleOnCover → ComplexStructureEquivariance → GrowthDataFromUniform → GermExistenceStatement
def GaloisEquivarianceOfCharpoly : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → Point3 (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ MixedShimura2.lieLocus 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ lieTangentSubspace 𝔩 (sym (α 0))
def TangentInLieFromInputs : Prop := hJCube → ComplexStructureEquivariance → GrowthDataFromUniform → GaloisEquivarianceOfCharpoly
def CommutationCriterion : Prop := ∀ (g r : ℕ) (B : Set (CoordinateFamily (g + r))) Γ 𝔩 𝔫, MinimalLieData B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  CongruentMod 4 (castBlock γ.1) 1 ∨ CongruentMod 4 (castBlock γ.1) (-1) → IsTrivialOn (castBlock (repMatrix ℂ γ)) 𝔫
def CongruenceCompatibilityFromInputs : Prop := GramDeterminantBounds → SubvarietyBasicProperties → LieDomainTransportByIsomorphism → Siegel2.hTwoLeC → JacobiGroupLiftStatement → MixedCoordinateStatement → CommutationCriterion
def ConstantParametersFromGrowth : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d (hNLeMul3 G × hNLeMul3 G))) Γ
  (baseForm : Point3 G → MatrixFamily G ℂ) (s : (d → ℂ) → Point3 G) (hgZero2 : (d → ℂ) → MatrixFamily G ℂ) (a : d → ℂ), IsEquivariantSheetCover h S Γ → IsPreconnected S →
    (∀ p ∈ S, matrixAnalyticOn ℂ baseForm {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ baseForm (act5 γ p.2.1) = ε • (repMatrix ℂ γ * baseForm p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, ExpGrowthBounded (fun u => baseForm (β u).2.1 i j) ∧ ExpGrowthBounded fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → matrixAnalyticOn ℂ hgZero2 {a} → hgZero2 a = baseForm (s a) → (hgZero2 a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : hNLeMul3 G × hNLeMul3 G => hgZero2 w x.1 x.2) ∈ S) → IsLocallyConstantAlongKernel (fun w => hgZero2 w * (baseForm (s w))⁻¹) a →
    IsModularEqualityLocus Γ ((fun p : ParameterFiberPair G d (hNLeMul3 G × hNLeMul3 G) => ((of fun i j => p.2.2 (i, j)) * (baseForm p.2.1).adjugate, (baseForm p.2.1).det)) '' S)
def ConstantParametersFromInputs : Prop := hNeg → hPos13 → IdentityPrincipleOnCover → InvariantFunctionDescends → ConstantParametersFromGrowth
def CompatibleFromConstantParams : Prop := ∀ (g r : ℕ) (Γ : Subgroup (SubFamily (g + r))) 𝒵 (𝔫 : Lie g) τ, IsModularEqualityLocus Γ 𝒵 → Siegel2.TorsionMatrixCompatibility 𝔫 τ →
  (∀ γ ∈ Γ, FixesLowVectors γ ∧ IsTrivialOn (castBlock (repMatrix ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → IsCompatibleSymplectic 𝔫 (z.2⁻¹ • z.1)
def CompatibleSymplecticFromInputs : Prop := hCoordBounds → SpecialLieStructure → JacobiGroupLiftStatement → CompatibleFromConstantParams
def LogDerivativesAreUpper : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → MatrixFamily (g + r) ℂ) a,
  matrixAnalyticOn ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, IsCompatibleSymplectic 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a), Upper 𝔫 A
def LogDerivativeUpperFromInputs : Prop := hNeg → MatrixInvDetDerivative → LieBlockAlgebraStatement → LogDerivativesAreUpper
def BoundedSymplecticDiagonalization : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (IsPowerProductForm g r ℂ)) (x : IsPowerProductForm g r ℂ), Siegel2.TorsionMatrixCompatibility 𝔫 τ →
  (∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ MixedShimura2.degreeBlock 𝔫, a * y = 0
def InvariantCenterReduction : Prop := coefficientNorm2 → SpecialLieStructure → BoundedSymplecticDiagonalization
def CommutingPartExists : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : MatrixFamily g ℂ), Siegel2.TorsionMatrixCompatibility 𝔫 τ → IsInfinitesimallySymplectic a →
  (∀ z : MatrixFamily g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * MixedShimura2.toC z = MixedShimura2.toC z * a) → (∀ b ∈ MixedShimura2.degreeBlock 𝔫, a * b - b * a ∈ MixedShimura2.degreeBlock 𝔫) →
    ∃ ζ, a - ζ ∈ MixedShimura2.degreeBlock 𝔫 ∧ IsInfinitesimallySymplectic ζ ∧ ζ * local_rules (hcLe2 τ) = local_rules (hcLe2 τ) * ζ ∧ (∀ b ∈ MixedShimura2.degreeBlock 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ MixedShimura2.degreeBlock 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ MixedShimura2.degreeBlock 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def CommutingPartFromInputs : Prop := hCoordBounds → SpecialLieStructure → CommutingPartExists
def QualitativeReduction : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) (T : CoordinateFamily (g + r))
  (H : Submodule ℂ (MatrixFamily (g + r) ℂ)), IsSplitGadget 𝔫 B L → MixedShimura2.TorsionMatrixCompatibility (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ minimalBreakpoints (𝔫 : Set (MatrixFamily g ℚ))) →
    isLieSubalgebra H → (∀ A ∈ H, Upper 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (MatrixFamily (g + r) ℂ)) t a v S, IsInfinitesimallySymplectic a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * toSubmodule2 t a v S - toSubmodule2 t a v S * x ∈ V) →
      MixedShimura2.toC A * toSubmodule2 t a v S - toSubmodule2 t a v S * MixedShimura2.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (MixedShimura2.toC A) = ev T x
def EvaluationMatchFromInputs : Prop := LieBlockAlgebraStatement → ComplexStructureEquivariance → UnipotentDecompositionStatement → BoundedSymplecticDiagonalization → CommutingPartExists → QualitativeReduction
def uniformFromCore : Prop := ∀ (g r : ℕ) (B : Set (CoordinateFamily (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (MatrixFamily (g + r) ℂ)), MinimalLieData B Γ 𝔩 𝔫 →
  isLieSubalgebra H → (∀ γ ∈ Γ, isInertConjugate H (conjAction3 ℂ γ)) → (∀ A ∈ H, Upper 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (MixedShimura2.toC A) = ev T x
def UniformEvaluationFromInputs : Prop := LieBlockAlgebraStatement → JacobiGroupLiftStatement → ComplexStructureEquivariance → ConjugationTransportStatement → QualitativeReduction → uniformFromCore

end MixedShimura2.AnalyticUniformization
