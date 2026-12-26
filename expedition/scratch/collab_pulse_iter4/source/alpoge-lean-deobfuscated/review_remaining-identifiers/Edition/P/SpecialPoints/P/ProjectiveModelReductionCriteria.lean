/- Reading edition
Defines the basis, coordinate comparison, and coefficient field conditions used to reduce
projective models to principal congruence models with explicit bounds.
-/

import P.SpecialPoints.A.ArithmeticIntersectionBoundStatement
import P.SpecialPoints.H.HomogeneousFiberModelStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction
open PureShimura2 PureShimura2.Datum2 MvPolynomial ThetaEval
open Closure3 (natSmulCancels evalFamily4 IsAdmissible14 hasLocalProjectiveInverse hasAnalyticFiberTransitions ThetaCoordinateChange)
open HasLocalProductExpansion (AutomorphyHypothesis)

def IntegralBasisChange (D : Datum2) (Γ : Subgroup (IntGL D.n)) (w : ℕ) {m : ℕ} (η : Vec2 D.n ℝ → Fin m → ℂ) : Prop := ThetaCoordinateBounds.LinearIndependentCoords D η ∧
  (∀ i, (η · i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w (η · i)) ∧ ∀ φ ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def ExplicitAbc {n r' : ℕ} (L : LieLattice2 n) (J : Fin n → ℝ) (Θ : Fin r' → Frame2 L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → Frame2 L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), ProjectiveModel2 L J Θ Λ R ξ ∧ ImportedModel L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, productCoeff R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ hermitianDomain2 L J, ∀ x ∈ cone2 L J Θ {y}, (∀ P ∈ 𝒬, evalFamily4 P x = 0 ∨ evalFamily4 P x ∈ cone2 L J θ {y}) ∧ ∃ P ∈ 𝒬, evalFamily4 P x ≠ 0

def separatingBasisConstruction : Prop := ∀ (D : Datum2) M w d, ∀ Γ ≤ D.level2 M, 3 ∣ M → Γ.relIndex (D.level2 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, SubdataAndModularForms.coefficientSpace D Γ 1 w (f · i)) → ThetaCoordinateBounds.LinearIndependentCoords D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.level2 M, β ∉ Γ → f (act2 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ), ∃ o, ApproximableFamily D M w u Γ o ∧ IntegralBasisChange D Γ w (u · o)
def boundedFamilyEquationReplacement : Prop := ForAllLatticeBases fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ScaleAtLeast65536 b → D.n + r + j + N + m ≤ b → congruenceGeneration D M b →
  coeffBound2 b (· ∈ natSmulCancels D.X θ) → ApproximableFamily D M (k * j) u Γ o → IntegralBasisChange D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    productCoeff (A 20 b) Φ ∧ ApproximableFamily D M (k * j) u' Γ o' ∧ Corresponds Φ D u' θ j ∧ IntegralBasisChange D Γ (k * j) (u' · o')
def basisChartInverseConditions : Prop := ForAllLatticeBases fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → ApproximableFamily D M (k * j) u Γ o → IntegralBasisChange D Γ (k * j) (u · o) →
  ∀ c : FunctionalTranscendence.ThetaCoordinateChange D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ hasLocalProjectiveInverse c.Ω (fun v => u (c.pt v) o) ∧ hasAnalyticFiberTransitions c.Ω fun v => u (c.pt v) o
def linearThetaCoordinateComparison : Prop := ForAllLatticeBases fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.level2 M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  ScaleAtLeast65536 R → s + k * j ≤ R → IntegralBasisChange D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → ProjectiveModel2 D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ ThetaCoordinateChange D η θ' Θ 1 l a ∧ IsAdmissible14 D.X η (fun y => evalFamily4 a (η y)) ∧ coeffBound2 (A 9 R) (· ∈ natSmulCancels D.X fun y => evalFamily4 a (η y)) ∧
      IsAdmissible14 D.X (fun y => augmentedCoords 𝒯 1 (θ y) Fin.elim0) Θ
def scaledPairBoundFromFamilyEquation : Prop := ForAllLatticeBases fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, ScaleAtLeast65536 b → r + j + m ≤ b → coeffBound2 b (· ∈ natSmulCancels D.X θ) →
  productCoeff b Φ → ApproximableFamily D M (k * j) u Γ o → Corresponds Φ D u θ j → coeffBound2 (A 9 b) (scaledThetaPairs D.X (u · o) fun y => augmentedCoords 𝒯 1 (θ y) Fin.elim0)
def scaledPairBoundTransfer : Prop := ∀ (D : Datum2) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, ThetaCoordinateChange D (κ := κ) (r := r) η θ' Θ k l a →
  ScaleAtLeast65536 b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, productCoeff b (a m)) → coeffBound2 b (scaledThetaPairs D.X η Z) → coeffBound2 (A 9 b) (scaledThetaPairs D.X Θ Z)
def boundedProjectiveInversePolynomials : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, ScaleAtLeast65536 b →
  Fintype.card ι + Fintype.card κ ≤ b → coeffBound2 b (scaledThetaPairs X Θ Z) → IsAdmissible14 X Z Θ → ∀ x ∈ natSmulCancels X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, productCoeff (A 20 b) (P i)) ∧
    evalFamily4 P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, evalFamily4 P (s • Θ y) = t • Z y
def commonModelFieldGenerator : Prop := ∀ b, ScaleAtLeast65536 b → ∃ ξ, (∀ z : ℂ, flagWeightsSatisfy b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : LieLattice2 n) J r (θ : Fin r → Frame2 L J → ℂ) Γ ζ, ProjectiveModel2 L J θ Γ b ζ → ProjectiveModel2 L J θ Γ (A 9 b) ξ
def boundedPrincipalModelReduction : Prop := everyAtom fun L J M s => ∀ Γ, Index2 L J Γ s → ∀ r (Θ : Fin r → Frame2 L J → ℂ) ζ, ProjectiveModel2 L J Θ (Γ ⊓ level2 L J M) s ζ →
  ∃ R < ackermannBound2 s, s ≤ R ∧ ScaleAtLeast65536 R ∧ ExplicitAbc L J Θ (Γ ⊓ level2 L J M) M R
def principalModelReductionFromInputs : Prop := SeparatingFormsExist → AugmentedCoordinateModelBound → GramDeterminantAndGenerationBounds → ProjectiveModelOfCoordinates → separatingBasisConstruction → boundedFamilyEquationReplacement → basisChartInverseConditions → linearThetaCoordinateComparison → scaledPairBoundFromFamilyEquation → scaledPairBoundTransfer → boundedProjectiveInversePolynomials → commonModelFieldGenerator → ∀ F, ReductionInputs F → ThetaCoordinateBounds.BoundedFormProperty F → boundedPrincipalModelReduction
def ThetaTorsionAndClosedSubgroupBounds : Prop := EquationHeightBound → boundedPrincipalModelReduction → OrderedLevels → ArithmeticIntersectionBounds

end PureShimuraBounds2.ProjectiveModelReduction
