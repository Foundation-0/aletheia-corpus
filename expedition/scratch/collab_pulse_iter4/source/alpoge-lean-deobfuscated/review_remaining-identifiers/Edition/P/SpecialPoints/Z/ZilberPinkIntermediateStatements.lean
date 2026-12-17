/- Reading edition
Defines the intermediate propositions for the height bound argument, including auxiliary
analytic functions, degree and denominator bounds for integral relations, derivative
closures, Wronskian estimates and level data for theta coordinates.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.PureShimura.W.WronskianIterationAndValuations
import P.SpecialSubvarieties.T.TangentSpaceHeightStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix MvPolynomial Filter Topology Metric
open Siegel2.F (AlgNumbers definingIdealOver embed2)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion Indep)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def HasBoundedSimpleRootRelation (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, HasPermutationExpansion Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def FrameReduction : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, HasBoundedSimpleRootRelation R (η ∘ I) (η j)
def MonicRelationForRatio (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ combinedVector η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def HasAuxiliaryAnalyticFunction [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (smallCols s → κ → ℂ) → smallCols s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, coefficientSpace η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → DerivBounded A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, coefficientSpace η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def ForAllFrameReductions (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), ScaleAtLeast65536 R → Fintype.card κ ≤ R → FrameReduction R η I → P η I R

def PeriodCoordinatesSatisfyDomain : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), ScaleAtLeast65536 R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), FrameReduction (A 1 (f^[i] R)) η I ∧ x ∈ combinedVector η ∧ Indep (x ∘ I) (f^[i + 1] R)
def PolynomialBezoutPreparation : Prop := ForAllFrameReductions fun η I R => ∀ z : ℂ, firstRadius ℂ R η z → HasBoundedSimpleRootRelation (A 5 R) (η ∘ I) z
def FrameProjectionLifting : Prop := ForAllFrameReductions fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ combinedVector (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ combinedVector η, y ∘ π = x
def ClassificationStatement : Prop := ForAllFrameReductions fun η I R => ∀ x ∈ combinedVector η, Indep (x ∘ I) (A 9 R) → Eqv complexEquality R () x () η
def BoundedPolynomialForIntegrality : Prop := ForAllFrameReductions fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ AlgNumbers, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def IdealGeneratedByBoundedPolys : Prop := ForAllFrameReductions fun η _ R => definingIdealOver AlgNumbers η = Ideal.span {f ∈ definingIdealOver AlgNumbers η | productCoeff (A 11 R) f}

def rationalGrowth : Prop := ForAllFrameReductions fun η _ R => ∀ a b (C : ℝ), b ∉ definingIdealOver AlgNumbers η →
  (∀ y ∈ combinedVector η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ definingIdealOver AlgNumbers η ∧ a * b' - a' * b ∈ definingIdealOver AlgNumbers η
def MonicRelationDegreeBound2 : Prop := ForAllFrameReductions fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → MonicRelationForRatio η a b S Q →
  ∃ Q', MonicRelationForRatio η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def UniformIntegralityDenominator : Prop := ForAllFrameReductions fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ definingIdealOver AlgNumbers η →
  (∀ t, productCoeff R (g t) ∧ ∃ Q, MonicRelationForRatio η (a * g t) b (S t) Q) → ∃ a' b', productCoeff (A 40 R) a' ∧ productCoeff (A 40 R) b' ∧ a' * b' ∉ definingIdealOver AlgNumbers η ∧
    ∀ t, ∃ Q, MonicRelationForRatio η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, productCoeff (A 40 R) (Q.coeff i)
def uniformTraceDescentCondition : Prop := ∀ (k : ComplexSubfield) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), ScaleAtLeast65536 R → Fintype.card σ ≤ R → (∀ z : ℂ, flagWeightsSatisfy R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, productCoeff R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def DerivationClosureBounds : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  ScaleAtLeast65536 R → Fintype.card κ ≤ R → IsNoetherNormal.HasLocalProductExpansion δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, HasBoundedSimpleRootRelation R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := IsNoetherNormal.BoxOutputIndex δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, productCoeff (A 1 R) a ∧ productCoeff (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def AuxiliaryHeightSublinear : Prop := ForAllFrameReductions fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : ComplexSubfield) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → HasAuxiliaryAnalyticFunction R η I J → (fun j => (y j : ℂ)) ∈ combinedVector η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, flagWeightsSatisfy (A 60 R) z → z ∈ k) → projectiveHeight (fun c => (y (J c) : ℂ)) ≤ A 70 R * (logRootDiscriminant2 k + finrank ℚ k)
def AuxiliaryHeightAssembly : Prop := ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) → ZilberPink3.H.HeightBoundFromModel → PolynomialBezoutPreparation → FrameProjectionLifting → rationalGrowth → UniformIntegralityDenominator → uniformTraceDescentCondition → DerivationClosureBounds → AuxiliaryHeightSublinear

def powerSumNonvanishing : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def GeneralizedWronskianNonvanishing : Prop := ∀ s N ρ (e : Fin ρ → smallCols s → ℂ) (z : smallCols s → smallCols N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : MultiIndex2 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    generalizedWronskian (standard_statement s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def WronskianChangeOfVariables : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : smallCols s → Fin s → smallCols s) (h : smallCols s → ℂ) (f : MultiIndex2 s i → smallCols s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    generalizedWronskian A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MultiIndex2 s i) * generalizedWronskian (standard_statement s) f p
def LocalWronskianOrbitBounds : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D) U y₁, D.TorsionMatrixCompatibility U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → SquareMatrix D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.subspaceSlice U y₁, ∑ a, b a * D.idx5 (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.subspaceSlice U y₁,
    ∀ s i ρ' (σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.subspaceSlice U y₁, ∃ t, hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.subspaceSlice U y₁) → 1 ≤ x →
        (∀ j, DerivBounded A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖generalizedWronskian A (combinedEvalFamily c g P σ z) w‖ ^ 2 ≤ C * blockMinGram D y * x ^ e
section
variable {D : Datum2} (C : D.ThetaFamilyData)
def IsThetaCorrespondencePair (M M' : ℕ) (α : SquareMatrix D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, Siegel2.NonzeroScalarProportional (C.θ M x) u.1 ∧ Siegel2.NonzeroScalarProportional (C.θ M' (modularAction D α x)) u.2
structure AdmissibleLevelData (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ) : Prop where
  lv : GradingRep M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ flagWeightsSatisfy b (C.ζ M) ∧ flagWeightsSatisfy b (C.ζ 3)
  logDetDefect : (∀ i, coeffBound2 b (IsThetaCorrespondencePair C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.level2 3, coeffBound2 b (IsThetaCorrespondencePair C M M (castMap2 γ))
structure BoundedData (c : ThetaCoordinateChange D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : ScaleAtLeast65536 R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * blockMinGram D y ∧ ∃ γ ∈ D.level2 3, thetaMonomialSum D (C.θ 3) (C.𝒯 3) y * ‖act2 γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.level2 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.level2 3, blockMinGram D (act2 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  hTheta25 : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, hasFamilySizeWithAdvice D t → r = ε * thetaMonomialSum D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖embed2 (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => embed2 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖embed2 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => embed2 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, HasBoundedDenominator D q α ∧
    a * thetaMonomialSum D (C.θ 3) (C.𝒯 3) y ≤ thetaMonomialSum D (C.θ 3) (C.𝒯 3) (modularAction D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ), AdmissibleLevelData C (F (R + q)) M 𝒜 ∧
    ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i
end
def ForAllImportedInputs (P : ∀ {D : Datum2}, D.ThetaFamilyData → ThetaCoordinateChange D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) c F R, MonotoneWithAckermannLowerBound F → BoundedData C c F R → P C c F R
def DerivativeTransferBound : Prop := ForAllImportedInputs fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, hasFamilySizeWithAdvice D t →
  ∃ (α : SquareMatrix D.n ℚ) (i₀ : _), HasBoundedDenominator D q α ∧ (∀ j, ‖embed2 (C.θ 3) i₀ (modularAction D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : smallCols s → Fin s → smallCols s) (v : smallCols s → smallCols c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, DerivBounded A i (fun w' => embed2 (C.θ 3) i₀ (modularAction D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, DerivBounded A i (fun w' => v w' j - v₁ j) w x') ∧ thetaMonomialSum D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def ExistsAdaptedTranscendenceBasis : Prop := ForAllImportedInputs fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  IntegralBasisChange (embed2 (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ p) = definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ) (c₀ : _), AdmissibleLevelData C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      HasAuxiliaryAnalyticFunction (F^[9] (R + X)) (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def AnalyticSideAssembly : Prop := powerSumNonvanishing → GeneralizedWronskianNonvanishing → WronskianChangeOfVariables → LocalWronskianOrbitBounds → DerivativeTransferBound → ExistsAdaptedTranscendenceBasis

def ForAllAdmissibleMatrixFamilies (P : ∀ {D : Datum2} (_ : D.ThetaFamilyData) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → SquareMatrix D.n ℚ) → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) b M a (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ), ScaleAtLeast65536 b → AdmissibleLevelData C b M 𝒜 → P C b M 𝒜
def BoundedPointsAndRepresentations : Prop := ForAllAdmissibleMatrixFamilies fun {D} C b M _ 𝒜 => ∀ c₁, (coeffBound2 (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ embed2 (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, firstRadius ℂ (A 7 b) (embed2 (C.θ 3) c₁ p) (etaOfScale C M 𝒜 c₀ p j)
def ValuativeCongruenceLevel : Prop := ForAllAdmissibleMatrixFamilies fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.level2 3, ∀ c₀, ¬ errorSubspace C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (act2 γ x) c₀ ≠ 0 → (∀ i, embed2 (C.θ M) c₀ x i ∈ O ∧ O.valuation (embed2 (C.θ M) c₀ (act2 γ x) i - embed2 (C.θ M) c₀ x i) < 1) → γ ∈ D.level2 M
def CoordinateFieldDegreeBound2 : Prop := ForAllAdmissibleMatrixFamilies fun {D} C b M _ 𝒜 => ∀ y (k : ComplexSubfield) [NumberField k] (r : ℝ), C.Support2 k y → BadPrimesBound C k y r → ∀ x ∈ D.X,
  Siegel2.NonzeroScalarProportional (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : ComplexSubfield) (_ : NumberField k'), (∀ j, etaOfScale C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, flagWeightsSatisfy b z → z ∈ k') ∧
    logRootDiscriminant2 k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def ThetaRatioHeightBound : Prop := ForAllImportedInputs fun C _ F R => ∃ c ≤ integerLogHeight (hxPolar F) R, ∀ y (k : ComplexSubfield) [NumberField k] (r : ℝ), C.Support2 k y → BadPrimesBound C k y r →
  C.HasIntegralHeightBound k y ((finrank ℚ k + 2) ^ c * (r + 1))
def HeightFromDiscriminant : Prop := PeriodCoordinatesSatisfyDomain → PolynomialBezoutPreparation → FrameProjectionLifting → ClassificationStatement → BoundedPolynomialForIntegrality → AuxiliaryHeightSublinear → ExistsAdaptedTranscendenceBasis → BoundedPointsAndRepresentations → CoordinateFieldDegreeBound2 → ThetaRatioHeightBound
end PureShimuraBounds2.Z
