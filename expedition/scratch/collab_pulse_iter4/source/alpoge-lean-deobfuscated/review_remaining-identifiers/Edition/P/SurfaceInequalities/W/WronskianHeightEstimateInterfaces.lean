/- Reading edition
Defines the propositional interfaces for the height argument, covering slope inequalities,
integral Wronskian representations, global Wronskian height estimates, nonarchimedean
transfers, local reduction bounds and grid height compatibility.
-/

import P.SurfaceInequalities.S.SzpiroTypeSingularMassStatements
import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces
import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame

def FrameSlopeInequality : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => 4 * (genus2 Ω F - 1) * C.la ≤ genus2 Ω F * C.twelveLambdaSubMeanDelta

def WronskianCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K), 2 ≤ genus2 k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def ApproximateDeterminantBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (β : NormalizedPlace L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → IsOrthonormal2 β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    size2 (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ linearCombinations (Val.valuationReal β.1) (Loc.setProduct (Loc.wronskianSet C.X β.1) (Loc.gaussSupNormUnitBall C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra Qbar K] (g : ℕ) (v : AbsoluteValue Qbar ℝ) (X : Frame Qbar K) {s : ℕ}
  (b : Fin s → Qbar) (N : ℕ)

def wronskian7 (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def AdmissibleGradedTriple (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def HasUniformBoxBound (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, AdmissibleGradedTriple X (HodgeIndexProperty.CoordinateFamily v X b N) (a i)) →
  Real.exp y * evaluationDetSup v X b N 32 (fun i => wronskian7 X (a i)) ≤ 1

def HasIntegralWronskianBasis (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, AdmissibleGradedTriple X (fun w φ =>
    ∀ V : ValuationSubring K, LiesOverAbsoluteValue V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) Qbar),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, LiesOverAbsoluteValue V v → IsScaledLogDerivativePower X V 32 (e j)) ∧
      (∀ i, wronskian7 X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def ExtendedGridPoint (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset Qbar), LinearIndependent Qbar f ∧
  Submodule.span Qbar (.range f) = X.R w 0 ∧ ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, IsInBaseField E a) →
    T.total_layout_size_le (fun v => -Real.log (evaluationDetSup v X b N w f)) = finrank ℚ E * V

end

def Auxiliary5 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
  ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V₁ V₂ : ℝ) (Z : Finset Qbar), SectionPairData C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ ExtendedGridPoint X b (33 * N₀ ^ 2) 1 V₁ ∧ ExtendedGridPoint X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, IsInBaseField E a) → (∀ v ∈ S, HasUniformBoxBound g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def NonarchimedeanBoundTransfer : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ ForallCurveData fun _ K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s : ℕ)
  (b : Fin s → Qbar) (v : AbsoluteValue Qbar ℝ) (y : ℝ), SectionPairData C X b N₀ → IsNonarchimedean v → HasIntegralWronskianBasis g v X y →
    HasUniformBoxBound g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def LocalReductionWronskianBound : Prop := HodgeIndexProperty.ForallGeneratingCurveEmbeddings fun E K _ _ _ _ _ C j => ∀ (X : Frame Qbar K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue Qbar ℝ), 2 ≤ genus2 Qbar K → X.x ∈ Set.range j → TangentFrame.IsCompatible6 v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    HasIndependentSingularMass C (l.maximalIdeal.valuation E).valuationSubring n →
      HasIntegralWronskianBasis (genus2 Qbar K) v X (-(n * Real.log (v (up q))))

def boundCondition : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  HodgeIndexProperty.ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar)
    (V : ℝ), genus2 Qbar K = g → (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → SectionPairData P X b N₀ → ExtendedGridPoint X b N w V →
      finrank ℚ F * (V + A) ∈ uniformCurveBounds C w ∧ ∀ h ∈ uniformCurveBounds C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
