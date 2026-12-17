/- Reading edition
Defines conditions for absolute value restrictions, separation of specialized evaluation
ratios, local auxiliary estimates and bounds on curve point heights.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Arithmetic.W.WeightedHeightInequalityStatements
public import P.Arithmetic.E.EvaluationRatioHeightInputs
public import P.Arithmetic.L.LocalHeightAndProductFormulaStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset

open Classical in
def OrderedDerivativeFamilies : Prop := EvaluationRatioDerivativeProperties → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ 𝓑 : IntegralBasisData k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (localCandidates : M → Finset P.L) (candidates extraCandidates : Finset K),
    (∀ i, ∀ u ∈ localCandidates i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ candidates, 𝓑.D u ≠ 0) → (∀ u ∈ extraCandidates, 𝓑.D u ≠ 0) → ∃ Ξ targetFiltration : M → Finset P.L,
      Basic2 (P.pd ∘ Sum.inr) Ξ ∧ Basic2 (P.pd ∘ Sum.inr) targetFiltration ∧
      (∀ i, localCandidates i ∪ (candidates ∪ extraCandidates).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ targetFiltration i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ targetFiltration i) ∧
      (∀ i ∉ insert o (Set.range j), relativeEvalRatio P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, u ∈ localCandidates i ∨ (∃ f ∈ candidates ∪ extraCandidates, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = relativeEvalRatio P j o a₀ a₁ i)

def AbsoluteValueRestrictionExistence : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : LeveledWeightedFiltration F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def EvaluationRatioSeparationData : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), BoundedSmoothModel 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, IsGoodPoint 𝓑 y H (q b)) → IsAdmissiblePointFamily 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (points2 F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points2 F K) (z : RationalPoint2 P.L F), (∀ i, x i ∉ B ∧ IsGoodPoint 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatibleSpecialization P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (normalizedEvaluation P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (normalizedEvaluation P j a₀ i) ≠ 0 ∧ z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (relativeEvalRatio P j o a₀ a₁ i) ≠ z.val (relativeEvalRatio P j o a₀ a₁ i')

def LocalInverseEvaluationBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M), BoundedSmoothModel 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, IsGoodPoint 𝓑 y H (q b)) →
    IsAdmissiblePointFamily 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.Index2 → F)
      (h : M → P.L) (m : 𝓑.Index2 → ℕ) (e : 𝓑.Index2 → 𝓑.Index2 → ℕ) (r N : ℕ) (B : Set (points2 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, DegreeCompatible F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.sub2 {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.Index2 * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points2 F K) (z : RationalPoint2 P.L F), (∀ i, x i ∉ B ∧ IsGoodPoint 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatibleSpecialization P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (normalizedEvaluation P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (coordinateValue P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (inverseEvaluationEntry P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def PointHeightFromLocalSmallness : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), BoundedSmoothModel 𝓑 P₀ y g H₀ → 2 ≤ genus2 F K →
    ∃ (candidates : Finset K) (S₀ : Finset F) (B : Set (points2 F K)), candidates.card + S₀.card ≤ G g ∧
      (∀ u ∈ candidates, 𝓑.D u ≠ 0 ∧ DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : RationalPoint2 L F) (O : points2 F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = residueValue O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ candidates, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ residueValue O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        Small2 (fun _ : Unit => D) z S (fun _ => candidates.map ⟨ι, ι.injective⟩) E →
          ht (residueValue O 𝓑.t) + ht (residueValue O y) ≤ G g * (1 + H₀ + E)

def EvaluationRatioSeparationReduction : Prop := GrowthClosureProperties → PolynomialBoundProperties → PlaceResidueProperties → IndependentEvaluationDetNonzero → EvaluationRatioDerivativeProperties →
  ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → EvaluationRatioSeparationData G'

def LocalInverseEvaluationReduction : Prop := AbsoluteValueRestrictionExistence → ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.InverseNatFiniteLogSum → GrowthClosureProperties → IndependentCurveCopiesExistence → CompatibleSpecializationExistence →
  TaylorHomAndHankelProperties → DifferentialBasisProperties → IndependentEvaluationDetNonzero → SumIntDetClosure → PolynomialRestrictionExtension → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G →
    LocalAuxiliaryFunctionBounds G → SpecializedFormsCommonZero G → SpecializedFormCoefficientHeight G → SubstitutedFormRestrictions G → WeightedCoordinatePowerBound G → LocalInverseEvaluationBounds G'

def PointHeightSmallnessReduction : Prop := GrowthClosureProperties → PlaceResidueProperties → DifferentialBasisProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → LocalAuxiliaryFunctionBounds G →
  PointHeightFromLocalSmallness G'

def LocalHeightBoundsAssembly : Prop := ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.LogProductFormula2 →
  ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.InverseNatFiniteLogSum → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedMixedDifferenceBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedPositiveDifferenceBound →
  ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedZeroSumLowerBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NonarchimedeanDeterminantBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.LocalLogDerivativeBounds → OrderedDerivativeFamilies → AbsoluteValueRestrictionExistence → EvaluationRatioSeparationReduction → LocalInverseEvaluationReduction →
    PointHeightSmallnessReduction → IndependentEvaluationAssembly

end ArithmeticResults.Curves2
