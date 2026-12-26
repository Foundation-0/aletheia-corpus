/- Reading edition
Defines Hankel power families and states propositions on nonvanishing specializations,
coefficient integrality, filtration criteria and power coefficient bounds, together with
implications assembling them into local specialization bounds.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.S.SpecializationPipelineStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset

section PrimitivePart
variable (G : ℕ → ℕ)

def LocalSpecializationBoundsData : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M), BoundedSmoothModel 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, IsGoodPoint 𝓑 y H (q b)) →
    IsAdmissiblePointFamily 𝓑 q → Nonempty 𝓑.Index2 → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (points2 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, DegreeCompatible F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.sub2 {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points2 F K) (z : RationalPoint2 P.L F), (∀ i, x i ∉ B ∧ IsGoodPoint 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatibleSpecialization P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.Index2 → F) (m : 𝓑.Index2 → ℕ) (e : 𝓑.Index2 → 𝓑.Index2 → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.Index2 * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (residueValue (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (normalizedEvaluation P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (coordinateValue P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (inverseEvaluationEntry P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end PrimitivePart

def LocalBoundsReduction : Prop := AbsoluteValueRestrictionExistence → ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.InverseNatFiniteLogSum → GrowthClosureProperties → IndependentCurveCopiesExistence → CompatibleSpecializationExistence →
  TaylorHomAndHankelProperties → DifferentialBasisProperties → IndependentEvaluationDetNonzero → SumIntDetClosure → PolynomialRestrictionExtension → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G →
    LocalAuxiliaryFunctionBounds G → SpecializedFormsCommonZero G → SpecializedFormCoefficientHeight G → SubstitutedFormRestrictions G → WeightedCoordinatePowerBound G → LocalSpecializationBoundsData G'

def MainPipelineReduction : Prop := ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.LogProductFormula2 →
  ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.InverseNatFiniteLogSum → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedMixedDifferenceBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedPositiveDifferenceBound →
  ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.WeightedZeroSumLowerBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NonarchimedeanDeterminantBound → ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.LocalLogDerivativeBounds → OrderedDerivativeFamilies → AbsoluteValueRestrictionExistence → EvaluationRatioSeparationReduction → LocalBoundsReduction →
    PointHeightSmallnessReduction → IndependentEvaluationAssembly


section PolynomialReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}

open Classical in
def hankelPowerFamily (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.Index2 F) :=
  ((Finset.range (Fintype.card 𝓑.Index2 + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    projectiveForm2 z (taylorHankelDet P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end PolynomialReduction

def HankelPowerFamilyProperty (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K)
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
    IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      InvariantHomogeneousSystem ⊥ ((G (g + D₀)).factorial ^ 2) (hankelPowerFamily P z D₀ (G (g + D₀)))

def HankelPowerReduction : Prop := TaylorHomAndHankelProperties → ∀ G : ℕ → ℕ, SpecializedFormsCommonZero G → HankelPowerFamilyProperty G

def PowerCoeffLocalBound : Prop := SumIntDetClosure → PolynomialRestrictionExtension → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : LeveledWeightedFiltration F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (segmentPoint u H).support.card ≤ 2 ^ n →
    (∀ β, (segmentPoint u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (segmentPoint u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def SpecializationRestrictionsCriterion : Prop := PlaceResidueProperties → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → points2 F K)
  (Γ : Finset K) (L : ℕ) (S : LeveledWeightedFiltration F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (residueValue (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      residueValue (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (residueValue (x i) (𝓑.D^[m + 1] f) / residueValue (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = residueValue (x l) 𝓑.t) ∨ (∃ j, c = residueValue (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.Index2, c = (e : ℕ)) → residueValue (x i) 𝓑.t ≠ c ∧ w (residueValue (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      SpecializationRestrictions 𝓑 q x Γ S

def FactorialScaleExists : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def InverseEvaluationSpecialization : Prop := PlaceResidueProperties → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (x : M → points2 F K) (z : RationalPoint2 P.L F),
    (∀ i, IsGoodPoint 𝓑 y H (x i)) → CompatibleSpecialization P z (Sum.elim q x) →
    (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.Index2 F (𝓑.Index2 → F), (∀ b, v b = fun a => residueValue (x (j b)) (𝓑.s a)) ∧
        (∀ a b, inverseEvaluationEntry P j a b ∈ z.A ∧ z.val (inverseEvaluationEntry P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, normalizedEvaluation P j a i ∈ z.A ∧ z.val (normalizedEvaluation P j a i) = v.repr (fun b => residueValue (x i) (𝓑.s b)) a

def NonvanishingHankelSpecialization (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (i : M), BoundedSmoothModel 𝓑 P₀ y g H →
    (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q → Nonempty 𝓑.Index2 → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.Index2, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => coordinateValue P (.inr i) a) (taylorHankelDet P e D) ≠ 0

def NonvanishingReduction : Prop := PlaceResidueProperties → TaylorHomAndHankelProperties → CompatibleSpecializationExistence → IndependentCurveCopiesExistence → CurveCopiesEmbedding →
  SpecializedHankelCoeffCompatibility → ∀ G : ℕ → ℕ, SpecializedFormsCommonZero G → NonvanishingHankelSpecialization G

def NonvanishingSpecializedHankel (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K)
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
    IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) → Nonempty 𝓑.Index2 → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.Index2, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (projectiveForm2 z (taylorHankelDet P e D)) ≠ 0

def SpecializedNonvanishingReduction : Prop := PlaceResidueProperties → TaylorHomAndHankelProperties → ∀ G : ℕ → ℕ, SpecializedFormsCommonZero G →
  NonvanishingSpecializedHankel G

def HankelCoeffIntegrality (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K)
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
    IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.Index2, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((projectiveForm2 z (taylorHankelDet P e D)).coeff β) ≤ 1

def IntegralityReduction : Prop := PlaceResidueProperties → TaylorHomAndHankelProperties → ∀ G G' : ℕ → ℕ, Lift G G' → FunctionArithmeticAndValueBounds G →
  HankelCoeffIntegrality G'

def LocalBoundsAssembly : Prop := PlaceResidueProperties → CurveCopiesEmbedding → SpecializedHankelCoeffCompatibility → HankelPowerReduction →
  PowerCoeffLocalBound → SpecializationRestrictionsCriterion → FactorialScaleExists → InverseEvaluationSpecialization → NonvanishingReduction →
    IntegralityReduction → LocalBoundsReduction

end ArithmeticResults.Curves2
