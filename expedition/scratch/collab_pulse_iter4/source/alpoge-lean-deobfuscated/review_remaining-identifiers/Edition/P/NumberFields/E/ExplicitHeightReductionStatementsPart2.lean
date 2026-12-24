/- Reading edition
Defines intermediate height bounds, place sum relations, descent alternatives and the
implications connecting them to explicit period and hypersurface estimates.
-/

import P.Vojta.Q.QuantitativeDescentImplicationsPart2
import P.Vojta.E.ExplicitHeightBoundImplicationsPart2
import P.NumberFields.F.FiveExplicitHeightBoundsPart2
import P.NumberFields.A.AuxiliaryRelationReductionInterfacesPart2

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField Height MvPolynomial Module ArithmeticCore.V
open StatementData (ht)
open ArithmeticCore.V.Vojta (Good jump2 Lift IteratedLift HoldsAbove Bounded2 Exceptional2 AlgOfSize2 QuotOfSize2 Specialises2 IsTangentData tangentLogMinor
  PairBounded2 PeriodRepresentationSized SumProductState RegularStateReduction QuotientHeightBound TangentUniquenessAndQuotientBounds)
open ArithmeticCore.V.Vojta.Field (Sized2 IsAdmissible8)
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs (IsAdmissiblePair2)
open ArithmeticCore.V.CenteredGaussianCombinations (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def ChartTransferStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize2 g y (ξ β i)) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → parameterBound4 (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasBoundedRelation (G g₁) (r * J) fun i => z.val (X.T i)

def ChartMergeStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize2 g y (ι (u a i))) → (∀ a, logJacobianDet shiftDerivation (u a) ≠ 0 ∧ AlgOfSize2 g y (ι (logJacobianDet shiftDerivation (u a)))) →
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        parameterBound4 (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          placeLogSum (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β i => z.val (ι (u β i))) a b →
          HasBoundedRelation (G g) (r * J) fun i => z.val (X.T i)

def RegularStateDescentAlternatives : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : SumProductState σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), IsTangentData ρ x v → S.FieldInequalityAt c (x ∘ .inl) → Vojta.IsExceptionalPoint g x v →
        parameterBound4 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional2 (G g) (x ∘ .inl) ∨ Exceptional2 (G g) (S.combineCoords c (x ∘ .inl)) ∨
          HasBoundedRelation (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def recursiveStep : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : SumProductState σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), IsTangentData ρ x v → S.FieldInequalityAt c (x ∘ .inl) → Vojta.IsExceptionalPoint g x v →
        parameterBound4 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional2 (G g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def TangentExceptionalBound : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), IsTangentData ρ x v → Vojta.IsExceptionalPoint g x v →
      parameterBound4 (G g) F ≤ ∑ l, ht (x l) → Exceptional2 (G g) (x ∘ .inl)

def TwoVarietyStatement : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 g (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      IsTangentData ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional2 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentLogMinor u v' (a w) ≠ 0) → (∀ w, tangentLogMinor u v' (b w) ≠ 0) →
        placeLogSum (tangentLogMinor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * parameterBound4 (G g) F

def SpecialisedFrameBound : Prop := ∀ (g : ℕ) (P : StatementData.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded2 g P T → IsAdmissiblePair2 P T → card B ≤ g → (∀ β i, QuotOfSize2 g P.x (u β i)) →
  (∀ β, P.logJacobian2 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, IsAdmissible8 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional2 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * parameterBound4 (G g) F

def SpecialisedPolynomialHeightBound : Prop :=
  ∀ (g : ℕ) (P : StatementData.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsAdmissiblePair2 P T → PairBounded2 g P T → PeriodRepresentationSized g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + parameterBound4 (G g) F

def NormalizedSystemHeightBound : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsCompatibleLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, HeightFunctions.Small2 S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x → S.Exceptional2 (G n) x ∨
      logHeight (S.restrictedTuple v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * parameterBound4 (G n) F
end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2

namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open ArithmeticCore.V
open ArithmeticCore.V.Vojta (Good jump2 Lift IteratedLift RegularStateReduction QuotientHeightBound TangentUniquenessAndQuotientBounds)

def importedBaseBound (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def importedVojtaBound (B : ℕ → ℕ) : ℕ → ℕ := jump2^[7] (importedBaseBound B)

def PrimeSelectionGrowthOfVanishing : Prop := heightRecursionProperties → ∀ B, nonzeroVanishingBound B → Good (importedBaseBound B) ∧ nonzeroVanishingBound (importedBaseBound B)
def FrameRelationOfImportedModel : Prop := heightScaleProperties → ∀ G G', Lift G G' → Vojta.Size2.BoxEstimates G → Vojta.Field.EffectiveParameterBound G →
  ImportedModelRelationBound G → ChartTransferStatement G'
def EmbeddedRelationOfFrameRelation : Prop := heightRecursionProperties → SmallHeight.numberFieldTransferStatement → ∀ G G', Lift G G' → Vojta.Size2.BoxEstimates G →
  Vojta.Field.finiteSetHeightStatement G → Vojta.Field.ChartLiftStatement G → ChartTransferStatement G → ChartMergeStatement G'
def FieldReductionOfFrameEstimates : Prop := heightRecursionProperties → Vojta.Field.CharZeroFieldReduction → ∀ G G', Lift G G' → Vojta.Size2.BoxEstimates G → TangentUniquenessAndQuotientBounds G →
  Vojta.Field.FieldGenusBound G → Vojta.Field.finiteFamilyBounds G → ChartMergeStatement G → RegularStateDescentAlternatives G'
def RecursiveStepOfRegularDescent : Prop := heightRecursionProperties → ∀ G G', IteratedLift 1 G G' → RegularStateReduction G → RegularStateDescentAlternatives G → recursiveStep G'
def TangentExceptionOfRecursiveStep : Prop := heightRecursionProperties → ∀ G G', IteratedLift 1 G G' → recursiveStep G → TangentExceptionalBound G'
def TangentBoundOfLocalEstimates : Prop := heightRecursionProperties → SmallHeight.PlaceLogJacobianBound → ∀ G G', Lift G G' → QuotientHeightBound G → TangentUniquenessAndQuotientBounds G →
  TangentExceptionalBound G → TangentMinorHeightBound G'
def QuotientJacobianOfTangentBound : Prop := heightRecursionProperties → ∀ G G', Lift G G' → QuotientHeightBound G → TangentMinorHeightBound G → TwoVarietyStatement G'
def SystemHeightOfFrameBounds : Prop := heightRecursionProperties → CenteredGaussianCombinations.IsCenteredGaussian → ∀ G G', Lift G G' → TwoVarietyStatement G →
  Vojta.ExplicitBoundsAndTwoVarietyInputs.SystemReduction G → Vojta.ExplicitBoundsAndTwoVarietyInputs.ExceptionalOfGridBoundaryExceptional G → NormalizedSystemHeightBound G'
def EliminationOfSystemHeight : Prop := heightRecursionProperties → ∀ G G', Lift G G' → NormalizedSystemHeightBound G → EliminationBound G'
def TupleHeightOfQuotientJacobian : Prop := heightRecursionProperties → ∀ G G', Lift G G' → TwoVarietyStatement G → TupleHeightConductorBound G'
def HomogeneousBoundOfElimination : Prop := heightRecursionProperties → ∀ G G', Lift G G' → Vojta.ExplicitBoundsAndTwoVarietyInputs.PolynomialSystemEstimate G → EliminationBound G →
  HomogeneousHypersurfaceHeightBound G'
def SpecializedJacobianOfTangentBound : Prop := heightRecursionProperties → ∀ G G', Lift G G' → Vojta.Size2.BoxEstimates G → Vojta.Field.finiteSetHeightStatement G →
  TangentMinorHeightBound G → SpecialisedFrameBound G'
def DualPeriodHeightOfChartBounds : Prop := heightRecursionProperties → importedCharts.HeightBoundFromLocalEstimates → importedCharts.TruncatedCountProperties → ∀ G G', Lift G G' →
  Vojta.Size2.BoxEstimates G → Vojta.Field.finiteFamilyBounds G → Vojta.ExplicitBoundsAndTwoVarietyInputs.PeriodChartSpecializationBound G → SpecialisedFrameBound G → SpecialisedPolynomialHeightBound G'
def PeriodHeightOfDualBasisBound : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → ∀ G, SpecialisedPolynomialHeightBound G → PeriodHeightTruncatedCountBound G
def ImportedVojtaBoundComputability : Prop := Vojta.GrowthAmplificationComputable → ∀ B, Computable B → Computable (importedVojtaBound B)
def PeriodEstimateOfPeriodValueHeight : Prop := ∀ G, PeriodHeightTruncatedCountBound G → polylogSpecializationBound

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
