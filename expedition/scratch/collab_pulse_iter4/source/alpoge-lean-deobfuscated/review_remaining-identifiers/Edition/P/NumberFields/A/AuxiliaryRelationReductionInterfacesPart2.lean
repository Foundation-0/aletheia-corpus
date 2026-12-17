/- Reading edition
Defines the quantitative propositions used to bound heights through auxiliary polynomial
relations, including good prime selection, Witt vanishing, unit adjustment, and the
lifting implications that chain them together.
-/

import P.Vojta.T.TransferCertificateStepStatementsPart2
import P.NumberFields.I.IntegralPresentationReductionCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.QuotientClosure (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.AuxiliaryTower (FrameExponentData StageSizeCondition)
open ArithmeticCore.V.Vojta (Bounded2 ImportedModelSize QuotientHeightBound)
open Fintype (card)

def PeriodSmallAuxPolynomialBound {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logDegreeDiscScale B F ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
    HasBoundedRelation e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def PeriodTransferForDegrees (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I →
    𝒜.HasBoundedCoordDualDecomposition I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → Vojta.TransferCertificate.periodRepresentationBound g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ PeriodSmallAuxPolynomialBound 𝒜 I e (G g) δ C r ρ

def wittPrimeSelection : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logDegreeDiscScale (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) → M ≠ 0 → logNorm2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ M) ∧ k < p ∧
      vanishesOnWittNullSpace p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def HomogeneousRelationOfWeightedSubspaces : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den → (∀ l, Bounded2 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def weightedMembershipToRelation : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den → (∀ l, Bounded2 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def SimultaneousIntegralApproximation2 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, logHouse (y i) ≤ Y) →
    L + Y + C * fieldConstant2 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * fieldConstant2 F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def WittDeterminantCoeffZeroVanishing : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → IsLiftData p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : AuxiliaryRelationVar α β μ → ResidueClosureWittVectors p,
      vanishesOnWittNullSpace p n 3 k' x (clearedSubstitution den num e E mon) (auxSlotVar u) (auxSlotWeight a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def AuxiliaryLinearCombinationNormBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldConstant2 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHouse U ≤ N * J ∧ M ≠ 0 ∧
      logHouse M ≤ N * fieldConstant2 F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + negativeLocalLogSum β a b / finrank ℚ F ≤ logNorm2 U + N * fieldConstant2 F

def SmallAuxPolynomialOfAuxiliaryTower : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FrameExponentData Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, Vojta.TransferCertificate.labelBoundedBy g' κ) → StageSizeCondition 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → FrameExponentData Φ B s) (b : FinitePlace F → FrameExponentData Φ B s),
      logDegreeDiscScale (G g') F ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
      (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b → HasBoundedRelation e (r * J) t

def ImportedModelRelationBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), logDegreeDiscScale (G g') F ≤ ρ * J →
      VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        HasBoundedRelation e (r * J) t

def PeriodTransferOfLevelDownwardClosure : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Unramified2 I → PeriodRepresentation.RepresentsLossWeightPowerSum E τ → PeriodRepresentation.IsTrivialReduction 𝒜 M τ ℬ →
    PeriodSmallAuxPolynomialBound ℬ I e B δ C r ρ → PeriodSmallAuxPolynomialBound 𝒜 I e B δ C r ρ

def primeSelectionStep : Prop := heightScaleProperties → ∀ G G', Vojta.Lift G G' → nonzeroVanishingBound G → wittPrimeSelection G'
def IntegralApproximationOfRemainder : Prop := differentDenominatorBound → boundedIntegralRemainder → ∀ G G', Vojta.Lift G G' → SimultaneousIntegralApproximation2 G'
def productChainToMultipointVanishing : Prop := QuantitativeInputs → ∀ G G', Vojta.Lift G G' → WittDeterminantCoeffZeroVanishing G'
def vanishingToModularRelation : Prop := heightScaleProperties → largeNormTranslate → ∀ G G', Vojta.Lift G G' → wittPrimeSelection G → WittDeterminantCoeffZeroVanishing G →
  SimultaneousIntegralApproximation2 G → Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G → HomogeneousRelationOfWeightedSubspaces G'
def quotientHeightStep : Prop := heightScaleProperties → ∀ G G', Vojta.Lift G G' → Vojta.TransferCertificate.WeightedCopyAuxiliarySubspaceBound G →
  Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G → HomogeneousRelationOfWeightedSubspaces G → weightedMembershipToRelation G'
def residueToUnitAdjustment : Prop := AuxiliaryBounds4 → dominatingIntegralCombination → integralChartClearing → ∀ G G', Vojta.Lift G G' → AuxiliaryLinearCombinationNormBound G'
def DegreeOneTransferOfAuxiliaryBounds : Prop := heightScaleProperties → IntegralScalingEstimates → ∀ G G', Vojta.Lift G G' → weightedMembershipToRelation G → AuxiliaryLinearCombinationNormBound G →
  Vojta.TransferCertificate.LinearPeriodPolynomialEncodingBound G → Vojta.TransferCertificate.LinearPeriodWeightedCopyBound G → QuotientHeightBound G → PeriodTransferForDegrees G' (· = 1)
def AllDegreesTransferOfDegreeOne : Prop := heightScaleProperties → PeriodTransferOfLevelDownwardClosure → ∀ G G', Vojta.Lift G G' → Vojta.TransferCertificate.RootDerivativePowerSumBound G →
  Vojta.TransferCertificate.LevelDownwardClosureBound G → Vojta.TransferCertificate.PointwiseToCoordDualBound G → PeriodTransferForDegrees G (· = 1) →
  PeriodTransferForDegrees G' fun _ => True
def labelHeightAlgebraicityStep : Prop := heightScaleProperties → ∀ G G', Vojta.Lift G G' → Vojta.TransferCertificate.ScaledCoordDualBound G →
  Vojta.TransferCertificate.TowerPeriodRepresentationBound G → Vojta.TransferCertificate.BoundedLabelCount G → (PeriodTransferForDegrees G fun _ => True) → SmallAuxPolynomialOfAuxiliaryTower G'
def importedModelRelationStep : Prop := heightScaleProperties → AuxiliaryTowerChoice → ∀ G G', Vojta.Lift G G' → Vojta.TransferCertificate.TowerWittPolynomialBound G →
  SmallAuxPolynomialOfAuxiliaryTower G → ImportedModelRelationBound G'

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
