/- Reading edition
Defines quantitative reductions from prime selection through Witt vanishing and period
independence to height algebraicity, then combines them to obtain a Laurent frame height
relation.
-/

import P.Vojta.P.ProjectiveEstimateAssemblyPart3
import P.NumberFields.A.AuxiliaryRelationReductionInterfacesPart2
import P.NumberFields.E.ExplicitAbcParametersAndBoundsPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.QuotientClosure (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound HoldsAbove)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def primeSelectionBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * logDegreeDiscScale (G y) F ≤ J →
    nonzeroWittVanishing F ι κ n s k ((k + 2) ^ G y) J

def UniformAuxiliaryVanishing : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logDegreeDiscScale (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) → M ≠ 0 → logNorm2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ M) ∧ k < p ∧
      vanishesOnWittNullSpace p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def WeightedHomogeneousRelationBound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def HomogeneousRelationBound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm2 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def PeriodTransferBound (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.Unramified2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, VanishesOnIdeal I c → HasWeightedPeriodRepresentation 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → Vojta.TransferCertificate.periodRepresentationBound g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ExplicitInequalities2.PeriodSmallAuxPolynomialBound 𝒜 I e (G g) δ C r ρ

def LaurentFrameAuxiliaryBound : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ImportedModel γ s Φ Unit) I (𝒞 : MonomialChartData Φ η ψ ζ) (n g Q : ℕ), IsStandard g 𝓜 I → 𝒞.Size2 g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, VanishesOnIdeal I c → HasGenericHomogeneousRepresentation 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * logDegreeDiscScale (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → VanishesOnIdeal I c →
    WittConstruction.IsPoint2 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalLaurentEntry v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalLaurentEntry v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁ → HasBoundedRelation (G g) (J / (Q + 1)) t

def explicitPrimeSelectionBound : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  ExplicitAbc.projectiveBoundHolds (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) (ExplicitAbc.projectiveExponent n) n b (ExplicitAbc.nonzeroVanishingCoefficient n b)

def explicitToPrimeSelectionBound : Prop := explicitPrimeSelectionBound → holdsAfterForwardStep primeSelectionBound
def PolynomialGrowthBound : Prop := holdsAfterForwardStep ExplicitInequalities2.SimultaneousIntegralApproximation2 ∧ holdsAfterForwardStep ExplicitInequalities2.WittDeterminantCoeffZeroVanishing ∧ holdsAfterForwardStep ExplicitInequalities2.AuxiliaryLinearCombinationNormBound
def UniformAuxiliaryVanishingReduction : Prop := heightScaleProperties → ∀ a G G', ForwardStep a G G' → primeSelectionBound G → UniformAuxiliaryVanishing G'
def WeightedHomogeneousRelationReduction : Prop := heightScaleProperties → largeNormTranslate → ∀ a G G', ForwardStep a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  UniformAuxiliaryVanishing G → ExplicitInequalities2.WittDeterminantCoeffZeroVanishing G → ExplicitInequalities2.SimultaneousIntegralApproximation2 G → Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G → WeightedHomogeneousRelationBound a G'
def DenominatorProductBound : Prop := heightScaleProperties → ∀ a G G', ForwardStep a G G' → Vojta.TransferCertificate.WeightedCopyAuxiliarySubspaceBound G →
  Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G → WeightedHomogeneousRelationBound a G → HomogeneousRelationBound a G'
def DegreeOnePeriodReduction : Prop := heightScaleProperties → IntegralScalingEstimates → ∀ a G G', ForwardStep a G G' → HomogeneousRelationBound a G →
  ExplicitInequalities2.AuxiliaryLinearCombinationNormBound G → Vojta.TransferCertificate.LinearPeriodPolynomialEncodingBound G → LinearPeriodQuotientReduction G → Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds G → QuotientHeightBound G →
  PeriodTransferBound a G' (· = 1)
def PeriodDegreeReduction : Prop := heightScaleProperties → ExplicitInequalities2.PeriodTransferOfLevelDownwardClosure → ∀ a G G', ForwardStep a G G' → Vojta.TransferCertificate.RootDerivativePowerSumBound G →
  Vojta.TransferCertificate.LevelDownwardClosureBound G → LevelDescentBound a G → PeriodTransferBound a G (· = 1) → PeriodTransferBound a G' fun _ => True
def LaurentFrameAuxiliaryReduction : Prop := heightScaleProperties → AuxiliaryTower.selectedPlaceHeightBound → ∀ a G G', ForwardStep a G G' → SectionExpansionBound a G →
  MonomialChartPeriodRepresentation G → (PeriodTransferBound a G fun _ => True) → LaurentFrameAuxiliaryBound a G'

structure LaurentFrameAuxiliaryInputs : Prop where
  hBase47 : explicitToPrimeSelectionBound
  field : PolynomialGrowthBound
  wide : UniformAuxiliaryVanishingReduction
  homogeneousRelationReduction : WeightedHomogeneousRelationReduction
  decomposition2 : DenominatorProductBound
  independence : DegreeOnePeriodReduction
  cover : PeriodDegreeReduction
  formula : LaurentFrameAuxiliaryReduction

variable {a} in
theorem laurent_frame_auxiliary_bound_of_inputs (s : LaurentFrameAuxiliaryInputs) (hBase47 : explicitPrimeSelectionBound) (transferCost : heightScaleProperties) (cancel : largeNormTranslate)
    (denominator : IntegralScalingEstimates) (lifts : ExplicitInequalities2.PeriodTransferOfLevelDownwardClosure) (sizes : AuxiliaryTower.selectedPlaceHeightBound) (additionLawsExistIff : GrowthIterationProperties)
    (card_weightLevel_sqrt_growth : IteratedBaseGrowthAddBound) (height : holdsAfterForwardStep QuotientHeightBound) (specializationHeight : holdsAfterForwardStep Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds)
    (wittMembership : holdsAfterForwardStep Vojta.TransferCertificate.WeightedCopyAuxiliarySubspaceBound) (jacobianMatrix : holdsAfterForwardStep Vojta.TransferCertificate.LinearPeriodPolynomialEncodingBound) (input : holdsAfterForwardStep LinearPeriodQuotientReduction)
    (weights : holdsAfterForwardStep Vojta.TransferCertificate.RootDerivativePowerSumBound) (base : holdsAfterForwardStep Vojta.TransferCertificate.LevelDownwardClosureBound) (cover : holdsAfterForwardStep MonomialChartPeriodRepresentation)
    (three_step_transfer : LevelDescentBound a (importedProjectiveLevelBound a 5)) (family : SectionExpansionBound a (importedProjectiveLevelBound a 6)) :
    HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) := by
  have up : ∀ i, ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a (i + 1)) := fun _ => forward_step_projective_level_of_lt additionLawsExistIff (Nat.lt_succ_self _)
  have leaf : ∀ {P}, holdsAfterForwardStep P → ∀ j, P (importedProjectiveLevelBound a (j + 1)) := fun h j => h a _ _ (forward_step_projective_level_of_lt additionLawsExistIff j.succ_pos)
  have hLevelAddBound : ∀ b Q, importedProjectiveLevelBound a 2 (b + Q) ≤ (Q + 2) ^ importedProjectiveLevelBound a 2 b := fun b Q => by
    have := card_weightLevel_sqrt_growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.homogeneousRelationReduction transferCost cancel a _ _ (up 2) hLevelAddBound
    (s.wide transferCost a _ _ (up 1) (leaf (s.hBase47 hBase47) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf specializationHeight 1)
  have hDenomProp := s.independence transferCost denominator a _ _ (up 4) (s.decomposition2 transferCost a _ _ (up 3) (leaf wittMembership 2) (leaf specializationHeight 2) st)
    (leaf s.field.2.2 3) (leaf jacobianMatrix 3) (leaf input 3) (leaf specializationHeight 3) (leaf height 3)
  exact fun _ h => s.formula transferCost sizes a _ _ (step_eq_top_of_le_neg additionLawsExistIff h) family (leaf cover 5)
    (s.cover transferCost lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) three_step_transfer hDenomProp)

end ArithmeticCore.UniformExplicitBoundsForm
