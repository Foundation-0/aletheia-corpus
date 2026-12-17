/- Reading edition
Defines the propagation, many-zeros, translation compatibility, congruence alternative and
fixed-point lift statements of the reduction, and assembles imported inputs into the final
conclusion.
-/

import P.Siegel.A.AdjointLatticeCongruenceStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ThreeCirclesBound : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def ChainPropagationBound : Prop := ∀ (g k n : ℕ) (a b : SubmoduleReindexing g) (f : Point3 g → ℂ) (M : ℝ) (Z : Finset ℂ), a.IsAnalyticDisc → Differentiable ℂ f →
  RelChain IntegralAdjoints k a b → (∀ w ∈ heightSubmodule g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def ChainPropagationFromInputs : Prop := AnalyticDiscDistortion → heightComparison3 → BoundedFrobeniusPrime → ThreeCirclesBound → ChainPropagationBound
def cubicShiftProduct {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def CubicFactorIdentity : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → cubicShiftProduct a = cubicShiftProduct a * (r₀ • 1 + r₁ • b) * cubicShiftProduct b
def gramFH2 : Prop := ∀ g, ∃ c : ℕ, ∀ y : TensorMatrix g ℝ, ∃ F : Point3 g → TensorMatrix g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ heightSubmodule g, (DomainSizeBound (imagPartMatrix w) (imagPartMatrix w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Control B (imagPartMatrix w) →
    (Control μ y → Control (B ^ c * μ) (F w)) ∧ (Control μ (F w) → Control (B ^ c * μ) ((DomainSizeBound (imagPartMatrix w) (imagPartMatrix w) ^ 2) y))
def GramFactorFromInputs : Prop := coefficientNorm2 → heightComparison3 → StabilizerFixesCentralizerModLevel → CubicFactorIdentity → gramFH2
def ManyZerosConstruction : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y Z : ℝ),
  TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → Y ≤ Z → ∃ (v : TensorMatrix g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Control (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, IsSubalgebraAdmissible 𝔥 (τ false) ∧ IsCellProjection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def ManyZerosFromInputs : Prop := SpecialLieStructure → BlockLieProducts → AnalyticDiscDistortion → heightComparison3 → CellProjectionEstimates → ManyZerosConstruction
def VanishingPropagation : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B η : ℝ) (v : TensorMatrix g ℤ),
  StructuralData ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → TaggedSlotIndex (ρ false) A B → Control B v → ∀ τ ∈ 𝒯, Control B (hcLe2 (τ false)) →
  DomainSizeBound (hcLe2 (τ false)) (hcLe2 (τ false)) (toReal2 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, IsShortProduct A c γ →
    Control η ((DomainSizeBound (hcLe2 (act2 (ρ false γ).1 (τ false))) (hcLe2 (act2 (ρ false γ).1 (τ false))) ^ 2) (toReal2 v))) →
  ∀ τ' ∈ 𝒯, DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false)) (toReal2 v) = 0
def VanishingReduction : Prop := coefficientNorm2 → GramDeterminantBounds → LatticeSpanDenominatorBound → StabilizerFixesCentralizerModLevel → SpanCongruenceBound → GradedFamilyClosureStable → VanishingPropagation
def MainReduction3 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ),
  TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), IsSubalgebraAdmissible 𝔥 (τ false) ∧
    PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (τ' false)
def ReductionToMain : Prop := AnalyticUniformization.hLambdaBounds → LocalUniformization → BlockLieProducts → heightComparison3 → BoundedFrobeniusPrime → CellProjectionEstimates → ChainPropagationBound → gramFH2 → ManyZerosConstruction → VanishingPropagation → MainReduction3
def modularAction (α : Bool → SubFamily g) (τ : Bool → CoordinateFamily g) : Bool → CoordinateFamily g := fun j => act2 (α j).1 (τ j)
def TranslationCompatibility : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → SubFamily g),
    TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → TaggedIndex c₀ (fun j => conjHom (α j) (ρ j)) (modularAction α '' 𝒯) A (a.map (act5 (α false))) (modularAction α τ₀) (Y + 1)) ∧
  ∀ (α : SubFamily g), ∀ τ ∈ siegelProof g, (∀ Y, Small2 (act2 α.1 τ) Y → Small2 τ Y) ∧
    ∀ 𝔥, IsSubalgebraAdmissible 𝔥 τ → ∃ hPrime7, HasBoundedDuplicationModel (intToRat α.1) 𝔥 hPrime7 ∧ IsSubalgebraAdmissible hPrime7 (act2 α.1 τ)
def TranslationCompatibilityFromInputs : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → GramDeterminantBounds → LieDomainTransportByIsomorphism → ZeroEstimates → heightComparison3 → BoundedFrobeniusPrime → StabilizerFixesCentralizerModLevel → TranslationCompatibility
def TwistedCongruenceAlternative : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ) (α κ : SubFamily g) b 𝔥 N v
  (K : ℕ), TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (act2 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ siegelProof g → (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (act2 κ.1 b) → s true ≠ act2 κ.1 (s false) →
  Small2 (s false) (Y ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator →
    ∀ v' : TensorMatrix g ℤ, IsSpanQuotient K c fun γ =>
      placeDividesInt l (adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * κ * (ρ false γ)⁻¹))
def TwistedCongruenceFromInputs : Prop := GramDeterminantBounds → BlockLieProducts → heightComparison3 → StabilizerFixesCentralizerModLevel → SpanCongruenceBound → CellProjectionEstimates → QuadraticFieldExtensionBound → GradedFamilyClosureStable → hSizeBound8 → LieEnvelopeDimensionCondition → MainReduction3 → TranslationCompatibility → TwistedCongruenceAlternative
def SmallQuotientStatement : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ) (α : SubFamily g) (T : G) 𝔥 N v
  (K : ℕ), TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (act2 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (act2 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ false T).1 - 1) →
  Small2 (s false) (Y ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator →
    IsSpanQuotient K c fun γ => placeDividesInt l (adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1))
def FixedPointLiftFromInputs : Prop := GramDeterminantBounds → BlockLieProducts → heightComparison3 → StabilizerFixesCentralizerModLevel → SpanCongruenceBound → CellProjectionEstimates → QuadraticFieldExtensionBound → hVolumeBound → LieEnvelopeDimensionCondition → MainReduction3 → TranslationCompatibility → SmallQuotientStatement
def GeometryFromTransportAndInverse : Prop := AnalyticUniformization.hLambdaBounds → SiegelProductProjections → uniformHeightBound → TwistedCongruenceAlternative → SmallQuotientStatement → FinitenessStatement2

theorem assemble_reduction_inputs (hFirstCond : AnalyticUniformization.hOneLeJ) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hUniformization : AnalyticUniformization.PolynomialComplementConnected) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane)
    (hProjectionData : SiegelProductProjections) (weightedColumnBlocks : GradedFamilyAuxiliaryData) (exponent_arith_bound : ZeroEstimates) (haAux6 : AnalyticDiscDistortion) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime)
    (uniq : LiftUniqueness) (lift : ReductionImplication3) (hl : tracedHeight) (push : LiftingStatement5) (move : TracedHeightImplication) (additional_joint_input_proof : OrderDiscriminantBound) (root : TranscendenceStatement)
    (hUniformA : GenericJoinedTransferAssembly) (hUniformB : BallComplementPreconnectedDense) (hUniformC : LocalSectionJoinAssembly) (intMatrixCastLinearMap : FiberConnectivityAssembly) (stateAt : ProductModelCriterion) (two : principalModelReductionFromInputs) (scaleChain : mainImplication) (lemma_main : DiscChainEncodingAssembly)
    (short : MonodromyBoundedChainAssembly) (haLower2 : UpperHalfPlaneComparisonReduction) (wittVariables : HyperbolicityFromHeightBounds) (remaining_condition : CuspLimitReduction) (periodStatement : periodicCurveChain) (monoElt : HeightReductionImplication) (controlled_approx_of_same_point : LocalFibreComparisonReduction)
    (sep : TorsionReductionRigidity) (res : uniformDimensionWitnessBound) (hResidual3 : SmallParameterNonvanishing) (ind : InducedHomFamilyExists) (bp : ParameterSelectionReduction) (zilber_pink2 : TaggedIndexAssembly) : uniformHeightBound :=
  have _ := hFirstCond
  have hMove := move hl push
  zilber_pink2 hSum8 hStep53 hRecursiveBound exponent_arith_bound (intMatrixCastLinearMap hStep53 coveringMap_holds (hUniformA hUniformization additional_joint_input_proof root hMove) hUniformB (hUniformC hl additional_joint_input_proof))
    (short hSum8 coveringMap_holds exponent_arith_bound hMove (two exponent_arith_bound stateAt) (scaleChain exponent_arith_bound) (lemma_main hSum8 hStep53 uniq (lift analyticContinuation_holds))) gram_bound_holds ch
    (periodStatement hSum8 hStep53 gram_bound_holds (haLower2 haAux6 gram_bound_holds) wittVariables (remaining_condition haAux6 gram_bound_holds)) (monoElt hSum8 hStep53 analyticContinuation_holds uniq) (controlled_approx_of_same_point hSum8 hStep53 haAux6 gram_bound_holds) ind
    (bp additional_joint_input_proof sep res hResidual3) hProjectionData weightedColumnBlocks

theorem main_reduction_assembly (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (defectIdeal : LatticeIndexBound)
    (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hProjectionData : SiegelProductProjections) (zilber_pink2 : uniformHeightBound) (exponent_arith_bound : ZeroEstimates) (haAux6 : AnalyticDiscDistortion) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime)
    (nonvanishing_short_word : ShortWordNonvanishing) (exists_torsion_mul_eval_ne_zero : CommonNonvanishingElement) (pos : PositivityFromSlTwoFamily) (gram : LatticeSpanDenominatorBound) (gp : QuadraticExtensionFromExt) (t1 : StabilizerFixesCentralizerModLevel) (height_bound_of_growth_and_placement : SpanCongruenceAssembly) (hLiftCongr : GramTraceBound)
    (t2 : HodgeFormAssembly) (hEstimate13 : CellProjectionAssembly) (polyBounded_stabilizer_main : CommutatorDivisorAssembly) (pairing_mem_span_conj : GradedFamilyClosureAssembly) (r1 : MainImplication7) (r2 : evalReductionFromSupInf) (en : LieEnvelopeReduction) (hScaledBound : ThreeCirclesBound)
    (prop : ChainPropagationFromInputs) (ops : CubicFactorIdentity) (exists_point_coord : GramFactorFromInputs) (assemble_repeated_bound : ManyZerosFromInputs) (vanishingReduction2 : VanishingReduction) (hNormSmul : ReductionToMain) (conjugation_invariance : TranslationCompatibilityFromInputs)
    (oneUnitWitt : TwistedCongruenceFromInputs) (main_theorem4 : FixedPointLiftFromInputs) (interp : GeometryFromTransportAndInverse) : FinitenessStatement2 :=
  have s := height_bound_of_growth_and_placement t1
  have hTripleInput := t2 l1 t1
  have hAdSumTripleZero := hEstimate13 l1 exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity t1 hTripleInput
  have cg := polyBounded_stabilizer_main hLiftCongr hTripleInput hAdSumTripleZero
  have hAuxTriple := pairing_mem_span_conj l1 routing_lower_bound t1
  have hGramBound := gp (pos nonvanishing_short_word exists_torsion_mul_eval_ne_zero) gram
  have e := en l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal
  have n := hNormSmul hSum8 locUnif hBlock5 gram_bound_holds ch hAdSumTripleZero (prop haAux6 gram_bound_holds ch hScaledBound) (exists_point_coord l1 gram_bound_holds t1 ops) (assemble_repeated_bound overflow_le_bucket_capacity hBlock5 haAux6 gram_bound_holds hAdSumTripleZero)
    (vanishingReduction2 l1 routing_lower_bound gram t1 s hAuxTriple)
  have m := conjugation_invariance hSum8 hStep53 routing_lower_bound map_arithmeticAction2 exponent_arith_bound gram_bound_holds ch t1
  interp hSum8 hProjectionData zilber_pink2 (oneUnitWitt routing_lower_bound hBlock5 gram_bound_holds t1 s hAdSumTripleZero hGramBound hAuxTriple (r1 l1 t1 s hAdSumTripleZero cg hAuxTriple) e n m)
    (main_theorem4 routing_lower_bound hBlock5 gram_bound_holds t1 s hAdSumTripleZero hGramBound (r2 l1 t1 s hAdSumTripleZero cg) e n m)
end Siegel2.uniformHeightOrSubspace
