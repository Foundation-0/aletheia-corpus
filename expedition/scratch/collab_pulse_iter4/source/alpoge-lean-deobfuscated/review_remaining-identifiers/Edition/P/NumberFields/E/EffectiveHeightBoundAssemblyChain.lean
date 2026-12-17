/- Reading edition
Packages number field height facts and states the reduction steps from prime selection to
effective height bounds, then combines them to show the final iterated bound function
yields effective height bounds.
-/

import P.Vojta.T.TopLevelAssemblyOfImportedInputs
import P.NumberFields.E.ExplicitHeightReductionStatements

namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open ArithmeticCore.V
open ArithmeticCore.V.Vojta (Good jump2 Lift IteratedLift HoldsAbove RegularStateReduction QuotientHeightBoundOfLift TangentBoundsOfLift)

def ModelRelationOfPrimeSelection : Prop := ∀ G G', IteratedLift 3 G G' → nonzeroVanishingBound G → ImportedModelRelationBound G'
def DescentAlternativesOfModelRelation : Prop := ∀ G G', IteratedLift 1 G G' → HoldsAbove G Vojta.Size2.BoxEstimates → HoldsAbove G ImportedModelRelationBound → RegularStateDescentAlternatives G'
def TangentExceptionOfStateDescent : Prop := ∀ G G', IteratedLift 2 G G' → RegularStateReduction G → RegularStateDescentAlternatives G → TangentExceptionalBound G'
def HeightBoundsOfTangentException : Prop := ∀ G G', IteratedLift 1 G G' → HoldsAbove G Vojta.Size2.BoxEstimates → HoldsAbove G TangentExceptionalBound → EffectiveHeightBounds2 G'

structure ArithmeticTransferInputs : Prop where
  transferCost : heightScaleProperties
  remainder : boundedIntegralRemainder
  denominator : IntegralScalingEstimates
  cancel : largeNormTranslate
  derivAtRoot : differentDenominatorBound
  smallElement : AuxiliaryBounds4
  dominating : dominatingIntegralCombination
  place : integralChartClearing
  choice : AuxiliaryTowerChoice

open Vojta.TransferCertificate in
theorem analytic_inputs_assembly (f : ArithmeticTransferInputs) (jump_iterate_property : UniformSelection.SplitGadget.QuantitativeInputs) (generic2 : PeriodRepresentation.CoordinateExistence) (fixed : WittConstruction.ApproxFixedPointExists)
    (polynomial_root_lifting : WittConstruction.PolynomialRootLifting) (clear : WittConstruction.HomogeneousClearing) (hUnramified : AuxiliaryTower.frameConstructionStatement)
    (witt_auxiliary_poly_exists_of_prime : ∀ (p : ℕ) [Fact p.Prime], UniformSelection.Approximation3.ChartTreeReductionBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (height : QuotientHeightBoundOfLift)
    (hLiftedHeight : liftedSpecializationHeightBound) (hMergeInput2 : quantitativeWittMembershipBound) (jacobianMatrix : DegreeOneQuotientStep)
    (input : specializationToDegreeOneMembership) (hHenselStep : henselRootWeightStep) (trace : powerSumMembershipStep) (weights : powerSumPolynomialStep)
    (base : powerSumAuxiliaryStep) (three_step_transfer : auxiliaryWittTransferStep) (hFixedLift : perturbationFamilyStep) (taylor : derivativeCoordStabilityStep)
    (elimination_bounds_of_lift : derivativeIdealLiftStep) (family : derivativeShiftCoordStep) (Lemmas2 : projectiveActionStep)
    (classes : auxiliaryFromLabelsStep) (count : BoundedLabelCountOfLift) (forms2 : labelFamilyEffectiveStep) (wide : primeSelectionStep)
    (short : IntegralApproximationOfRemainder) (algebra : ExplicitInequalities2.productChainToMultipointVanishing) (vanishingToRelation : ExplicitInequalities2.vanishingToModularRelation)
    (decomposition2 : quotientHeightStep) (merge : ExplicitInequalities2.residueToUnitAdjustment) (diagonalStep : ExplicitInequalities2.DegreeOneTransferOfAuxiliaryBounds)
    (lifts : ExplicitInequalities2.PeriodTransferOfLevelDownwardClosure) (cover : ExplicitInequalities2.AllDegreesTransferOfDegreeOne) (formula : ExplicitInequalities2.labelHeightAlgebraicityStep)
    (gate : importedModelRelationStep) : ModelRelationOfPrimeSelection := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have wi := h₀.holds_above_succ_of_lift 0 fun _ h => wide f.transferCost _ _ h hc
  have al := h₀.holds_above_succ_of_lift 0 fun _ h => algebra jump_iterate_property _ _ h
  have sp := h₀.holds_above_succ_of_lift 0 fun _ h => hLiftedHeight _ _ h
  have sh := h₀.holds_above_succ_of_lift 0 fun _ h => short f.derivAtRoot f.remainder _ _ h
  have st := h₀.holds_above_succ_of_lift 1 fun _ h => vanishingToRelation f.transferCost f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.holds_above_jump_of_iterated_lift fun _ h => hHenselStep _ _ h
  have ws := h₁.holds_above_jump_of_iterated_lift fun _ h => weights _ _ h
  have el := h₁.holds_above_jump_of_iterated_lift fun _ h => elimination_bounds_of_lift clear _ _ h
  have he := h₂.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have hRegularLift := h₂.holds_above_succ_of_lift 0 fun _ h => hMergeInput2 jump_iterate_property _ _ h
  have hStageOne := h₂.holds_above_succ_of_lift 1 fun _ h => decomposition2 f.transferCost _ _ h (hRegularLift.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have hMerge := h₂.holds_above_succ_of_lift 0 fun _ h => merge f.smallElement f.dominating f.place _ _ h
  have hPrep := h₂.holds_above_succ_of_lift 0 fun _ h => jacobianMatrix _ _ h
  have hInput := h₂.holds_above_succ_of_lift 0 fun _ h => input jump_iterate_property _ _ h (sp.at h₂ 0)
  have hStageTwo := h₂.holds_above_succ_of_lift 2 fun _ h =>
    diagonalStep f.transferCost f.denominator _ _ h (hStageOne.at h₂ 2) (hMerge.at h₂ 2) (hPrep.at h₂ 2) (hInput.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.holds_above_succ_of_lift 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have hBase := h₂.holds_above_succ_of_lift 0 fun _ h => base _ _ h
  have fd := h₂.holds_above_succ_of_lift 1 fun _ h => three_step_transfer generic2 _ _ h (tr.at h₂ 1)
  have pf := h₂.holds_above_succ_of_lift 3 fun _ h => cover f.transferCost lifts _ _ h (ws.at h₂ 3) (hBase.at h₂ 3) (fd.at h₂ 3) (hStageTwo.at h₂ 3)
  have hFixed := h₂.holds_above_succ_of_lift 0 fun _ h => hFixedLift fixed polynomial_root_lifting _ _ h
  have ta := h₂.holds_above_succ_of_lift 1 fun _ h => taylor clear _ _ h (hFixed.at h₂ 1)
  have fa := h₂.holds_above_succ_of_lift 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.holds_above_succ_of_lift 0 fun _ h => Lemmas2 _ _ h
  have cc := h₂.holds_above_succ_of_lift 0 fun _ h => classes _ _ h
  have cn := h₂.holds_above_succ_of_lift 0 fun _ h => count _ _ h
  have hUnitLift := h₂.holds_above_succ_of_lift 1 fun _ h => forms2 hUnramified witt_auxiliary_poly_exists_of_prime _ _ h (un.at h₂ 1)
  have cf := h₂.holds_above_succ_of_lift 4 fun _ h => formula f.transferCost _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.holds_above_succ_of_lift 5 fun _ h => gate f.transferCost f.choice _ _ h (hUnitLift.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Vojta.Field in
theorem frame_specialization_assembly (additionLawsExistIff : heightRecursionProperties) (transferCost : heightScaleProperties) (dual : DualDerivationsExist) (hDualDerivations : LogJacobianBounds.DualDerivationsExist2)
    (ext : LogJacobianBounds.DerivationBasisExtensionality) (hIntersection : LogJacobianBounds.LogJacobianRatioIntegrality) (minor : LogJacobianBounds.NonzeroLogJacobianMinor)
    (auxiliary : Derivations2.NonsingularColumnExchange) (free : Derivations2.IndependentRelationsSpecialize) (covers : Derivations2.FrameRelationsSpecialize)
    (identities : Derivations2.FrameIdentitiesSpecialize) (compare : SmallHeight.numberFieldTransferStatement) (height : QuotientHeightBoundOfLift)
    (tangent : TangentBoundsOfLift) (lift : charZeroPolynomialStatement) (etale : JacobianStatement) (hEtaleAux : SumProductLiftingStatement)
    (basis : TangentBasisOfDualDerivations) (point : BoundedQuotientSpecialization) (independence : SpecialisedHeightBoundOfLift) (deriv : DerivationSizeTransferStatement)
    (generator : BoundedMonicRelationStatement) (exchange : LogJacobianComparisonStatement) (tree : ExchangeTreeOfColumnExchange)
    (model : FieldModelConstructionStatement) (choice : BasisExtensionOfDualDerivations) (root : IntegralLabelHeightStatement) (contraction : JacobianComparisonOfIntegralBound)
    (gate : ExplicitInequalities2.FrameRelationOfImportedModel) (relation : ExplicitInequalities2.EmbeddedRelationOfFrameRelation) (step : ExplicitInequalities2.FieldReductionOfFrameEstimates) : DescentAlternativesOfModelRelation := by
  intro G G' hG (la : HoldsAbove G^[99 ^ 0] _) (sizeLogCost : HoldsAbove G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => tangent _ _ h
  have hDualLift := h₀.holds_above_succ_of_lift 0 fun _ h => hEtaleAux dual lift etale _ _ h (la.at h₀ 0)
  have hPointHolds := h₀.holds_above_succ_of_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have hQuotDet2 := h₀.holds_above_succ_of_lift 1 fun _ h => independence _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.holds_above_succ_of_lift 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.holds_above_succ_of_lift 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.holds_above_succ_of_lift 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have hModel := h₀.holds_above_succ_of_lift 1 fun _ h =>
    model free covers identities (tree auxiliary) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.holds_above_succ_of_lift 2 fun _ h => gate transferCost _ _ h (la.at h₀ 2) (hModel.at h₀ 2) (sizeLogCost.at h₀ 2)
  have hRoot := h₀.holds_above_succ_of_lift 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.holds_above_succ_of_lift 1 fun _ h =>
    contraction (choice hDualDerivations ext) hIntersection minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (hRoot.at h₀ 1)
  have sr := h₀.holds_above_succ_of_lift 3 fun _ h => relation additionLawsExistIff compare _ _ h (la.at h₀ 3) (hQuotDet2.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.holds_above_succ_of_lift 4 fun _ h => step additionLawsExistIff (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (hDualLift.at h₀ 4) (hPointHolds.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem tangent_exception_of_state_descent (additionLawsExistIff : heightRecursionProperties) (bounds2 : Vojta.GrowthClosureProperties) (level : RecursiveStepOfRegularDescent) (final : TangentExceptionOfRecursiveStep) :
    TangentExceptionOfStateDescent := fun G _ h next step =>
  final additionLawsExistIff _ _ ((bounds2 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level additionLawsExistIff G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem sum_product_inputs_assembly (additionLawsExistIff : heightRecursionProperties) (dual : DualDerivationsExist) (ext : LogJacobianBounds.DerivationBasisExtensionality) (le : SmallHeight.PlaceLogJacobianBound)
    (euler : CenteredGaussianCombinations.IsCenteredGaussian) (sum : importedCharts.HeightBoundFromLocalEstimates) (count : importedCharts.TruncatedCountProperties)
    (height : QuotientHeightBoundOfLift) (tangent : TangentBoundsOfLift) (point : Vojta.Field.BoundedQuotientSpecialization)
    (independence : Vojta.Field.SpecialisedHeightBoundOfLift) (slot_optional_label_card_le : Vojta.ExplicitBoundsAndTwoVarietyInputs.FrameHeightBoundOfLift)
    (homogenizeOn : Vojta.ExplicitBoundsAndTwoVarietyInputs.SystemExceptionOfBoundaryException) (zero : Vojta.ExplicitBoundsAndTwoVarietyInputs.HomogeneousRelationsOfBoxEstimates) (forms2 : Vojta.ExplicitBoundsAndTwoVarietyInputs.MapHeightOfHomogeneousRelations)
    (bounds2 : Vojta.ExplicitBoundsAndTwoVarietyInputs.PeriodChartBoundOfBoxEstimates) (frames : TangentBoundOfLocalEstimates) (quot : QuotientJacobianOfTangentBound) (normal : SystemHeightOfFrameBounds)
    (auxiliaryValue2 : EliminationOfSystemHeight) (pairing_radical_bound : TupleHeightOfQuotientJacobian) (core8 : HomogeneousBoundOfElimination) (field : SpecializedJacobianOfTangentBound)
    (hStepInput8 : DualPeriodHeightOfChartBounds) (periodBounds_simplify : PeriodHeightOfDualBasisBound) : HeightBoundsOfTangentException := by
  intro G G' hG (la : HoldsAbove G^[99 ^ 0] _) (binaryEncode : HoldsAbove G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.holds_above_succ_of_lift 0 fun _ h => height _ _ h
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => tangent _ _ h
  have hPointHolds := h₀.holds_above_succ_of_lift 0 fun _ h => point _ _ h (la.at h₀ 0)
  have hQuotDet2 := h₀.holds_above_succ_of_lift 1 fun _ h => independence _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.holds_above_succ_of_lift 1 fun _ h => frames additionLawsExistIff le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (binaryEncode.at h₀ 1)
  have hQuot := h₀.holds_above_succ_of_lift 2 fun _ h => quot additionLawsExistIff _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.holds_above_succ_of_lift 0 fun _ h => slot_optional_label_card_le _ _ h
  have ho := h₀.holds_above_succ_of_lift 0 fun _ h => homogenizeOn _ _ h
  have nb := h₀.holds_above_succ_of_lift 3 fun _ h => normal additionLawsExistIff euler _ _ h (hQuot.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.holds_above_succ_of_lift 4 fun _ h => auxiliaryValue2 additionLawsExistIff _ _ h (nb.at h₀ 4)
  have hRadical := h₀.holds_above_succ_of_lift 3 fun _ h => pairing_radical_bound additionLawsExistIff _ _ h (hQuot.at h₀ 3)
  have nz := h₀.holds_above_succ_of_lift 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have hNonzero := h₀.holds_above_succ_of_lift 1 fun _ h => forms2 _ _ h (nz.at h₀ 1)
  have hy := h₀.holds_above_succ_of_lift 5 fun _ h => core8 additionLawsExistIff _ _ h (hNonzero.at h₀ 5) (ga.at h₀ 5)
  have hField := h₀.holds_above_succ_of_lift 2 fun _ h => field additionLawsExistIff _ _ h (la.at h₀ 2) (hQuotDet2.at h₀ 2) (fr.at h₀ 2)
  have hLambda := h₀.holds_above_succ_of_lift 0 fun _ h => bounds2 _ _ h (la.at h₀ 0)
  have hStageThree := h₀.holds_above_succ_of_lift 3 fun _ h =>
    hStepInput8 additionLawsExistIff sum count _ _ h (la.at h₀ 3) (hPointHolds.at h₀ 3) (hLambda.at h₀ 3) (hField.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (hRadical.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    periodBounds_simplify dual ext _ ((hStageThree.next h₀) _ hG.2)⟩

theorem assemble_effective_height_bounds (additionLawsExistIff : heightRecursionProperties) (bounds2 : Vojta.GrowthClosureProperties) (base : PrimeSelectionGrowthOfVanishing) (next : Vojta.StateReductionOfLift)
    (size : Vojta.SizeBoundsOfThreeJumps) (gate : ModelRelationOfPrimeSelection) (step : DescentAlternativesOfModelRelation) (sectionFamily_exists : TangentExceptionOfStateDescent) (effective_height_results : HeightBoundsOfTangentException) {B : ℕ → ℕ}
    (hBase47 : nonzeroVanishingBound B) : EffectiveHeightBounds2 (importedVojtaBound B) := by
  obtain ⟨h₀, hc⟩ := base additionLawsExistIff B hBase47
  unfold importedVojtaBound
  generalize importedBaseBound B = G at h₀ hc
  have up : ∀ i j, IteratedLift i G (jump2^[i + j] G) := (bounds2 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Good (jump2^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (bounds2 _ ih).2.2.1
  have mid : ∀ i j, IteratedLift j (jump2^[i] G) (jump2^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : RegularStateDescentAlternatives (jump2^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : RegularStateReduction (jump2^[4] G) := next _ _ ((bounds2 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact effective_height_results _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => sectionFamily_exists _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
