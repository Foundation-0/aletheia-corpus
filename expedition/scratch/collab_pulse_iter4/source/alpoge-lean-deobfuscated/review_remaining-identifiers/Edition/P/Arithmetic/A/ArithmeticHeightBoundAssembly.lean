/- Reading edition
Combines algebraic size estimates, growth conditions and height reductions to establish
the core bounds and derive further conclusions from placewise logarithmic Jacobian
estimates.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions

namespace ArithmeticCore.EffectiveTranscendence
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2

structure ArithmeticProofInputs : Prop where
  sizes : ProofSteps.TranscendenceBasisAlgSize
  derivation_step : ProofSteps.DerivativeUnitDrop
  fraction : ProofSteps.ValuationIntegralityCriterion
  power_relation : ProofSteps.ValuationPowerRelation
  descend : ProofSteps.ValuationDomination
  residue_step : ProofSteps.CoordinateValuationProps
  ramification_modulus2 : ProofSteps.DerivationIntegralityFromGenerator
  iterated_derivatives : ProofSteps.IteratedDerivatives
  det_criterion : ProofSteps.DerivationDetCriterion
  derivationExtension : EffectiveDerivationBounds.IntegralLogDerivCriterion fun _ _ _ _ => True
  ideal_sheaf_bound : IdealSheafHeightBounds.DivisorialPoleValuationExists
  base : IdealSheafHeightBounds.DivisorialOverNumberField
  closure : TensorValuationExtension.DerivationStatement
  productFormulaProperties : ProductFormulaProperties
  count : importedCharts.TruncatedCountProperties
  trdeg : TrdegOverRational
  basis : RationalDerivationBasis
  evaluation : PluriFormEvaluation
  basic : Size2.ElementaryAlgebraicSizeBounds
  monic : Size2.ScaledMonicRelationBound
  charpoly : Size2.CharacteristicPolynomialBound
  sizeEstimate : Size2.MonicRootAddMulBound
  sizeTransfer : Size2.AlgOfSizeFromScaledMonicRelation
  baseGrowth : FourPointHypotheses.GrowthIterationProperties
  root : Lang2.ImplicitDerivativeHeightBound (FourPointHypotheses.baseGrowth 0)^[9]
  height : QuotientHeightBound (FourPointHypotheses.baseGrowth 0)^[9]
  sized : SizedClosureProperties
  reg : GermBasicProperties
  regular : SizedMembershipOfGenerators
  transfer : AtlasAssembly.ValuationToNormLowerBound

structure TranscendenceReductionSteps : Prop where
  alg_of_size_finite_card_le2 : EffectiveTranscendence.BoundedAlgebraicElementCount
  transcendence : EffectiveTranscendence.ValuationPivot
  reductionBound5 : EffectiveTranscendence.ChangeOfTranscendenceBasis
  monicRelation3 : EffectiveTranscendence.EffectiveMonicRelation
  integralityTransfer2 : EffectiveTranscendence.IntegralityTransfer
  branchBound2 : EffectiveTranscendence.TrailingCoeffCriterion
  valuationJacobian : EffectiveTranscendence.ValuationJacobianBound
  derivationLift : EffectiveTranscendence.CriterionToClosureStep
  transcendentalStep : EffectiveTranscendence.TranscendentalStepExtension
  heightLemma : EffectiveTranscendence.TriangularModelConstruction
  localRegularity : EffectiveTranscendence.PoleClearingStep
  placewiseRegularity : EffectiveTranscendence.PlacewiseRegularityBound
  sizeLemma : EffectiveTranscendence.UnitPowerHeightStep
  countLemma : EffectiveTranscendence.LocalUnitHeightStep
  spanLemma : EffectiveTranscendence.LocalFormBoundStep
  basisSizeBound : EffectiveTranscendence.BasisSizeBound
  rankLemma : EffectiveTranscendence.SpecializedDivisorialStep
  lowDegreeStep : EffectiveTranscendence.IndependentSpecializationStep
  liftedPairHeights : EffectiveTranscendence.LiftedPairHeightBounds
  langVojta : EffectiveTranscendence.LiftedLangVojtaBounds
  growthLemma : EffectiveTranscendence.SpecializationHeightDichotomy
  denseLemma : EffectiveTranscendence.ArithmeticSizeBoundReduction
  approxLemma : EffectiveTranscendence.SizedElementClosure
  reductionLemma : EffectiveTranscendence.ShiftChainConditionReduction2
  preCutoff : EffectiveTranscendence.IterateTowerBound
  growthBase : EffectiveTranscendence.CutoffBoundOfGrowth
  conductorLemma : EffectiveTranscendence.SpecialisationPointExists
  descentLemma : EffectiveTranscendence.GermAssembly
  sharpMordell : EffectiveTranscendence.ExplicitPeriodBounds
  sharp_mordell_all_down : EffectiveTranscendence.TangentMinorDerivedBounds

theorem forward_step_of_iterate_gap {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → ShiftChainCondition a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    ForwardStep a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.pow_four_le x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem reduction_of_auxiliary_estimates (k : ArithmeticProofInputs) (p : TranscendenceReductionSteps) : IteratedShiftChainCondition :=
  p.reductionLemma k.baseGrowth (p.denseLemma k.basic k.monic k.charpoly k.sizeEstimate k.sizeTransfer) (p.approxLemma k.sized) k.root
    k.height

theorem regularity_of_iterated_growth (k : ArithmeticProofInputs) (p : TranscendenceReductionSteps) (a : ℕ) : BoundedFrameJacobianCriterion a (card_weightLevel_sqrt_growth a)^[99 ^ 2 * (2 * a + 1)] := by
  have pairModel_property := reduction_of_auxiliary_estimates k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → ForwardStep a (card_weightLevel_sqrt_growth a)^[i] (card_weightLevel_sqrt_growth a)^[j] := fun _ _ => forward_step_of_iterate_gap pairModel_property
  have tm := p.heightLemma _ _ (card_weightLevel_sqrt_growth a)^[99 * c] (pairModel_property 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.derivationLift k.derivationExtension p.alg_of_size_finite_card_le2 _ _ _ (st 1 99 one_pos le_rfl))
    (p.transcendentalStep p.alg_of_size_finite_card_le2 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.localRegularity k.closure k.det_criterion k.ideal_sheaf_bound p.transcendence _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem core_at_size_depth (k : ArithmeticProofInputs) (p : TranscendenceReductionSteps) (g : ℕ) : Core g (size (depth g)) := by
  have pairModel_property := reduction_of_auxiliary_estimates k p (g + 1)
  have bound := p.preCutoff g
  have hStepBase := regularity_of_iterated_growth k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound hStepBase
  have st : ∀ i j, 0 < i → 99 * i ≤ j → ForwardStep (g + 1) (card_weightLevel_sqrt_growth (g + 1))^[i] (card_weightLevel_sqrt_growth (g + 1))^[j] :=
    fun _ _ => forward_step_of_iterate_gap pairModel_property
  have re := fun j hj => p.reductionBound5 _ _ _ (st 1 j one_pos hj)
  have ge := p.monicRelation3 _ _ _ (st 1 99 one_pos le_rfl)
  have hFractionStep := p.integralityTransfer2 k.derivation_step k.fraction k.power_relation k.descend k.residue_step k.ramification_modulus2
    k.iterated_derivatives _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have hLiftStep := p.branchBound2 k.derivation_step k.det_criterion _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) hFractionStep
  have hDescentStep := p.valuationJacobian k.det_criterion _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) hLiftStep
  have la := fun j hj => p.sizeLemma k.productFormulaProperties _ _ _ (st (99 ^ 2 * c) j (by omega) hj) hStepBase
  have hBaseStep := fun j hj => p.basisSizeBound k.productFormulaProperties _ _ _ (st 1 j one_pos hj)
  have hMidStep := p.placewiseRegularity _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) hDescentStep
  have hFinalStep := p.countLemma k.productFormulaProperties _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) hMidStep
  have fa := p.spanLemma k.productFormulaProperties _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (hBaseStep _ (by omega))
    (la _ (by omega)) hFinalStep
  have hg := p.rankLemma k.productFormulaProperties k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (hBaseStep _ (by omega)) fa
  exact ⟨_, pairModel_property _ (by omega), hBaseStep _ (by omega), hg, p.lowDegreeStep _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem explicit_bounds (k : ArithmeticProofInputs) (p : TranscendenceReductionSteps)
    (h : GermLogJacobianPlaceSumBound (fun n β d => tangentMinorTowerBound (n + d) β) fun n β d L => L + tangentMinorTowerBound (n + d) β) :
    MainPeriodSpecializationBound ∧ MainSharpLangVojta ∧ MainDegreeAdjustedBound := by
  have good := p.descentLemma k.reg k.regular k.transfer p.alg_of_size_finite_card_le2 p.conductorLemma _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.sharp_mordell_all_down (p.growthBase k.baseGrowth)
  have lang := h₂ (p.langVojta k.sizes _ _ _ _ (core_at_size_depth k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.liftedPairHeights k.sizes _ _ _ _ (core_at_size_depth k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold MainSharpLangVojta ProofSteps.ImportedSharpLangVojtaWith at lang
  have hGrowthRes := p.growthLemma k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at hGrowthRes
  exact h₃ hGrowthRes

theorem bounds_of_parametric_jacobian_sum (k : ArithmeticProofInputs) (p : TranscendenceReductionSteps) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (auxiliarySizeBound2 g) = powerDegreeTowerBound g)
    (h : GermLogJacobianPlaceSumBound (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    MainPeriodBound ∧ MainLangBound ∧ MainProjectiveBound := by
  have good := p.descentLemma k.reg k.regular k.transfer p.alg_of_size_finite_card_le2 p.conductorLemma _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ powerDegreeTowerBound g * (d * (1 + Real.log d) ^ powerDegreeTowerBound g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.sharpMordell (p.growthBase k.baseGrowth)
  have lang := h₂ (p.langVojta k.sizes _ _ _ _ (core_at_size_depth k p) nonneg good)
  refine ⟨h₁ (p.liftedPairHeights k.sizes _ _ _ _ (core_at_size_depth k p) nonneg good), lang, ?_⟩
  unfold MainLangBound at lang
  have hGrowthRes := p.growthLemma k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at hGrowthRes
  exact h₃ hGrowthRes

end ArithmeticCore.EffectiveTranscendence
