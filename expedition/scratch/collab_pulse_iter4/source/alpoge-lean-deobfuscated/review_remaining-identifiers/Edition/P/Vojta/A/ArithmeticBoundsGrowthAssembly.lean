/- Reading edition
Combines counting prerequisites and local estimates through successive growth function
jumps to derive row transform bounds, cutoff estimates, tangent exceptionalness, and three
arithmetic inequalities.
-/

module
public import P.Vojta.T.TopLevelAssemblyOfImportedInputs
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions

@[expose] public section

namespace ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs SubstMap HeightTransfer2 stages2 Main9 Compatibility
variable {G : ℕ → ℕ}

def Inputs (G : ℕ → ℕ) : Prop := Size2.BoxEstimates G ∧ Size2.BoundedLinearSystemSolution G ∧ QuotientHeightBound G ∧ TangentUniquenessAndQuotientBounds G ∧ ChartTransferStatement G ∧
  ChartLiftStatement G ∧ LabelHeightStatement G ∧ finiteFamilyBounds G ∧ finiteSetHeightStatement G ∧ PeriodChartSpecializationBound G

def InputsOfFourfoldLift : Prop := ∀ G G', IteratedLift 4 G G' → EffectivePrimeSelectionBound G → Inputs G'

def Local2 (G : ℕ → ℕ) : Prop := Inputs G ∧ PlaceResidueProperties G ∧ IndependentExtensionExists G ∧ SumProductReductionStep G ∧ BoundedDerivationFacts G ∧
  LocalVolumeFacts G ∧ BracketBasisExistence G ∧ VolumeExcessExtensionMonotone G ∧ ContactApproximationTransfer G ∧ SmallCombinationOrRowTransform G ∧
  FirstIntegralCriterion G ∧ FirstIntegralHeightBound G ∧ SimpleRootTowerLift G ∧ TowerPlaceSumComparison G ∧ UniformKernelSeriesExpansion G ∧ KernelSeriesPlaceSumBound G

def CombinedArithmeticBounds (G : ℕ → ℕ) : Prop := DegreeBoundStatement G G ∧ EffectiveHeightBound G G ∧ chartBoundsStatement G G

structure CountingPrerequisites : Prop where
  dual : DualDerivationsExist
  hDualDerivations : LogJacobianBounds.DualDerivationsExist2
  ext : LogJacobianBounds.DerivationBasisExtensionality
  expansion : AbcCriteria.Assumptions2.DerivationBasisExpansion
  selectedPrime2 : AbcCriteria.Assumptions2.DualDerivationEmbeddingCompatibility
  primeDivisors : AbcCriteria.Assumptions2.RationalFinitePlacePrimeEquivalence
  slot_optional_label_card_le : AbcCriteria.stages2.ProductFormulaProperties
  bracket : AbcCriteria.DerivationIndependence
  jacobianMatrix : AbcCriteria.DerivationRankStatement
  short : AbcCriteria.PadicMatrixStatement
  wronskian : AbcCriteria.Main9.WronskianCriterion2
  simple : TensorValuationExtension.valuationSubringPrinciple
  separatedRootCoeffBound : TensorValuationExtension.valuationRootStatement
  nearestRootCriticalPoint : TensorValuationExtension.ValuationSubringEstimate
  closure : TensorValuationExtension.DerivationStatement
  above : AbcCriteria.Compatibility.FinitePlaceRamificationDiscriminantBounds
  rankOne : AbcCriteria.Compatibility.NonarchimedeanDetRankOneUpdateBound
  compare : SmallHeight.numberFieldTransferStatement
  le : SmallHeight.PlaceLogJacobianBound
  sum : importedCharts.HeightBoundFromLocalEstimates
  count : importedCharts.TruncatedCountProperties
  etale : JacobianStatement
  tangent : CharZeroFieldReduction

structure LocalEstimatePrerequisites : Prop where
  mono : AdmissibleSpecializationTransfer
  values : ResidueBoundsFromBoxEstimates
  lift : RegularSystemExtension
  cut : RegularSystemDerivativeElimination
  chart2 : DifferentialExtensionFromLift
  next : SumProductReductionFromElimination
  kernel : BoundedKernelVectorOfQuotientHeight
  relative : RegularPointHeightFromSmallSolutions
  push : AuxPolynomialTransferStep
  alg_of_size_finite_card_le2 : AlgebraicSizeCountReduction
  root : HeightTransferFromBoxEstimates
  minpoly : MinimalPolynomialSizeReduction
  logDeriv6 : AlgebraicDerivativeGrowthReduction
  factor : GeneratorFactorizationReduction
  simple : TranscendentalExtensionReduction
  extend : GlobalDerivationExtensionReduction
  transfer : AbsoluteValueTransferReduction
  hWeightRelation2 : UnitPreferredMaximizer
  primal : LocalLogJacobianReduction
  expansion : KernelSeriesExpansionReduction
  pivot : PivotNormalizationStatement
  bounds2 : DeterminantBoundsStatement
  productFormula : LimitInequalityStep
  bridge : BoundedDerivationStatement
  limitData : LocalVolumeStatement
  symmetricTowerExcess : ExtensionMonotoneStep
  jacobianMatrix : BracketBasisStatement
  auxiliary_structure_of_components : ContactApproximationReduction
  level : ExistsRepresentingFamily
  dichotomy : SmallCombinationOrRowTransformReduction
  commuting : CommutingFrameStep
  wronskian : WronskianCriterionStep
  cmFieldPropertiesProof : IteratedSizeStep
  support6 : FirstIntegralsDichotomyStep
  degree : MonomialModelStep
  siegelProof : SiegelVanishingStep
  edges2 : VolumeUpperBoundStep
  unitEdge : LocalDerivativeVolumeStep
  leading : LeadingTermLeibnizIdentity
  order : VanishingOrderStep
  preliminary_hypotheses : FirstIntegralsFromRowTransformsStep
  hDualDerivations : DerivationDetCriterionStep
  split : JacobianComparisonStep
  gate : JacobianDefectSumStep
  quotient : LocalVolumeComparisonStep
  space : GlobalHeightBoundReduction
  expTower : SimpleRootTowerLiftReduction
  residue2 : TowerPlaceSumComparisonReduction
  sum : KernelSeriesPlaceSumReduction

structure GlobalReductionPrerequisites : Prop where
  level : RationalPairDescentOfExtensionAndReduction
  adjoin : RationalExtensionReduction
  places : DerivationFrameExtensionReduction
  height : HeightCombinationStatement
  mono : SubsetBoundFromExtension
  step : RankReductionStep
  symmetricTowerExcess : SymmetricTowerExcessBoundInductionStep
  free : CoordinateRowTransformBoundReduction
  diagonalIteratedJump : CoordinateRowTransformBoundOfIteratedJump
  pole : RationalRowTransformReduction
  expTower : CutoffBoundOfGrowth
  base : ExistsUniversallyAdmissibleSpecialization
  minpoly : MinpolyCoefficientHeightBound
  exceptional3 : TangentExceptionalnessOfCutoff
  frames : TangentSumOfExceptionalness
  quot : RationalTangentSumOfTangentSum
  pairing_radical_bound : TupleHeightOfRationalTangentSum
  field : PairPlaceSumOfTangentSum
  hStepInput8 : PeriodHeightOfPairPlaceSum
  periodBounds_simplify : PeriodHeightOfAdmissibleCase

theorem local_of_inputs_four_jumps (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (h₀ : Good G) (polynomial_input : HoldsAbove G^[99 ^ 0] Inputs) :
    HoldsAbove (jump2^[4] G) Local2 := by
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have h₃ := h₂.jump2
  have hLabelCard := s.productFormula k.slot_optional_label_card_le
  have wr := s.wronskian k.wronskian
  have va := h₀.holds_above_succ_of_lift 0 fun _ h => s.values _ _ h (polynomial_input.at h₀ 0).1 (polynomial_input.at h₀ 0).2.2.1
  have ch := h₀.holds_above_succ_of_lift 0 fun _ h => s.chart2 k.dual s.lift k.etale _ _ h (polynomial_input.at h₀ 0).1
  have hNext := h₀.holds_above_succ_of_lift 0 fun _ h => s.next s.cut _ _ h (polynomial_input.at h₀ 0).2.2.1
  have ke := h₀.holds_above_succ_of_lift 0 fun _ h => s.kernel _ _ h (polynomial_input.at h₀ 0).2.2.1
  have hRelative := h₀.holds_above_succ_of_lift 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.holds_above_succ_of_lift 2 fun _ h => s.push k.hDualDerivations k.expansion _ _ h (polynomial_input.at h₀ 2).1 (va.at h₀ 2) (hRelative.at h₀ 2)
  have ce := h₀.holds_above_succ_of_lift 0 fun _ h => s.alg_of_size_finite_card_le2 _ _ h
  have hRoot := h₀.holds_above_succ_of_lift 0 fun _ h => s.root _ _ h (polynomial_input.at h₀ 0).1
  have mp := h₀.holds_above_succ_of_lift 0 fun _ h => s.minpoly _ _ h (polynomial_input.at h₀ 0).1
  have fa := h₀.holds_above_succ_of_lift 1 fun _ h => s.factor _ _ h (polynomial_input.at h₀ 1).1 (hRoot.at h₀ 1)
  have hSimple := h₀.holds_above_succ_of_lift 2 fun _ h => s.simple k.hDualDerivations _ _ h (polynomial_input.at h₀ 2).1 (ce.at h₀ 2) (hRoot.at h₀ 2) (fa.at h₀ 2)
  have hTransfer := h₀.holds_above_succ_of_lift 0 fun _ h => s.transfer _ _ h (polynomial_input.at h₀ 0).1 (polynomial_input.at h₀ 0).2.2.2.2.2.2.1
  have hPivot := h₀.holds_above_succ_of_lift 0 fun _ h => s.pivot _ _ h
  have hPivotStep := h₀.holds_above_succ_of_lift 1 fun _ h => s.bounds2 _ _ h (hPivot.at h₀ 1)
  have de := h₀.holds_above_succ_of_lift 0 fun _ h => s.bridge k.expansion _ _ h (polynomial_input.at h₀ 0).1 (polynomial_input.at h₀ 0).2.1
  have hFirstLift := h₀.holds_above_succ_of_lift 1 fun _ h => s.limitData k.slot_optional_label_card_le k.expansion _ _ h (polynomial_input.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have hProfileE := h₀.holds_above_succ_of_lift 2 fun _ h =>
    s.symmetricTowerExcess k.expansion k.ext hLabelCard _ _ h (polynomial_input.at h₀ 2).1 (de.at h₀ 2) (hFirstLift.at h₀ 2) (hPivotStep.at h₀ 2).2.2
  have cs := h₀.holds_above_succ_of_lift 1 fun _ h => s.jacobianMatrix k.expansion k.bracket k.jacobianMatrix _ _ h (polynomial_input.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.holds_above_succ_of_lift 2 fun _ h => s.auxiliary_structure_of_components k.slot_optional_label_card_le hLabelCard k.bracket _ _ h (polynomial_input.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (hFirstLift.at h₀ 2) (hPivotStep.at h₀ 2).1 (hPivotStep.at h₀ 2).2.1
  have hDichotomy7 := h₀.holds_above_succ_of_lift 2 fun _ h => s.dichotomy k.slot_optional_label_card_le k.short _ _ h (polynomial_input.at h₀ 2).1 (de.at h₀ 2) (hFirstLift.at h₀ 2)
  have hCommuting := h₀.holds_above_succ_of_lift 1 fun _ h => s.commuting k.expansion _ _ h (polynomial_input.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.holds_above_succ_of_lift 1 fun _ h => s.degree _ _ h (polynomial_input.at h₀ 1).1 (de.at h₀ 1)
  have hDegStep := h₀.holds_above_succ_of_lift 2 fun _ h => s.siegelProof _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have hLevelStep := h₀.holds_above_succ_of_lift 2 fun _ h => s.edges2 k.slot_optional_label_card_le hLabelCard _ _ h (hFirstLift.at h₀ 2)
  have fd := h₀.holds_above_succ_of_lift 0 fun _ h => s.hDualDerivations k.hDualDerivations k.expansion _ _ h (polynomial_input.at h₀ 0).1
  have sd := h₀.holds_above_succ_of_lift 0 fun _ h => s.split k.expansion _ _ h (polynomial_input.at h₀ 0).1
  have sg := h₀.holds_above_succ_of_lift 3 fun _ h => s.gate s.mono k.dual k.selectedPrime2 k.primeDivisors _ _ h (polynomial_input.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (polynomial_input.at h₀ 3).2.2.2.2.1
  have hDualHolds := h₀.holds_above_succ_of_lift 1 fun _ h => s.expTower k.dual k.ext s.lift _ _ h (polynomial_input.at h₀ 1).1 (hRoot.at h₀ 1)
  have cf := h₀.holds_above_succ_of_lift 0 fun _ h =>
    s.residue2 k.dual k.ext k.compare _ _ h (polynomial_input.at h₀ 0).1 (polynomial_input.at h₀ 0).2.2.1 (polynomial_input.at h₀ 0).2.2.2.2.2.1
  have hbStep := h₀.holds_above_succ_of_lift 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have hLift := h₁.holds_above_jump_of_iterated_lift fun _ h => s.logDeriv6 k.simple k.separatedRootCoeffBound k.nearestRootCriticalPoint _ _ h ((polynomial_input.next h₀).at h₁ 0).1
    ((hRoot.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.holds_above_jump_of_iterated_lift fun _ h => s.cmFieldPropertiesProof _ _ h (polynomial_input.at h₀ 0).1
  have i₁ := polynomial_input.next h₀
  have io := h₁.holds_above_succ_of_lift 0 fun _ h => s.support6 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have hLevel := h₁.holds_above_succ_of_lift 0 fun _ h => s.unitEdge k.slot_optional_label_card_le s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((hFirstLift.next h₀).at h₁ 0) (wo.at h₁ 0)
  have hOrder := h₁.holds_above_succ_of_lift 1 fun _ h => s.order k.slot_optional_label_card_le s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((hFirstLift.next h₀).at h₁ 1) (wo.at h₁ 1) (hLevel.at h₁ 1)
  have two : ∀ {P i}, HoldsAbove G^[99 ^ i] P → i ≤ 99 → HoldsAbove (jump2 (jump2 G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, HoldsAbove G^[99 ^ i] P → i ≤ 99 → HoldsAbove (jump2 (jump2 (jump2 G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.holds_above_jump_of_iterated_lift fun _ h => s.preliminary_hypotheses wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two hFirstLift (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two hCommuting (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two hDegStep (by norm_num)).at h₂ 0) ((two hLevelStep (by norm_num)).at h₂ 0) ((hOrder.next h₁).at h₂ 0)
  have ex := h₂.holds_above_jump_of_iterated_lift fun _ h => s.extend _ _ h (hLift.at h₂ 0) ((two hSimple (by norm_num)).at h₂ 0)
  have le := h₂.holds_above_succ_of_lift 0 fun _ h => s.expansion k.ext k.closure s.hWeightRelation2 _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (hLift.at h₂ 0) ((two hTransfer (by norm_num)).at h₂ 0)
  have lp := h₃.holds_above_succ_of_lift 0 fun _ h => s.primal k.hDualDerivations k.ext k.closure s.hWeightRelation2 _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three hTransfer (by norm_num)).at h₃ 0)
  have lq := h₃.holds_above_succ_of_lift 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three hFirstLift (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have hSpaceHolds := h₃.holds_above_succ_of_lift 2 fun _ h => s.space s.mono k.slot_optional_label_card_le _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three hFirstLift (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, HoldsAbove G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four polynomial_input (by norm_num), four va (by norm_num), four ch (by norm_num), four hNext (by norm_num),
    four de (by norm_num), four hFirstLift (by norm_num), four cs (by norm_num), four hProfileE (by norm_num), four cg (by norm_num),
    four hDichotomy7 (by norm_num), (al.next h₃) _ hG, (hSpaceHolds.next h₃) _ hG, four hDualHolds (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four hbStep (by norm_num)⟩

theorem bounded_extension_of_local (t : GlobalReductionPrerequisites) (h : Good G) (loc : HoldsAbove G Local2) : RationalExtensionExistence (jump2 G) (jump2^[3] G)^[99 ^ 0] :=
  have l := loc _ h.le_jump
  t.adjoin _ (jump2^[2] G) _ ⟨h.jump_iterate_step_bounded 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.jump2, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem two_stage_lift_of_iterate_bound (h : Good G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (jump2^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    TwoStageLift G (jump2 G) (jump2^[3] G)^[99 ^ i] G' :=
  ⟨IteratedLift.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.jump_iterate_mono 1 2 b).trans ((h.jump_iterate_step_bounded 3).projective_bound_le_discr_factor (Nat.zero_le i) b), (h.jump_iterate_step_bounded 3).lift_of_iterate_bound i hG⟩

theorem row_transform_of_local (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (t : GlobalReductionPrerequisites) (h : Good G) (loc : HoldsAbove G Local2) :
    HoldsAbove (diagonalIteratedJump G) fun G' => CoordinateRowTransformBound G' fun _ => True := by
  have step : ∀ {G}, Good G → HoldsAbove G Local2 → RankReductionOfSmallCombination G (jump2^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, hFirstLift, cs, hProfileE, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.places k.expansion k.ext) (t.height k.slot_optional_label_card_le) s.level _ _ _ _ (two_stage_lift_of_iterate_bound h 0 fun _ => le_rfl)
      la he va de hFirstLift cs hProfileE cg (bounded_extension_of_local t h loc)
  have top : ∀ n b, (jump2^[3] (jump2^[4 * n] G))^[99 ^ (1 + 1)] b ≤ jump2^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.jump_iterate_step_bounded _).jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (by norm_num) b
  have up : ∀ n, HoldsAbove (jump2^[4 * n] G) Local2 := fun n _ hG => loc _ fun b => by
    have := h.jump_iterate_mono 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, SymmetricTowerExcessBoundBelowRank (jump2^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, hProfileE, -, hDichotomy7, al, hSpaceHolds, -⟩ := up n _ fun _ => le_rfl
      exact t.symmetricTowerExcess s.mono n _ _ _ _ (two_stage_lift_of_iterate_bound (h.jump_iterate_step_bounded _) 1 (top n)) va hDichotomy7 (t.mono _ hProfileE) al hSpaceHolds
        (step (h.jump_iterate_step_bounded _) (up n)) ih
  refine (t.diagonalIteratedJump s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, hDichotomy7, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (two_stage_lift_of_iterate_bound (h.jump_iterate_step_bounded _) 1 (top n)) va hDichotomy7 (step (h.jump_iterate_step_bounded _) (up n)) (below n)

theorem holds_above_iterate_one {P : (ℕ → ℕ) → Prop} (h : HoldsAbove G P) : HoldsAbove G^[99 ^ 0] P := h

theorem holds_above_iterated_jump {P : (ℕ → ℕ) → Prop} (hG : Good G) (h : HoldsAbove G P) (n : ℕ) : HoldsAbove (jump2^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.jump_iterate_mono 0 n b :).trans (h' b)

theorem cutoff_of_local_and_row_transform (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (t : GlobalReductionPrerequisites) (h : Good G) (loc : HoldsAbove G Local2)
    (free : CoordinateRowTransformBound G fun _ => True) : CutoffBound (jump2^[3 + 1] G) := by
  have h₃ := h.jump_iterate_step_bounded 3
  have pole : RationalRowTransformBound (jump2^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.slot_optional_label_card_le s.level _ _ _ _ (two_stage_lift_of_iterate_bound h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (bounded_extension_of_local t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, hbStep⟩ := (holds_above_iterate_one (holds_above_iterated_jump h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.expTower s.mono _ _ (h₃.lift_of_iterate_bound (0 + 1) (h₃.iterate_le_of_le_ninety_nine (by norm_num))) la va cf le pole hbStep

theorem exceptional_of_local_and_cutoff (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (t : GlobalReductionPrerequisites) (h : Good G) (loc : HoldsAbove G Local2)
    (expTower : CutoffBound G) : ExceptionalOfLargePlaceLogJacobianSum (jump2^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, hDualHolds, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.exceptional3 s.mono t.base t.minpoly k.tangent _ _ _ _ (two_stage_lift_of_iterate_bound h 0 ((h.jump_iterate_step_bounded 3).iterate_le_of_le_ninety_nine (by norm_num)))
    la ta hDualHolds expTower (bounded_extension_of_local t h loc)

theorem cases_of_input_bound (k : CountingPrerequisites) (t : GlobalReductionPrerequisites) (h : Good G) (loc : HoldsAbove G Local2) (binaryEncode : ExceptionalOfLargePlaceLogJacobianSum G) :
    CombinedArithmeticBounds (jump2 G) := by
  have polynomial_input : HoldsAbove G^[99 ^ 0] Inputs := fun _ h' => (loc _ h').1
  have fr := h.holds_above_succ_of_lift 0 fun _ h' => t.frames k.le _ _ h' (polynomial_input.at h 0).2.2.1 (polynomial_input.at h 0).2.2.2.1 binaryEncode
  have hQuot := h.holds_above_succ_of_lift 1 fun _ h' => t.quot _ _ h' (polynomial_input.at h 1).2.2.1 (fr.at h 1)
  have tm := h.holds_above_succ_of_lift 2 fun _ h' => t.pairing_radical_bound _ _ h' (hQuot.at h 2)
  have hField := h.holds_above_succ_of_lift 1 fun _ h' => t.field _ _ h' (polynomial_input.at h 1).1 (polynomial_input.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have hSumCount := h.holds_above_succ_of_lift 2 fun _ h' => t.hStepInput8 k.sum k.count _ _ h' (polynomial_input.at h 2).1 (polynomial_input.at h 2).2.2.2.2.2.2.2.1
    (polynomial_input.at h 2).2.2.2.2.2.2.2.2.2 (hField.at h 2)
  exact ⟨fr _ (h.iterate_le_of_le_ninety_nine (by norm_num)), tm _ (h.iterate_le_of_le_ninety_nine (by norm_num)),
    t.periodBounds_simplify k.dual k.ext _ (hSumCount _ (h.iterate_le_of_le_ninety_nine (by norm_num)))⟩

theorem combined_bounds_of_prerequisites (k : CountingPrerequisites) (s : LocalEstimatePrerequisites) (t : GlobalReductionPrerequisites) (base : PrimeSelectionGrowthOfVanishing) (height_bounds_of_growth_lift : InputsOfFourfoldLift)
    {B importedBlockSize : ℕ → ℕ} (hBase47 : uniformIntegerVanishing B) (pass : numberFieldVanishingReduction importedBlockSize) : CombinedArithmeticBounds (elevenJumpBound B importedBlockSize) := by
  obtain ⟨h₀, hc⟩ := base B importedBlockSize hBase47 pass
  have hIterEight : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [elevenJumpBound, hIterEight, nine]
  generalize importedBaseBound B importedBlockSize = G at h₀ hc
  have polynomial_input : HoldsAbove (jump2^[4] G) Inputs := fun _ h => height_bounds_of_growth_lift _ _ ⟨h₀, h⟩ hc
  have loc := local_of_inputs_four_jumps k s (h₀.jump_iterate_step_bounded 4) (holds_above_iterate_one polynomial_input)
  have h₈ := (h₀.jump_iterate_step_bounded 4).jump_iterate_step_bounded 4
  obtain ⟨hC, hle, -⟩ := t.diagonalIteratedJump s.mono _ h₈
  have free := row_transform_of_local k s t h₈ loc _ fun _ => le_rfl
  replace loc : HoldsAbove (diagonalIteratedJump (jump2^[4] (jump2^[4] G))) Local2 := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact cases_of_input_bound k t ((hC.jump_iterate_step_bounded _).jump_iterate_step_bounded _) (holds_above_iterated_jump (hC.jump_iterate_step_bounded _) (holds_above_iterated_jump hC loc _) _)
    (exceptional_of_local_and_cutoff k s t (hC.jump_iterate_step_bounded _) (holds_above_iterated_jump hC loc _) (cutoff_of_local_and_row_transform k s t hC loc free))

end ArithmeticCore.V.Main7
