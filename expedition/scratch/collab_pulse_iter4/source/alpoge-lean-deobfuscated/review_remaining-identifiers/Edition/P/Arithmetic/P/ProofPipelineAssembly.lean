/- Reading edition
Bundles imported and auxiliary step statements into structures and combines them to show
the unit-step property holds above iterated jumps, yielding the explicit Lang–Vojta
inequalities.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.I.IdealHeightBoundAssembly

@[expose] public section

namespace ArithmeticCore.ProofSteps
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2

structure ProofInputs : Prop where
  logDeriv6 : TensorValuationExtension.AlgebraicLogDerivativeControl
  closure : TensorValuationExtension.DerivationStatement
  dual : DualDerivationsExist
  monic : Field.BoundedMonicRelationStatement
  count : importedCharts.TruncatedCountProperties
  trdeg : TrdegOverRational
  basis : RationalDerivationBasis
  evaluation : PluriFormEvaluation

structure ExplicitInequalitySteps : Prop where
  sizes : TranscendenceBasisAlgSize
  unitDrop : DerivativeUnitDrop
  fraction : ValuationIntegralityCriterion
  frame7 : ValuationPowerRelation
  descend : ValuationDomination
  firstInput3 : CoordinateValuationProps
  extension6 : LogDerivativeExtension
  conductor : DerivativeClearsIntegralElements
  glue5 : DerivationIntegrality
  fresh : IteratedDerivatives
  derivativeInput : DerivationDetCriterion
  absorb_shift : ChangeOfTranscendenceBasis
  generator : EffectiveMonicRelation
  integrality3 : IntegralityTransfer
  bounded_images_form_sublattice : TrailingCoeffCriterion
  jacobian3 : ValuationJacobianBound
  shadow : PlacewiseReduction
  round : UnitHeightStep
  unique11 : PlacewiseRegularityBound
  transfer11 : LocalUnitHeightStep
  comparison11 : LocalFormBoundStep
  generic2 : SpecialisationStep
  basisSize : BasisSizeBound
  heightSum2 : GlobalHeightSum
  periodBounds_simplify : LiftedPairHeightBounds
  lang : LiftedLangVojtaBounds
  langVojtaToBombieriLang : LangVojtaToBombieriLang

theorem unit_step_holds_above (k : Complete2.CountingPrerequisites) (s : Preliminaries) (a : ProofInputs) (p : ExplicitInequalitySteps) {G : ℕ → ℕ} (h₀ : Good G)
    (hHolds : HoldsAbove G WeakArithmeticEstimates) : HoldsAbove (jump2 (jump2 G))^[99 ^ 0] fun H => UnitFrameImprovement H fun _ => True := by
  replace hHolds : HoldsAbove G^[99 ^ 0] WeakArithmeticEstimates := hHolds
  have additionLawsExistIff : ∀ i, Size2.BoxEstimates G^[99 ^ i] := fun i => (hHolds.at h₀ i (Nat.zero_le i)).height_bounds_of_growth_lift.1
  have un := p.glue5 p.sizes p.fraction p.frame7 (p.extension6 a.logDeriv6 a.closure) p.conductor
  have ce := h₀.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have shiftedTeich := h₀.holds_above_succ_of_lift 0 fun _ h => k.transfer _ _ h (additionLawsExistIff 0) (hHolds.at h₀ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
  have hLiftMonic := h₀.holds_above_succ_of_lift 0 fun _ h => a.monic _ _ h (additionLawsExistIff 0)
  have re := h₀.holds_above_succ_of_lift 0 fun _ h => p.absorb_shift p.sizes _ _ h (additionLawsExistIff 0)
  have pt := h₀.holds_above_succ_of_lift 1 fun _ h => s.familyData2 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (shiftedTeich.at h₀ 1)
  have ge := h₀.holds_above_succ_of_lift 1 fun _ h => p.generator p.sizes a.dual _ _ h (additionLawsExistIff 1) (hLiftMonic.at h₀ 1)
  have sh := h₀.holds_above_succ_of_lift 2 fun _ h => p.shadow _ _ h (additionLawsExistIff 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have hLiftDescend := h₀.holds_above_succ_of_lift 2 fun _ h => p.integrality3 p.sizes p.unitDrop p.fraction p.frame7 p.descend
    p.firstInput3 un p.fresh _ _ h (additionLawsExistIff 2) (ge.at h₀ 2)
  have st := h₀.holds_above_succ_of_lift 3 fun _ h => p.bounded_images_form_sublattice p.unitDrop p.derivativeInput _ _ h (additionLawsExistIff 3) (re.at h₀ 3) (hLiftDescend.at h₀ 3)
  have hLiftRe := h₀.holds_above_succ_of_lift 4 fun _ h => p.jacobian3 p.derivativeInput _ _ h (additionLawsExistIff 4) (re.at h₀ 4) (st.at h₀ 4)
  have hRootHolds := h₀.holds_above_succ_of_lift (P := fun H => UnitFrameImprovement H (· = 1)) 5 fun _ h =>
    p.round _ _ h (additionLawsExistIff 5) (sh.at h₀ 5) (hLiftRe.at h₀ 5)
  exact h₀.jump2.holds_above_jump_of_iterated_lift fun _ h => p.unique11 s.slot_optional_label_card_le _ _ h ((hRootHolds.next h₀).at h₀.jump2 0)

theorem two_jump_atlas_bounds (k : Complete2.CountingPrerequisites) (s : Preliminaries) (q : IdealSheafHeightBounds.IdealHeightPrerequisites) (a : ProofInputs) (p : ExplicitInequalitySteps) {H : ℕ → ℕ} (h₁ : Good H)
    (hHolds : HoldsAbove H^[99 ^ 0] WeakArithmeticEstimates) (fr : HoldsAbove H^[99 ^ 1] IdealSheafHeightBounds.BoundedValuationJacobianWitness)
    (hRootHolds : HoldsAbove H^[99 ^ 0] fun H => UnitFrameImprovement H fun _ => True) :
    (ImportedPairHeightWith (jump2 H) ∧ ImportedLangVojtaWith (jump2 H) ∧ SchemeSetting2.ImportedBombieriLangWith (jump2 H)) ∧
      (HoldsAbove H^[99 ^ 0] Compatibility.AdmissiblePairPlaceSumBound → ProofSteps.chartBoundsStatement (jump2 H) ∧ ImportedSharpLangVojtaWith (jump2 H)) := by
  have additionLawsExistIff : ∀ i, Size2.BoxEstimates H^[99 ^ i] := fun i => (hHolds.at h₁ i (Nat.zero_le i)).height_bounds_of_growth_lift.1
  have ce := h₁.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have shiftedTeich := h₁.holds_above_succ_of_lift 0 fun _ h => k.transfer _ _ h (additionLawsExistIff 0) (hHolds.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
  have hs := h₁.holds_above_succ_of_lift 0 fun _ h =>
    k.sections _ _ h (additionLawsExistIff 0) (hHolds.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hHolds.at h₁ 0).hSections5
  have hLiftSize := h₁.holds_above_succ_of_lift 0 fun _ h => p.basisSize s.slot_optional_label_card_le _ _ h (additionLawsExistIff 0) (hHolds.at h₁ 0).height_bounds_of_growth_lift.2.2.1
  have pt := h₁.holds_above_succ_of_lift 1 fun _ h => s.familyData2 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (shiftedTeich.at h₁ 1)
  have gp := h₁.holds_above_succ_of_lift 1 fun _ h => p.generic2 _ _ h (additionLawsExistIff 1) (ce.at h₁ 1) (hHolds.at h₁ 1).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1
  have hFirstHolds := h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).2 (hHolds.at h₁ 1).firstStep2
  have pa := h₁.holds_above_succ_of_lift 2 fun _ h => q.firstPart s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have hLiftPa := h₁.holds_above_succ_of_lift 3 fun _ h => p.transfer11 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 3) (pa.at h₁ 3) (hRootHolds.at h₁ 3)
  have fa := h₁.holds_above_succ_of_lift 4 fun _ h => p.comparison11 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 4) (hLiftSize.at h₁ 4) (pa.at h₁ 4) (hLiftPa.at h₁ 4)
  have hg := h₁.holds_above_succ_of_lift 5 fun _ h => p.heightSum2 s.slot_optional_label_card_le a.count _ _ h (additionLawsExistIff 5) (hLiftSize.at h₁ 5) (fa.at h₁ 5)
  have hLiftGp := h₁.holds_above_succ_of_lift 6 fun _ h => (p.periodBounds_simplify _ _ h (additionLawsExistIff 6) (hLiftSize.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (hFirstHolds.at h₁ 6)
  have lv := h₁.holds_above_succ_of_lift 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (hLiftGp.at h₁ 7)
  have hLiftBombieriLang := h₁.holds_above_succ_of_lift 8 fun _ h => p.langVojtaToBombieriLang a.trdeg a.basis a.evaluation q.base _ _ h (additionLawsExistIff 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → HoldsAbove H^[99 ^ i] P → P (jump2 H) := fun hi h => h _ (h₁.iterate_le_of_le_ninety_nine hi)
  refine ⟨⟨top (by norm_num) hLiftGp, top (by norm_num) lv, top (by norm_num) hLiftBombieriLang⟩, fun sharp_inequalities_and_all_degrees => ?_⟩
  have fs := h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).1 (sharp_inequalities_and_all_degrees.at h₁ 1)
  have shiftedTeich := h₁.holds_above_succ_of_lift 6 fun _ h => (p.periodBounds_simplify _ _ h (additionLawsExistIff 6) (hLiftSize.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.holds_above_succ_of_lift 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (shiftedTeich.at h₁ 7)
  exact ⟨top (by norm_num) shiftedTeich, top (by norm_num) lt⟩

theorem explicit_atlas_bounds_holds (k : Complete2.CountingPrerequisites) (k' : EffectiveDerivationBounds.CountingPrerequisites) (l : EffectiveDerivationBounds.DerivationHeightSteps) (s : Preliminaries) (q : IdealSheafHeightBounds.IdealHeightPrerequisites)
    (a : ProofInputs) (p : ExplicitInequalitySteps) (w : WeakExplicitBoundStatement) (e : StrongExplicitBoundStatement) : ExplicitInequalities2 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, Good G → HoldsAbove G P → HoldsAbove (jump2 (jump2 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.le_jump b).trans (h₀.jump2.le_jump b)).trans (h' b)
  have weak := two_jump_atlas_bounds k s q a p w.1.jump2.jump2 (up w.1 w.2.2)
    (IdealSheafHeightBounds.two_jump_valuation_witness k' l q w.1 fun _ h => (w.2.2 _ h).height_bounds_of_growth_lift.1) (unit_step_holds_above k s a p w.1 w.2.2)
  have sharp_inequalities_and_all_degrees := two_jump_atlas_bounds k s q a p e.1.jump2.jump2 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (IdealSheafHeightBounds.two_jump_valuation_witness k' l q e.1 fun _ h => (e.2.2 _ h).weak.height_bounds_of_growth_lift.1)
    (unit_step_holds_above k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold ExplicitInequalities2 ProofSteps.heightThreshold5 ProofSteps.weakAckermannBound
  rw [three, three]
  exact ⟨⟨k.hRegular41 _ (k.hRegular41 _ (k.hRegular41 _ w.2.1)), weak.1⟩,
    k.hRegular41 _ (k.hRegular41 _ (k.hRegular41 _ e.2.1)), sharp_inequalities_and_all_degrees.2 (up e.1 fun _ h => (e.2.2 _ h).firstStep2)⟩

end ArithmeticCore.ProofSteps
