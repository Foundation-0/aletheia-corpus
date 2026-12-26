/- Reading edition
Assembles nondegeneracy, root bounds, subsequence splitting and modular periodicity
hypotheses into effective bounds for zeros of integer linear recurrences. Also transfers
computability of the parameter functions to the resulting bounds.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem recurrence_bound_of_hypotheses (hSumUnique : ExpPolySumUniquenessSpec)
    (hPolyExpSol : PolyExpRecurrenceSolutionSpec) (hCharUnique : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hReprReduction : RecSeqExpPolyReprReduction) (hIntRootBound : IntRootHouseBoundSpec)
    (hHeightLog : FormHeightLeLogHouseSpec) (hNondegen2 : ExpPolyNondegenSubseqSpec) (hResidueCollapse : ExpPolyResidueCollapseReduction)
    (hLastNonzeroPeriodic : LastNonzeroZerosPeriodicReduction) (hTrailingZero : RecSeqTrailingZeroShiftSpec) (hPeriodicBound : SkolemPeriodicZeroBoundReduction)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : SkolemPeriodicBoundFromAux A C := fun hA hC =>
  hPeriodicBound A C hTrailingZero <| hLastNonzeroPeriodic A C (hReprReduction hPolyExpSol hCharUnique hRoot (hEval18 hSumUnique)) <|
    hResidueCollapse A C hIntRootBound hHeightLog hNondegen2 hA hC

theorem recurrence_bound_with_modular (hSumUnique : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hCharUnique : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hReprReduction : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hHeightLog : FormHeightLeLogHouseSpec) (hNondegen2 : ExpPolyNondegenSubseqSpec) (hResidueCollapse : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hTrailingZero : RecSeqTrailingZeroShiftSpec) (hPeriodicBound : SkolemPeriodicZeroBoundReduction)
    (hBoundOfPeriodic : SkolemBoundOfPeriodicZerosSpec) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    SkolemBoundFromAux A C := fun hA hC =>
  hBoundOfPeriodic _ _ (recurrence_bound_of_hypotheses hSumUnique hPullAux hCharUnique hRoot hEval18 hReprReduction
    hEvalAux22 hHeightLog hNondegen2 hResidueCollapse hInitialStep3 hTrailingZero hPeriodicBound A C hA hC)

private theorem computable_curry_three {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computable_curry_two {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem recurrence_bound_computable (hSumUnique : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hCharUnique : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hReprReduction : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hHeightLog : FormHeightLeLogHouseSpec) (hNondegen2 : ExpPolyNondegenSubseqSpec) (hResidueCollapse : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hTrailingZero : RecSeqTrailingZeroShiftSpec) (hPeriodicBound : SkolemPeriodicZeroBoundReduction)
    (hBoundOfPeriodic : SkolemBoundOfPeriodicZerosSpec) (hComp : SkolemBoundsComputableSpec) : SkolemBoundExistsFromAux := by
  rintro ⟨A, hAComp, hA⟩ ⟨C, hCComp, hC⟩
  exact ⟨zeroSearchCutoff (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_curry_three hAComp) (computable_curry_two hCComp)).2.2,
    recurrence_bound_with_modular hSumUnique hPullAux hCharUnique hRoot hEval18 hReprReduction hEvalAux22 hHeightLog hNondegen2
      hResidueCollapse hInitialStep3 hTrailingZero hPeriodicBound hBoundOfPeriodic _ _ hA hC⟩

theorem skolem_decidable_from_aux (hSumUnique : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hCharUnique : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hReprReduction : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hHeightLog : FormHeightLeLogHouseSpec) (hNondegen2 : ExpPolyNondegenSubseqSpec) (hResidueCollapse : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hTrailingZero : RecSeqTrailingZeroShiftSpec) (hPeriodicBound : SkolemPeriodicZeroBoundReduction)
    (hBoundOfPeriodic : SkolemBoundOfPeriodicZerosSpec) (hComp : SkolemBoundsComputableSpec)
    (listHeight2 : RecSeqListComputableSpec) (hDecidableOfBound : SkolemDecidableOfBoundSpec) : SkolemDecidableFromAux :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := recurrence_bound_computable hSumUnique hPullAux hCharUnique hRoot hEval18 hReprReduction
      hEvalAux22 hHeightLog hNondegen2 hResidueCollapse hInitialStep3 hTrailingZero hPeriodicBound hBoundOfPeriodic hComp hA hC
    exact hDecidableOfBound listHeight2 B hBc hB

theorem skolem_zero_set_from_aux (hSumUnique : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hCharUnique : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hReprReduction : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hHeightLog : FormHeightLeLogHouseSpec) (hNondegen2 : ExpPolyNondegenSubseqSpec) (hResidueCollapse : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hTrailingZero : RecSeqTrailingZeroShiftSpec) (hPeriodicBound : SkolemPeriodicZeroBoundReduction)
    (hComp : SkolemBoundsComputableSpec) (listHeight2 : RecSeqListComputableSpec)
    (hEffective6 : SkolemZeroSetOfPeriodicSpec) : SkolemZeroSetFromAux := by
  rintro ⟨A, hAComp, hA⟩ ⟨C, hCComp, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_curry_three hAComp) (computable_curry_two hCComp)
  exact hEffective6 listHeight2 _ _ hc.1 hc.2.1
    (recurrence_bound_of_hypotheses hSumUnique hPullAux hCharUnique hRoot hEval18 hReprReduction hEvalAux22
      hHeightLog hNondegen2 hResidueCollapse hInitialStep3 hTrailingZero hPeriodicBound _ _ hA hC)

end ArithmeticCore.Roth2.Subspace2
