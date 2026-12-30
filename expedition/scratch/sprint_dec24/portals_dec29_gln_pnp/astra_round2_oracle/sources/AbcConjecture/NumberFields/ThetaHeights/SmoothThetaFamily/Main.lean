module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ProportionalThetaConstants
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ConeSmoothness
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionFieldConsequences
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaImageFieldOfDefinition
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ChartLocalRings
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.AnalyticZeroSetNull
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.AbsolutelyPrimeIdeals
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.AffineTorusMapSymplectic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StableIdealDescent
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ChartLocalRegular
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ComplexAutomorphismFixedField
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.CongruenceLevelStabilizer
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.MinkowskiFiniteOrderLemma
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.KummerCoverEtale
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.KummerRootEtale
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.NowhereZeroQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaConstantVectorNonzero
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.NestedPrimesTranscendenceDegree
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.QuarterClassNonzero
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.LinearDisjointness
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.LinearDisjointnessGenusZero
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionProduct
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionIdentity
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionPreservesSpace
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelFixedFiniteOrder
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelTrivialStabilizer
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaConstantLineHolomorphic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFactorQuadratic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFieldAlgebraicElements
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionDifferentiable
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaRelationsDescent
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TorusMapAffine
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TwistedRelationsPrime
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.LiftLatticePeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaConstantClassNonzero
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TorsionValues
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaImageInclusionTorsion
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.LinearDisjointnessStandard
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TwistedRelationsTranscendenceDegree
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFieldConstants
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaConstantIdealPrime

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

theorem smoothNullCone_of_stages
    (hSieg : SiegelActionSiegel) (hMul : SiegelActionMul) (hFin : SiegelFixedFiniteOrder)
    (hMinkowskiRankTwo : FiniteOrderCongruentOne) (hProjectiveLineFourPlaces : ThetaConstantLineHolomorphic)
    (hPrimeOf : NullIdealPrimeOf) (hQP : ThetaQuasiPeriodic) (hB : ThetaNullsGiveTorsionValues)
    (hEOf : TorsionValuesGiveImageOf) (hLiftOf : TorusMapLiftOf) (hPerOf : LiftPeriodicOf)
    (hAff : TorusMapAffine) (hJOf : AffineTorusMapSymplecticOf)
    (hUnramifiedTowerFinalImplication : ThetaFactorQuadraticOf) (hDiff : ThetaFunctionDifferentiable)
    (hEigenvaluePrincipalSeriesEmbedding : NowhereZeroExpQuadratic) (hClassOf : NullClassNonzeroOf)
    (hScalarOf : CongruentThetaNullsScalarOf) (hGen : SiegelGenericFree) (hOne : SiegelActionOne)
    (hQuarter : QuarterClassNonzero) (hNz : ThetaVectorNonzero) (hInj : ThetaMapInjective)
    (hImm : ThetaMapImmersion) (hPartsDef4 : ThetaTorsionDense) (hCut : ThetaImageCutOut)
    (hTransferStatement₂ : NullCongruenceTransformation) (hOneSheet : OneSheetSmooth)
    (hSheet : ThetaNullConeOneSheet) : SmoothNullCone := by
  have hE := hEOf hPartsDef4 hNz hCut
  have hLift := hLiftOf hInj hImm hNz
  have hPer := hPerOf hQP hInj
  have hJ := hJOf hQP hNz (hUnramifiedTowerFinalImplication hDiff hNz hInj hQP hEigenvaluePrincipalSeriesEmbedding)
  have hS := hScalarOf hTransferStatement₂ (hClassOf hNz)
  have hDegreeOnePlacePrimes := hPrimeOf hProjectiveLineFourPlaces
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := nullMapSeparates_of_stages hB hE hLift hPer hAff hInj hJ hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    nullStabilizerCongruent_of_stages hB hE hLift hPer hAff hInj hJ hSieg hMul hOne hGen g
  obtain ⟨M₃, hM₃, h4, hsheet⟩ := hSheet g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM hdiv => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ hdiv)
  · exact nullStabilizerFree_of_stages g M hMul hFin hMinkowskiRankTwo
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ hdiv))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdiv
    refine ⟨?_, fun s hs => hOneSheet _ (nullIdeal g M) _ (hDegreeOnePlacePrimes g M) (hsheet M hM h3 s hs)⟩
    choose u hu hnot using hQuarter g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, hv⟩ := (hDegreeOnePlacePrimes g M).prod_mem_iff.mp hmem
    exact hnot v hv

theorem smoothNullCone (hNz : ThetaVectorNonzero) (hInj : ThetaMapInjective)
    (hImm : ThetaMapImmersion) (hPartsDef4 : ThetaTorsionDense) (hCut : ThetaImageCutOut)
    (hLiftOf : TorusMapLiftOf) (hTransferStatement₂ : NullCongruenceTransformation)
    (hOneSheet : OneSheetSmooth) (hSheet : ThetaNullConeOneSheet) : SmoothNullCone :=
  smoothNullCone_of_stages siegelActionSiegel_holds siegelActionMul_holds
    siegelFixedFiniteOrder_holds finiteOrderCongruentOne_holds thetaConstantLineHolomorphic_holds
    nullIdealPrimeOf_holds thetaQuasiPeriodic_holds thetaNullsGiveTorsionValues_holds
    torsionValuesGiveImageOf_holds hLiftOf liftPeriodicOf_holds torusMapAffine_holds
    affineTorusMapSymplecticOf_holds thetaFactorQuadraticOf_holds thetaFunctionDifferentiable_holds
    nowhereZeroExpQuadratic_holds nullClassNonzeroOf_holds congruentThetaNullsScalarOf_holds
    siegelGenericFree_holds siegelActionOne_holds quarterClassNonzero_holds hNz hInj hImm hPartsDef4
    hCut hTransferStatement₂ hOneSheet hSheet

theorem nullIdealPrime : NullIdealPrime :=
  nullIdealPrimeOf_holds thetaConstantLineHolomorphic_holds

theorem kummerCoverEtale : KummerCoverEtale :=
  kummerCoverOfRoot_holds kummerRootEtale_holds

theorem realizeIndependentAt_of_even (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : RealizeIndependentAt g M hM :=
  realizeIndependentAt_of_stages thetaAnalytic_holds analyticZeroSetNull_holds
    twistedRelationsPrimeOf_holds twistedRelationsTrdegOf_holds thetaQuasiPeriodic_holds hImm
    hBound absolutelyPrimeTransfer_holds primeEqOfTrdeg_holds realizeIndependentAtOf_holds
    realizeIndependentAtZero_holds g M hM h2

theorem thetaFieldConstantsAt_of_even (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : ThetaFieldConstantsAt g M hM :=
  thetaFieldConstantsAt_of_stages thetaAnalytic_holds analyticZeroSetNull_holds
    twistedRelationsPrimeOf_holds twistedRelationsTrdegOf_holds thetaQuasiPeriodic_holds hImm
    hBound absolutelyPrimeTransfer_holds primeEqOfTrdeg_holds realizeIndependentAtOf_holds
    realizeIndependentAtZero_holds thetaFieldConstantsAtOf_holds thetaFieldAlgebraicInLOf_holds
    g M hM h2

theorem thetaRelationsOverLLevels
    (hConj : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ConjugateThetaAt g M hM)
    (hRestrictionMapsStabilizers : StabilizerRelations) (hNz : ThetaVectorNonzero) (hInj : ThetaMapInjective)
    (hImm : ThetaMapImmersion) (hPartsDef4 : ThetaTorsionDense) (hCut : ThetaImageCutOut)
    (hLiftOf : TorusMapLiftOf) (hTransferStatement₂ : NullCongruenceTransformation) :
    ThetaRelationsOverLLevels :=
  thetaRelationsOverLOf_holds (nullVectorNonzeroLevelsOf_holds (nullClassNonzeroOf_holds hNz))
    hConj
    (fun g => nullMapSeparates_of_stages thetaNullsGiveTorsionValues_holds
      (torsionValuesGiveImageOf_holds hPartsDef4 hNz hCut) (hLiftOf hInj hImm hNz)
      (liftPeriodicOf_holds thetaQuasiPeriodic_holds hInj) torusMapAffine_holds hInj
      (affineTorusMapSymplecticOf_holds thetaQuasiPeriodic_holds hNz
        (thetaFactorQuadraticOf_holds thetaFunctionDifferentiable_holds hNz hInj
          thetaQuasiPeriodic_holds nowhereZeroExpQuadratic_holds))
      (congruentThetaNullsScalarOf_holds hTransferStatement₂ (nullClassNonzeroOf_holds hNz)) g)
    hRestrictionMapsStabilizers (autStableIdealDescendsOf_holds complexAutFixedField_holds)

theorem realizeIndependent (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (hCore : ThetaRelationsOverLLevels) : RealizeIndependent :=
  realizeIndependent_of_stages thetaAnalytic_holds analyticZeroSetNull_holds
    twistedRelationsPrimeOf_holds twistedRelationsTrdegOf_holds thetaQuasiPeriodic_holds hImm
    hBound absolutelyPrimeTransfer_holds primeEqOfTrdeg_holds realizeIndependentAtOf_holds
    realizeIndependentAtZero_holds realizeIndependentOf_holds hCore

theorem chartLocalRegular
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ChartLocalFactorialAt g M hM ∧ ChartAnalyticCoprimeAt g M hM) : ChartLocalRegular :=
  chartLocalRegularOf_holds h

end AbcNumberFields.ThetaHeights
