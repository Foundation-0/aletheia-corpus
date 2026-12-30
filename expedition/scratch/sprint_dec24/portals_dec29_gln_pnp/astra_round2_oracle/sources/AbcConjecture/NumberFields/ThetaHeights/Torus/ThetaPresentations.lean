module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Main
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Bicone
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.TorusJacobians.Nonvanishing
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.TorusJacobians.NonvanishingReduced
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.ThetaFunctionSmooth
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ThetaFunctionTransformation
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SiegelSymplecticAction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.SiegelReduction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.MinkowskiReduction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.ImaginaryDeterminantMaximum
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TwistedRelationsPrime
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TwistedRelationsTranscendenceDegree
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.TorsionValues
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionDifferentiable
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.NowhereZeroQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaFunctions.InjectiveOfLevelTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem thetaPresentationsOut_of_torusStages
    (hnullClassNonzero : NullClassNonzeroTwoOf) (hFQ2 : ThetaFactorQuadraticTwoOf)
    (htorusMapSymplectic : AffineTorusMapSymplecticTwoOf) (htorsionImageTwo : TorsionValuesGiveImageTwoOf)
    (hnullMapCongruent : NullMapCongruentTwoOf) (hSame2 : ProportionalThetaNullsSameImageOfTwo)
    (hwronskianSingle : WronskianSingleValuedOfTwo) (hbiconeLimitEquiv : BiconeLimitEquivalentOfTwo)
    (hcommonFactorLinear : ThetaCommonFactorLinearOfEven) (hconjFibrePoint : ConjugateFibrePointOfEven)
    (hBTd : ThetaBiconeTrdegBoundOf) (hBD : BiconeDimensionBound) (hFB : ThetaFormsBound)
    (hCut : ThetaImageCutOutTwo) (hInj2 : ThetaMapInjectiveTwo) (hLift2 : TorusMapAffineLiftTwo)
    (hvE : ThetaVectorNonzeroEven) (hImmE : ThetaMapImmersionEven)
    (hDenseE : ThetaTorsionDenseEven) (hOverL : ThetaRelationsOverLLevels)
    (hFJI : FibreJacobianIntegralLevels) :
    ThetaPresentationsOut := by
  have hBicone : ThetaBiconeImage := thetaBiconeImage (hBTd hBD)
  have hχ : ThetaChiNonvanishing := thetaChiNonvanishing
  have hFJ : FrameJacobianNonvanishing := frameJacobianNonvanishing
  have hZJ : ZJacobianNonvanishing := zJacobianNonvanishingOf_holds symplecticActionSiegel_holds
    (siegelReductionOf_holds symplecticActionSiegel_holds minkowskiReduction_holds
      imagDetMaximum_holds) thetaFunctionTransformation_holds thetaFunctionSmooth_holds
    zJacobianNonvanishingReduced_holds
  have hprime : TwistedRelationsPrime := twistedRelationsPrimeOf_holds thetaAnalytic_holds
  have htrd : TwistedRelationsTrdeg := twistedRelationsTrdegOf_holds thetaAnalytic_holds
    thetaQuasiPeriodic_holds hImmE hFB
  have hInjE : ThetaMapInjectiveEven := thetaMapInjectiveOfLevelTwo_holds hInj2 hvE
  have hC2 : NullClassNonzeroTwo := hnullClassNonzero hvE
  have hFQ : ThetaFactorQuadraticTwo := hFQ2 thetaFunctionDifferentiable_holds hvE hInj2
    thetaQuasiPeriodic_holds nowhereZeroExpQuadratic_holds
  have hJ2 : AffineTorusMapSymplecticTwo := htorusMapSymplectic thetaQuasiPeriodic_holds hvE hFQ
  have hE2 : TorsionValuesGiveImageTwo := htorsionImageTwo hDenseE hvE hCut
  have hN2 : NullMapCongruentTwo := hnullMapCongruent thetaNullsGiveTorsionValues_holds hE2 hLift2 hInj2 hJ2
  have hsame : ProportionalThetaNullsSameImage := hSame2 hN2 thetaFunctionCongruenceTransformation_holds hC2
  have hU : ∀ g : ℕ, FourierUniquenessSiegel g := fourierUniquenessSiegelOf_holds torusSeriesUnique_holds
  obtain ⟨hdesc, htwist⟩ := biconeFourier_of_stages biconeFourierDescentOf_holds
    cyclotomicBiconeTwistOf_holds biconeFourierExpansionOf_holds fourierUniquenessSiegelOf_holds
    biconeFourierCoeffTwistOf_holds biconeComponentsVanish_holds
    (fun g M => monomialFourierFinite_holds (g := g) (M := M)) monomialThetaExpansion_holds
    torusSeriesUnique_holds (fun g M => monomialFourierLattice_holds (g := g) (M := M))
    kernelSpanSubfield_holds monomialFourierTwist_holds biconeTwistComponent_holds
  have hconj : ConjugateThetaOut := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => conjugateThetaAtZero_holds M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := hconjFibrePoint hBicone hχ twistTransversal_holds hvE hsame
      twistScalarFacts_holds g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h2d : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h2d
    exact conjugateThetaAtOf_holds twistedRelationsHomogeneous_holds hprime htrd
      primeEqOfTrdeg_holds conjugateIdealTrdeg_holds g M hM hg h2 h2d
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (conjugateBiconeZeroOf_holds cyclotomicFieldFacts_holds g M hM (hdesc g M)
          (htwist g M hM)))
  have hCFL : ThetaCommonFactorLinear := hcommonFactorLinear hInjE hvE
  have hCFN : ThetaCommonFactorNull := thetaCommonFactorNull_of_stages hCFL
    (thetaNullSquareCongruence_of_factorSquare
      (thetaNullFactorSquareOf_holds thetaNullFactorConstant_holds thetaNullFactorValue_holds))
  have hWSV : WronskianSingleValued := hwronskianSingle hN2 thetaFunctionCongruenceTransformation_holds hC2
    hvE hInjE (thetaSquareMultiplierTrivial_of_stages hCFL hCFN)
  have hBPN : BiconeParametersNear := biconeParametersNearOfPieces_holds
    biconeScaledContinuousOn_holds
    (biconeParametersBounded_of biconeScaledContinuousOn_holds
      thetaFunctionCongruenceTransformation_holds hvE)
    (hbiconeLimitEquiv hN2 hInjE thetaCongruenceTransformationExplicit_holds hC2)
  have hWCB : WronskianContinuousOnBicone :=
    wronskianContinuousOnBicone_holds hWSV thetaFunctionSmooth_holds hBicone hBPN
  have hgraphPresentation : GraphPresentationAtPoint := graphPresentationAtPointOf_holds hχ
    biconeIdealPrime_holds (biconeChartImmersionOf_holds hFJ hZJ thetaFunctionSmooth_holds)
    (biconeChartCoversNearOf_holds hBicone hχ hBPN)
    (graphPresentationAtSmoothPointOf_holds graphPresentationExists_holds
      presentationAtMaximalFibre_holds fibreCountLocallyBounded_holds immersionRankBound_holds
      genericLinearNoether_holds
      (genericFibreAvoidsOf_holds nonMemberNormVanishes_holds
        (finiteOverHypersurfaceFibreAvoidsOf_holds fibreAvoidsOfColumnRelations_holds
          hypersurfaceCoverColumnRelations_holds))
      genericFibreUnramified_holds immersionCoordInjective_holds)
  have hCIE : CanonicalIdentityExists := canonicalIdentityExists_of_stages
    canonicalIdentityExistsOf_holds canonicalFunctionRationalOf_holds hFJI hWSV hWCB hgraphPresentation
    (continuousRootRationalOf_holds
      (coverContinuousRootRationalOf_holds baseContinuousRootPolynomial_holds))
    discriminantDenominator_holds biconeIdealPrime_holds thetaFunctionNotZero_holds
    thetaAnalytic_holds zeroLocusClosureOffPolynomial_holds hχ
    (fun g M => canonicalIdentityDescent_of_jets (jetFourierExpansion_holds (g := g) (M := M))
      (jetFourierLattice_holds g M) (hU g))
  have hCIT : ∀ (g M : ℕ) (hM : 0 < M), CanonicalIdentityTwist g M hM := fun g M hM =>
    canonicalIdentityTwistOf_holds g M hM
      (thetaJetTwistOf_holds g M hM (jetFourierExpansion_holds (g := g) (M := M))
        (jetFourierLattice_holds g M) (hU g) (jetTwistedFourierExpansion_holds g M hM))
  have hN := normalizedFormAtOf_holds hCIE hCIT
    (modelOfIdentityOf_holds topFormModelOfElements_holds)
    (densityOfModelOf_holds (realizeTwistedAeOf_holds thetaAnalytic_holds analyticZeroSetNull_holds)
      wronskianRatios_holds thetaAnalytic_holds)
    (ratiosTranscendenceBasis_of htrd) hOverL thetaFunctionNotZero_holds cyclotomicInRange_holds
    cyclotomicExponent_holds extendToRingAut_holds hZJ hχ twistScalarFacts_holds
  have hB := bracketIntegralOut_of_stages bracketIntegralAtOf_holds kaehlerWronskianQuotient_holds
    kaehlerWronskianExpand_holds topFormsLine_holds wronskianBaseChange_holds
    realizeInjective_holds realizeAeval_holds realizeWronskianCoefficient_holds hχ
    (universalBracketIntegralOf_holds hFJI)
  exact thetaPresentationsOut_of_stages thetaPresentationsAtOf_holds cyclotomicExponent_holds
    twistBijective_holds twistScalarFacts_holds twistedRelationsRefl_holds
    conjugatePresentationsAtOf_holds extendToRingAut_holds hconj hN hB

end AbcNumberFields.ThetaHeights
