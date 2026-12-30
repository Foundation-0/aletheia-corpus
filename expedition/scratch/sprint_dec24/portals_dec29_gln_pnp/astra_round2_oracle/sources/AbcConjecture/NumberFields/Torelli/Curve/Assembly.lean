import AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

structure CurveStages : Prop where
  sPush : PushforwardLemmasOf
  sIso : SurfaceIsoLemmasOf
  sIsoInt : SurfaceIsoIntegralLemmasOf
  sOsgood : OsgoodLemmasOf
  sParam : ParameterLemmasOf
  sDiscSum : DiscSumLemmasOf
  multisetDivisorLemmasOf : MultisetDivisorLemmasOfDiscSum
  sAvoid : AvoidanceLemmasOf
  sPlaces : FunctionFieldPlaceLemmasOf
  sRoch : RiemannRochLemmasOf
  sDegree : DivisorDegreeLemmasOf
  sClasses : DivisorClassLemmasOf
  sSys : DivisorClassSystemLemmasOf
  sDescent : ClassSystemDescentLemmasOf
  sMartens : MartensLemmasOf
  sAmGm : TraceAmGmLemmasOf
  sIdem : OrthogonalIdempotentLemmasOf
  sStokes : SurfaceStokesLemmasOf
  sParts : IntegrationByPartsLemmasOf
  sFibres : SurfaceFibreLemmasOf
  sLogFn : LogSingularFunctionLemmasOf
  sGreen : GreenFormulaLemmasOf
  sDirichlet : DirichletIntegralLemmasOf
  sField : FunctionFieldExistenceLemmasOf
  sLevel : ThetaLevelLemmasOf
  sNear : CurveLocalLiftLemmasOf
  sLift : CurveLiftLemmasOf
  sEmb : CurveEmbeddingLemmasOf
  sClass : CurveClassLemmasOf
  sRestrict : MinimalCurveRestrictionLemmasOf
  sZeros : SectionZerosLemmasOf
  sLogSec : LogNormSectionLemmasOf
  logDerivFunctionLemmasOf : LogDerivFunctionLemmasOfLogNorm
  functionFieldValueLemmasOf : FunctionFieldValueLemmasOf₂
  enoughFunctionsLemmasOf : EnoughFunctionsLemmasOf₂
  sMLForm : MittagLefflerFormLemmasOf
  sMLFun : MittagLefflerFunctionLemmasOf
  sheetSeparationLemmasOf : SheetSeparationLemmasOf₂
  sPolar : PolarPartLemmasOf
  sSolve : LocalDelBarSolutionLemmasOf
  sPoisson : SurfacePoissonLemmasOf
  sResSum : ResidueSumLemmasOf
  sTrack : ZeroContinuationLemmasOf
  sLocalSum : LocalZeroSumLemmasOf
  sZeroSum : CurveZeroSumLemmasOf
  sSplit : CurveSplittingLemmasOf
  sSimple : CurveSimpleLemmasOf
  sVanish : RiemannVanishingLemmasOf
  sConverse : RiemannConstantLemmasOf
  sGood : AllHolomorphicFormsLemmasOf
  sAbelIf : AbelSufficiencyLemmasOf
  sCanon : CanonicalDivisorLemmasOf
  sAbel : AbelTheoremLemmasOf
  sHodge : CurveHodgeLemmasOf
  sOne : OneCurveLemmasOf
  sAlbanese : AlbaneseLemmasOf
  sRiemann : RiemannTorelliLemmasOf
  sSym : CurveSymmetryLemmasOf
  sInvol : CurveInvolutionLemmasOf
  sOdd : InvolutionOddLemmasOf
  sEven : InvolutionEvenLemmasOf
  sHyper : HyperellipticLemmasOf
  sEnergy : EnergyBoundLemmasOf

theorem CurveStages.all (h : CurveStages) : UptoEnergy :=
  have uPush : UptoPush := ⟨h.sPush⟩
  have uIso : UptoIso := ⟨uPush, @h.sIso uPush⟩
  have uIsoInt : UptoIsoInt := ⟨uIso, @h.sIsoInt uIso⟩
  have uOsgood : UptoOsgood := ⟨uIsoInt, @h.sOsgood uIsoInt⟩
  have uParam : UptoParam := ⟨uOsgood, @h.sParam uOsgood⟩
  have uDiscSum : UptoDiscSum := ⟨uParam, @h.sDiscSum uParam⟩
  have uDvs : UptoMultisetDivisor := ⟨uDiscSum, @h.multisetDivisorLemmasOf uDiscSum⟩
  have uAvoid : UptoAvoid := ⟨uDvs, @h.sAvoid uDvs⟩
  have uPlaces : UptoPlaces := ⟨uAvoid, @h.sPlaces uAvoid⟩
  have uRoch : UptoRoch := ⟨uPlaces, @h.sRoch uPlaces⟩
  have uDegree : UptoDegree := ⟨uRoch, @h.sDegree uRoch⟩
  have uClasses : UptoClasses := ⟨uDegree, @h.sClasses uDegree⟩
  have uSys : UptoSys := ⟨uClasses, @h.sSys uClasses⟩
  have uDescent : UptoDescent := ⟨uSys, @h.sDescent uSys⟩
  have uMartens : UptoMartens := ⟨uDescent, @h.sMartens uDescent⟩
  have uAmGm : UptoAmGm := ⟨uMartens, @h.sAmGm uMartens⟩
  have uIdem : UptoIdem := ⟨uAmGm, @h.sIdem uAmGm⟩
  have uStokes : UptoStokes := ⟨uIdem, @h.sStokes uIdem⟩
  have uParts : UptoParts := ⟨uStokes, @h.sParts uStokes⟩
  have uFibres : UptoFibres := ⟨uParts, @h.sFibres uParts⟩
  have uLogFn : UptoLogFn := ⟨uFibres, @h.sLogFn uFibres⟩
  have uGreen : UptoGreen := ⟨uLogFn, @h.sGreen uLogFn⟩
  have uDirichlet : UptoDirichlet := ⟨uGreen, @h.sDirichlet uGreen⟩
  have uField : UptoField := ⟨uDirichlet, @h.sField uDirichlet⟩
  have uLevel : UptoLevel := ⟨uField, @h.sLevel uField⟩
  have uNear : UptoNear := ⟨uLevel, @h.sNear uLevel⟩
  have uLift : UptoLift := ⟨uNear, @h.sLift uNear⟩
  have uEmb : UptoEmb := ⟨uLift, @h.sEmb uLift⟩
  have uClass : UptoClass := ⟨uEmb, @h.sClass uEmb⟩
  have uRestrict : UptoRestrict := ⟨uClass, @h.sRestrict uClass⟩
  have uZeros : UptoZeros := ⟨uRestrict, @h.sZeros uRestrict⟩
  have uLogSec : UptoLogSec := ⟨uZeros, @h.sLogSec uZeros⟩
  have uKfun : UptoLogDerivFunction := ⟨uLogSec, @h.logDerivFunctionLemmasOf uLogSec⟩
  have uFns : UptoFunctionFieldValue := ⟨uKfun, @h.functionFieldValueLemmasOf uKfun⟩
  have henoughFunctions : UptoEnoughFunctions := ⟨uFns, @h.enoughFunctionsLemmasOf uFns⟩
  have hmittagLefflerForm : UptoMLForm := ⟨henoughFunctions, @h.sMLForm henoughFunctions⟩
  have uMLFun : UptoMLFun := ⟨hmittagLefflerForm, @h.sMLFun hmittagLefflerForm⟩
  have uSheet : UptoSheetSeparation := ⟨uMLFun, @h.sheetSeparationLemmasOf uMLFun⟩
  have uPolar : UptoPolar := ⟨uSheet, @h.sPolar uSheet⟩
  have uSolve : UptoSolve := ⟨uPolar, @h.sSolve uPolar⟩
  have uPoisson : UptoPoisson := ⟨uSolve, @h.sPoisson uSolve⟩
  have uResSum : UptoResSum := ⟨uPoisson, @h.sResSum uPoisson⟩
  have uTrack : UptoTrack := ⟨uResSum, @h.sTrack uResSum⟩
  have uLocalSum : UptoLocalSum := ⟨uTrack, @h.sLocalSum uTrack⟩
  have uZeroSum : UptoZeroSum := ⟨uLocalSum, @h.sZeroSum uLocalSum⟩
  have uSplit : UptoSplit := ⟨uZeroSum, @h.sSplit uZeroSum⟩
  have uSimple : UptoSimple := ⟨uSplit, @h.sSimple uSplit⟩
  have uVanish : UptoVanish := ⟨uSimple, @h.sVanish uSimple⟩
  have uConverse : UptoConverse := ⟨uVanish, @h.sConverse uVanish⟩
  have uGood : UptoGood := ⟨uConverse, @h.sGood uConverse⟩
  have uAbelIf : UptoAbelIf := ⟨uGood, @h.sAbelIf uGood⟩
  have uCanon : UptoCanon := ⟨uAbelIf, @h.sCanon uAbelIf⟩
  have uAbel : UptoAbel := ⟨uCanon, @h.sAbel uCanon⟩
  have uHodge : UptoHodge := ⟨uAbel, @h.sHodge uAbel⟩
  have uOne : UptoOne := ⟨uHodge, @h.sOne uHodge⟩
  have uAlbanese : UptoAlbanese := ⟨uOne, @h.sAlbanese uOne⟩
  have uRiemann : UptoRiemann := ⟨uAlbanese, @h.sRiemann uAlbanese⟩
  have uSym : UptoSym := ⟨uRiemann, @h.sSym uRiemann⟩
  have uInvol : UptoInvol := ⟨uSym, @h.sInvol uSym⟩
  have uOdd : UptoOdd := ⟨uInvol, @h.sOdd uInvol⟩
  have uEven : UptoEven := ⟨uOdd, @h.sEven uOdd⟩
  have uHyper : UptoHyper := ⟨uEven, @h.sHyper uEven⟩
  have uEnergy : UptoEnergy := ⟨uHyper, @h.sEnergy uHyper⟩
  uEnergy

theorem CurveStages.out (h : CurveStages) (t : HasTheta) : ZeroSum ∧ Integral ∧ SumOne ∧ Split ∧ CycleOrth ∧ Simple ∧
    Riemann ∧ OneCurve ∧ NotProduct ∧ Albanese ∧ TorelliLaw ∧ SymLaws ∧ Hyper ∧ EnergyBound ∧ SeesForm :=
  have := h.all
  ⟨Curve.zeroSum, Curve.integral t, Curve.sumOne t, Curve.split t, Curve.cycleOrth, Curve.simple, Curve.riemann,
    Curve.oneCurve t, Curve.notProduct t, Curve.albanese t, Curve.torelliLaw t, Curve.symLaws t, Curve.hyper,
    Curve.energyBound, Curve.seesForm⟩

end AbcNumberFields.Torelli
