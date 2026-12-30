module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem realizeIndependentAt_of_stages (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    (hPrimeOf : TwistedRelationsPrimeOf) (hTrOf : TwistedRelationsTrdegOf)
    (hQP : ThetaQuasiPeriodic) (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (hAbs : AbsolutelyPrimeTransfer) (hEq : PrimeEqOfTrdeg) (hOuterActionDescentFourthImplication : RealizeIndependentAtOf)
    (hZero : RealizeIndependentAtZero) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    RealizeIndependentAt g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact hZero M hM
  · exact hOuterActionDescentFourthImplication hAn hNull (hPrimeOf hAn) (hTrOf hAn hQP hImm hBound) hAbs hEq g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem realizeIndependent_of_stages (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    (hPrimeOf : TwistedRelationsPrimeOf) (hTrOf : TwistedRelationsTrdegOf)
    (hQP : ThetaQuasiPeriodic) (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (hAbs : AbsolutelyPrimeTransfer) (hEq : PrimeEqOfTrdeg) (hOuterActionDescentFourthImplication : RealizeIndependentAtOf)
    (hZero : RealizeIndependentAtZero) (hRI : RealizeIndependentOf)
    (hCore : ThetaRelationsOverLLevels) : RealizeIndependent :=
  hRI (fun _ => ⟨2, two_pos, fun M hM hdiv =>
    realizeIndependentAt_of_stages hAn hNull hPrimeOf hTrOf hQP hImm hBound hAbs hEq hOuterActionDescentFourthImplication hZero
      _ M hM hdiv⟩) hCore

theorem thetaFieldConstantsAt_of_stages (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    (hPrimeOf : TwistedRelationsPrimeOf) (hTrOf : TwistedRelationsTrdegOf)
    (hQP : ThetaQuasiPeriodic) (hImm : ThetaMapImmersionEven) (hBound : ThetaFormsBound)
    (hAbs : AbsolutelyPrimeTransfer) (hEq : PrimeEqOfTrdeg) (hOuterActionDescentFourthImplication : RealizeIndependentAtOf)
    (hZero : RealizeIndependentAtZero) (hConstOf : ThetaFieldConstantsAtOf)
    (hAlgOf : ThetaFieldAlgebraicInLOf) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    ThetaFieldConstantsAt g M hM :=
  hConstOf hAn hNull g M hM
    (realizeIndependentAt_of_stages hAn hNull hPrimeOf hTrOf hQP hImm hBound hAbs hEq hOuterActionDescentFourthImplication hZero
      g M hM h2)
    (hAlgOf (hPrimeOf hAn) g M hM)

end AbcNumberFields.ThetaHeights
