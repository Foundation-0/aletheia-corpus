import AbcConjecture.NumberFields.Effective.ScaleStructure.ThresholdStatement
import AbcConjecture.NumberFields.Effective.Lifts
import AbcConjecture.NumberFields.Effective.ScaleStructure.Arithmetic
import AbcConjecture.NumberFields.Effective.ScaleStructure.ErrorBounds
import AbcConjecture.NumberFields.Effective.ScaleStructure.CurveBound
import AbcConjecture.NumberFields.Effective.ScaleStructure.ThresholdBound
import AbcConjecture.NumberFields.Effective.ScaleStructure.KappaBounds
import AbcConjecture.NumberFields.Effective.ScaleStructure.LevelExists
import AbcConjecture.NumberFields.Effective.ScaleStructure.Lifts
import AbcConjecture.NumberFields.Effective.ScaleStructure.MostPrimes
import AbcConjecture.NumberFields.Effective.ScaleStructure.SmallNumbers
import AbcConjecture.NumberFields.Effective.ScaleStructure.IntervalPrimes
import AbcConjecture.NumberFields.Effective.ScaleStructure.Existence
import AbcConjecture.NumberFields.Effective.ScaleStructure.Zeta

noncomputable section
namespace AbcNumberFields.E
open AbcFoundations

theorem liftsAtAll : LiftsAtAll :=
  fun d _ h _ _ _ _ _ _ _ h₀ mn mC₀ mC₁ mC hb hc hT hs => AbcNumberFields.Lifts.liftsAt d h h₀ mn mC₀ mC₁ mC hb hc hT hs

theorem effectiveSetup_holds : EffectiveSetup :=
  effectiveSetup_of_parts ScaleData.existsTiledExactSetup_holds liftsAtAll ScaleData.setupArithmetic_holds

theorem existsScaleAboveThreshold_holds : ExistsScaleAboveThreshold :=
  existsScaleAboveThreshold_of_effectiveSetup effectiveSetup_holds ScaleData.fWLePreF

theorem setupLemmas_holds : SetupLemmas :=
  setupLemmas_of_parts ScaleData.bdMono ScaleData.bdMul ScaleData.bdAdd ScaleData.bdPow ScaleData.bdSqrt ScaleData.bdNat ScaleData.bdSum
    ScaleData.mostMono ScaleData.mostAnd ScaleData.mostAll ScaleData.mostExists ScaleData.mostOfForall ScaleData.mostOfSum ScaleData.mostNotDvd
    ScaleData.existsTiledExactSetup_holds liftsAtAll ScaleData.setupArithmetic_holds ScaleData.existsLevOf ScaleData.scaleSumLifts_holds₂ ScaleData.curveTile
    ScaleData.IntervalPrimes.winCard ScaleData.kapNum ScaleData.IntervalPrimes.levWinOf ScaleData.levLiftsOf ScaleData.levCbOf ScaleData.levZeta ScaleData.numSmall

end AbcNumberFields.E
