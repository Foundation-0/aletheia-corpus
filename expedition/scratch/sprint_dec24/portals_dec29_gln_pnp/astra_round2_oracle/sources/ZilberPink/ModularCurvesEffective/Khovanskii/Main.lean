import Mathlib
import ZilberPink.Modular.Reduction.RamanujanEquations
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainPolynomials
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainLift
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainLinear
import ZilberPink.ModularCurvesEffective.Khovanskii.PolynomialChains
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part01
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part02
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part03
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part04
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part05
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainPullback
import ZilberPink.ModularCurvesEffective.Khovanskii.DivisorSumSeries
import ZilberPink.ModularCurvesEffective.Khovanskii.PullbackEstimate
import ZilberPink.ModularCurvesEffective.Khovanskii.CompactPiece
import ZilberPink.ModularCurvesEffective.Khovanskii.CuspPiece
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularBound
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.Final

theorem J0_holds : J0 := J0_of ZilberPinkModular.Z.ramanujan_differential_equations

theorem complex_khovanskii_step_holds : K7 :=
  complex_khovanskii_step_of K1_holds K2a_holds K2b_holds K2c_holds K4a_of (transversalRayLifting_of K4a_of) (K5_of K1_holds K4a_of (transversalRayLifting_of K4a_of)) K6_of

theorem khovanskiiBoundEisenstein_holds : KhovanskiiBoundEisenstein :=
  khovanskiiBoundEisenstein_of K3_of (J1_of J0_holds K1_holds K2a_holds K2b_holds K2c_holds K2d_holds
    (K8_of K1_holds K2a_holds K2b_holds K2c_holds complex_khovanskii_step_holds)) (J2_of J0_holds K1_holds K2d_holds)
    (J3_of J0_holds K1_holds K2d_holds)

theorem J5_holds : J5 := J5_of J0_holds khovanskiiBoundEisenstein_holds

end ModularCurvesEffective.K.Final
