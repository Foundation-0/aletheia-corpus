/- Reading edition
Proves that an element of a function field lying in every valuation ring containing the
constants is itself a constant, since it is integral and hence algebraic over the base.
-/

module
public import P.Arithmetic.I.IntegralBasisStatements
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

namespace EverywhereIntegralIsConstant

theorem is_integral_of_mem_all_valuation_subrings {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, ContainsConstants k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, hLeV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => hLeV (isIntegral_algebraMap (x := c)))

end EverywhereIntegralIsConstant

theorem constants_of_mem_all_valuations : EverywhereIntegralIsConstant := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (EverywhereIntegralIsConstant.is_integral_of_mem_all_valuation_subrings hx).isAlgebraic

end ArithmeticCore.HankelDeterminantsAndCurves
