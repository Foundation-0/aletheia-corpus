/- Reading edition
Proves that two valuation subrings representing curve points coincide whenever one
contains the other under the stated field hypothesis.
-/

module
public import P.Arithmetic.N.NearPlaceCountViaApproximation

@[expose] public section

namespace ArithmeticCore.HankelDeterminantsAndCurves

theorem curve_valuation_eq_of_le : RationalPlacesIncomparable := by
  intro F K _ _ _ _ O O' hO hOPrime hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := hOPrime.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end ArithmeticCore.HankelDeterminantsAndCurves
