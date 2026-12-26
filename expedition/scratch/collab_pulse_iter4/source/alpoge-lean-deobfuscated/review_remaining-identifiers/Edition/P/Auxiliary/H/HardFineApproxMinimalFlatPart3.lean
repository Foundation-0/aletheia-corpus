/- Reading edition
Uses the four-point violation implied by hardness of fine approximation to obtain a flat
realization and hence minimal flat Liouville data.
-/

module

public import P.Auxiliary.A.AdmissibleFlatValuationTransferPart2
public import P.Auxiliary.F.FourPointViolationDiagonalApprox
public import P.Auxiliary.F.FlatPlaneFunctionalAsHalfSupportIntegralPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem hardFineApprox.minimalFlatData_nonempty (h : hardFineApprox) : Nonempty MinimalFlatLiouvilleData :=
  RealizableByFlat.minimalFlatData_nonempty h.violation_of_hardFineApprox.realizableByFlat

end AuxiliaryTheory
