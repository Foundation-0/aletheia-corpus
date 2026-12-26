/- Reading edition
Defines the upper triangular shear matrix with diagonal entries one and transforms section
submodules using its symmetric power representation.
-/

import P.NumberFields.S.SaturatedFiltrationFiberBoundsPart3
import P.Auxiliary.M.MatrixGraphSubobjectDegree
import P.Auxiliary.I.IntegralLatticeJetMatrices

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

def shearMatrix4 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def shearedSections {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k) (s : A.CoordPolynomial) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.sectionSubmodule e).map (toFieldMatrix (symPowMatrix (shearMatrix4 s) e))

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
