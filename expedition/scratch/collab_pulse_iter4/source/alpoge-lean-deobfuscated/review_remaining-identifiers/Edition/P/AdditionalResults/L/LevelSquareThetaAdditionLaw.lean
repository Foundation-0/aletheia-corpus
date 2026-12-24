/- Reading edition
Shows that theta coordinates of level r² satisfy a bihomogeneous addition law when r ≥ 2
is invertible and the abstract theta and renaming hypotheses hold.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.P.ProjectiveTorusParametrizationAxioms
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
namespace LevelFourTheta

section
open MvPolynomial TwistedTheta

end

open PiIExponential

end LevelFourTheta

open LevelFourTheta

theorem level_square_coords_addition_law {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : RatCharSpace (Fin g) → k} (h : AbstractTheta r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : NonvanishingOnTorsionCosets r θ) : HasBihomogeneousAdditionLaw r (levelThetaCoord (r ^ 2) E θ) := addition_law_of_theta_relations h hr h₀ hs

end ThetaArithmetic.T
