/- Reading edition
Combines analytic, algebraic and counting hypotheses to derive both the effective mixed
and the effective Jacobi Zilber–Pink statements simultaneously.
-/

import P.MixedShimura.E.EffectiveMixedZilberPinkAssembly
import P.MixedShimura.T.TorusSlotCoordinateMonomials
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial ZilberPink3 ZilberPink3.ProjectiveTransfer
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le E_comp E_mono E_mono_index le_E le_E_of_le le_E_one_of_Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem importedMixedShimuraEffectiveBound (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (go : UniformThetaBoundsAndRelations) (al : dimensionFormula 6) (mu' : datumExists 6)
    (z : LiftedFinitenessCount) : EffectiveMixedZilberPink ∧ EffectiveJacobiZilberPink :=
  have sp : LevelThreeSpecialSetSpec := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨effective_mixed_zilber_pink G l k b hSpecial3 go sp z, projective_transfer_of_auxiliary_hypotheses G l k b hSpecial3 go sp mu' z⟩
end MixedShimura2.ProjectiveTransfer
