module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Deductions
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.GradedIntegralClosure
public import AbcConjecture.NumberFields.Preliminaries.SpreadingOut.GenericRegular
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ThetaRealisation
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameAlgebraic
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.HeightOnePrimes
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.AssociatedPrimeHeightOne
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.CodimensionTwoBoundary
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ExistsOutsideSubspaces
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameJacobianAlgebraicValues
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.GradedNormalisation
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.GradedUnitsIntegrallyClosed
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralClosureModuleFinite
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralClosureNormal
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralHomogeneousComponents
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralHomogeneousFractions
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.KrullDimensionIntegralExtension
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.LocalMaximalIdealPrincipal
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.LocalizationIntersection
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.KrullDimensionHypersurface
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralOverIdealRadical
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.RegularOutsideSubspaces
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.RegularPairDivisibility
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.RegularPairModuloPrimes
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ThetaRingIntegralForm
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ThetaRingRational
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.UnitIdealAway
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.VandermondeComponents

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

theorem integralClosureFinite : IntegralClosureFinite :=
  integralClosureFinite_of integral_closure_module_finite_holds
    integral_closure_normal_of_finite_holds

theorem framesGenerateUnitIdeal : FramesGenerateUnitIdeal :=
  framesGenerateUnitIdeal_of radical_of_integral_over_ideal_holds
    unit_ideal_of_radical_membership_holds

theorem associatedPrimeHeightOne : AssociatedPrimeHeightOne :=
  associatedPrimeHeightOne_of local_maximal_ideal_principal_holds
    associated_prime_height_one_of_local_holds

theorem normalCodimTwoRegular : NormalCodimTwoRegular :=
  normalCodimTwoRegular_of associatedPrimeHeightOne regular_outside_subspaces_holds
    exists_outside_subspaces_holds

theorem regularPairIntersection : RegularPairIntersection :=
  regularPairIntersection_of regular_pair_dvd_holds localization_intersection_of_dvd_holds

theorem codimTwoOfBoundary : CodimTwoOfBoundary :=
  codimTwoOfBoundary_of quotient_principal_krull_dim_holds krull_dim_of_integral_injective_holds
    affine_height_one_coheight_of_holds codim_two_of_boundary_of_holds

theorem gradedIntegralClosure : GradedIntegralClosure :=
  gradedIntegralClosure_of integral_components_of_graded_holds
    graded_units_integrally_closed_holds

theorem genericFlatnessAway : GenericFlatnessAway :=
  fun D R _ _ _ _ _ => SmoothFamily.exists_flat_away D R

theorem nonZeroDivisorBaseChange : NonZeroDivisorBaseChange :=
  fun D _ _ _ _ _ _ _ hg => SmoothFamily.exists_forall_tmul_mem_nonZeroDivisors (A := D) hg

theorem weaklyRegularBaseChange : WeaklyRegularBaseChange :=
  fun D _ _ _ _ _ _ _ h => SmoothFamily.exists_forall_isWeaklyRegular_tmul (A := D) h

theorem regularPairModP : RegularPairModP :=
  regularPairModP_of genericFlatnessAway nonZeroDivisorBaseChange weaklyRegularBaseChange
    regular_pair_mod_p_of_holds

theorem intersectionModP : IntersectionModP :=
  intersectionModP_of regularPairModP regularPairIntersection

theorem gradedNormalisation : GradedNormalisation :=
  graded_normalisation_of_holds integralClosureFinite
    (integral_homogeneous_fractions_of_holds integralClosureFinite vandermonde_components_holds)

theorem thetaRing (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (wE : ε → ℕ) (hA : ThetaAnalytic g M E wE) : ThetaRing g M :=
  thetaRing_of theta_ring_rational_of_holds theta_ring_of_rational_holds gradedNormalisation g M ε
    E wE hA

theorem frameAlgebraicOut (h : FrameJacobianIntegral) : AbcNumberFields.ThetaHeights.FrameAlgebraicOut :=
  frame_algebraic_out_of_holds h

end AbcNumberFields.ThetaHeights.Ring
