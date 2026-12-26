/- Reading edition
Defines level-indexed property bundles for the Zilber–Pink argument, including a dimension
matching condition for optimal subvarieties and realizability of modular points, plus a
divisibility fact for admissible levels.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations

set_option autoImplicit false
namespace MixedCoordinateModels
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum Siegel2.F
def optimalDimFormula (k : ℕ) : Prop := ForAllBaseCoordinates k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x →
  Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) ∧ dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) = hFinMod l x
structure IsTrivialOn (k : ℕ) : Prop where
  (lb : OptimalSubvarietyHypotheses2 k) (mod : ProductModelAndOrbitCriterion k) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs k) (cl : ClosedPullbackFromCombinedDomain k) (level_saturated_slices_proof : LevelSaturatedSlicesClosed k) (alg : SliceSubvarietyAndDimension k) (level_locus_subvariety_and_dim : optimalDimFormula k) (lie_domain_cover_of_algebraicity : FamilyCriterionAndCountableCover k) (as : CurveTranscendenceBound k)
  (jump2 : CurveCriterionForLift k) (hLevelEight : FiberConditionOfNoLift k) (scheme_conjugation_compatibility : ∀ S, SchemeConjugationCompatibility k S) (spec : ∀ S, SchemeSpecializationData k S) (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed k) (hPrimeCase : FormClosedImpliesCoordinateClosed k) (bounded_family_statement_holds : CountingImpliesPositiveDimensionalLift k) (relfinrank_bounds_of_orbit_card : ProductFamilyBoundCriterion k)
structure IsAdmissibleData2 (k : ℕ) : Prop extends IsTrivialOn k where
  (rel : ProductCorrespondenceClosedOverField k) (refinement_of_inputs : SliceCorrespondenceWithDimension k)
def hasModularRealizations (k : ℕ) (S : Scheme2) : Prop := ∀ g, ZilberPink3.holdsAtLevel k g fun M => ∀ a : LayeredIndex g M, Nonempty (QuasiperiodicLift S a)
theorem residue_zero_iff_exists_nsmul {k g M : ℕ} (l : ZilberPink3.logT k g M) : 3 ∣ M :=
  l.dvd_of_le (by norm_num) (GrowthBounds.le_E_of_le k (by omega))
end MixedCoordinateModels
