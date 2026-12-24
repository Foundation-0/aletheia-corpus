/- Reading edition
Combines analytic, embedding, Galois and level inputs to prove the target property for
every growth function satisfying the ground relation.
-/

import P.SpecialSubvarieties.S.SiegelTestsFromLevelBounds
import P.SpecialSubvarieties.J.JacobiCoefficientDataExistence
import P.SpecialSubvarieties.E.ExplicitTowerHeightBounds
import P.SpecialSubvarieties.C.CutOutFromGrowthEstimates
import P.SpecialSubvarieties.M.MonotoneBoundsAndFirstBranch

set_option autoImplicit false
namespace ShimuraComponentBounds.IsProductDecomp
open MixedShimura3 PureShimuraBounds2.B
theorem subgroup_bound_of_coset_cover (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) (hProd5 : GaloisEquivThetaRatios) (go : ZilberPink3.UniformThetaBoundsAndRelations) (li : BoundedGeneralizedInverse) (intCast_mulVec_eq : ApproximableFamilyFromKillingTrace) (sp : BoundedDiagonalTorsion) (hThetaChar2 : ThetaCharacterExists) (mu : GradingLevelBounds) :
    ∀ F, PureShimuraBounds2.MonotoneWithAckermannLowerBound F → ThetaUpperBounds F :=
  first_branch_reduction_holds a.b.hB1 a.l.orbitEquiv (toPaired a go mu) (filteredWindow x.lv go intCast_mulVec_eq sp hThetaChar2 mu) (sum_inclusion_projection li) (main_of_inputs9 a x idealUnit hProd5)
end ShimuraComponentBounds.IsProductDecomp
