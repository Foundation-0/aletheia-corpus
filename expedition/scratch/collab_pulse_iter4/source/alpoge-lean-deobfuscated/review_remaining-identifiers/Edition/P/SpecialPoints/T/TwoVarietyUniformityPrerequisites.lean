/- Reading edition
Defines the integral spanning estimate, graph denominator bound and base point transport
needed to deduce the two variety statement from the core hypotheses.
-/

import P.SpecialPoints.F.FirstEffectiveCompanionStatement
import P.SpecialPoints.A.AutomorphicReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.G
open PureShimura2

def MinimalSubspaceSpanBound : Prop := ∀ (D : Datum2) R, ScaleAtLeast65536 R → Small2 D.L R → ∀ U y X, D.IsAdmissibleExtension U y → D.hFinMod U y ≤ D.sd y → LinearGroup.SpannedByBounded U X →
  LinearGroup.SpannedByBounded (D.partner y) ((X + 2) ^ A 9 R)
def BoundedDenominator : Prop := LinearGroup.ForAllThetaCoordinateModels fun D D' E e => ∀ R, ScaleAtLeast65536 R → E.n ≤ R → ∀ (G : RationalSubspace E.n) (X : ℕ), LinearGroup.SpannedByBounded G X → (∀ b, LinearGroup.prob e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : Vec2 D.n ℤ) (b : Vec2 D'.n ℚ), LinearGroup.prob e (matrixCentralizer a) b ∈ G → ∃ t, (N : ℚ) • b = matrixCentralizer t
def transferAcrossDomain : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ J' ∈ hermitianDomain2 L J, ∀ M R r (θ' : Fin r → Frame2 L J' → ℂ) ζ k,
  ImportedModel L J' θ' M R ζ → EffectiveSubspaceAndDenominatorBounds L J' θ' M ζ k → ∃ θ : Fin r → Frame2 L J → ℂ, ImportedModel L J θ M R ζ ∧ EffectiveSubspaceAndDenominatorBounds L J θ M ζ k
def uniformFromCore : Prop := PureShimuraBounds2.F.SpecialStructureSpec → PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds → MinimalSubspaceSpanBound → BoundedDenominator → transferAcrossDomain → ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → importedTwoVarietyStatement

end PureShimuraBounds2.G
