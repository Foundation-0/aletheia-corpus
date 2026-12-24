/- Reading edition
Combines two number field integrality hypotheses with the growth condition on F to derive
the required estimate at its 99-fold iterate.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion
import P.SpecialPoints.U.UniformThetaTransportRequirements
import P.PureShimura.S.SubalgebraGradientModelBounds

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2 Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A
variable {F : Sc}
theorem iterate99_bound_of_integrality (g : MonotoneWithAckermannLowerBound F) (sl : LatticeExpressionJoinBound.BoundedToriAndFrameReductions F) (ignoreExtra : LatticeExpressionJoinBound.positiveRepresentationTraceBounds F) : X.uniformPeriodModelSizeTransfer (hxPolar F) := fun D R s hLevel ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (domain_bound_ground_iterate g s 97) hLevel).2.2.1
  obtain ⟨⟨chart, hChart⟩, hPeriodModel, -⟩ := dt.cut.chartData2
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => chart (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (hChart _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mem_span_iff_functionals.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (ratToComplex_ad_mulVec y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_centralizer_iff2.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_mul_vec_antisymm x y))).resolve_left u
  replace sp := sp j
  obtain ⟨periodData, hRatSymp, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp periodData
  generalize U j = U at hU P sp periodData
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := ignoreExtra D _ ⟨chart, hChart⟩ hPeriodModel ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, periodData, hRatSymp, r2, sp⟩
  exact iterate99_unfold_twice F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end PureShimuraBounds2.J
