/- Reading edition
Combines optimal subvariety inputs, Lie and analytic results, form characterization,
coordinate comparisons and slice dimension results into a common condition for each genus.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions
import P.SpecialSubvarieties.L.LinearCoordinateFamiliesAndScaling

set_option autoImplicit false
namespace ShimuraComponentBounds.OptimalSubvarietyBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum

theorem main_theorem11 (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) : RationalPeriodMapEventually := fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g)
    (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (level_locus_subvariety_and_dim a d quadratic_limit_of_bounded_defect al g))) fun M M0 ⟨⟨c, hWitness, hWeightBound⟩, quadratic_limit_of_bounded_defect, a0⟩ hNilpotent r B κ _ θ 𝒯 b => by
  have hDetProd2 := a.b.hMLeB2 g r M c hWitness hWeightBound
  obtain ⟨⟨hFamilyPrime, hPeriodModel⟩, -⟩ := a.b.hDefMatrix g r M c hWitness hWeightBound
  obtain ⟨𝒟, -⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family a.l.hMatrixInput hDetProd2 hPeriodModel
  obtain ⟨hFirstBound, hWeighted⟩ := (quadratic_limit_of_bounded_defect r ⊥ 𝒟 hNilpotent B κ θ 𝒯 b).1
  refine ⟨⟨M0, hNilpotent, ⟨c, hWitness, hWeightBound⟩, 𝒯, b⟩, ⟨hFirstBound, hWeighted⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 hNilpotent B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (hWeighted.ne z m')
    obtain ⟨n1, hRightNe⟩ := mul_ne_zero_iff.1 n
    obtain ⟨hLeftNe, hRightNe2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := hDetProd2.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 hRightNe2) hRightNe, funext fun i =>
      (eq_div_of_mul_eq hRightNe (congrFun e (i, k.2))).trans (by simp only [stateAt, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 hLeftNe) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [stateAt, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((hDetProd2.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end ShimuraComponentBounds.OptimalSubvarietyBounds
