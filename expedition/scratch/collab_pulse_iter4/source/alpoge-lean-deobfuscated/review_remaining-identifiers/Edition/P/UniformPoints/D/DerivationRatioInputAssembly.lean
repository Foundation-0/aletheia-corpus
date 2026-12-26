/- Reading edition
Constructs the residue bigraded system from growth submodules and reduction modulo p.
The Jacobian and adapted basis hypotheses control the valuations of the coordinates.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.R.ResidueLiftAndConductorBounds
import P.UniformPoints.V.ValuationBoundsForDerivationRatios
set_option autoImplicit false

namespace UniformPoints2.DerivationRatioBounds.C
open Set UniformBounds2.ValuationDescent2.ForwardStep
open UniformBounds2 (ht upper_companion)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
theorem residue_bigraded_system_of_growth (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasis : UniformBounds2.adaptedBasisProperties) (hLocalJacobianBounds : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.C.ResidueBigradedSystem := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ hScalarSub lo cs f coordWeight un hw f' 𝒱 I Θ y h F ι _ _ _ x hDiffBound uy hThetaNe hF
  obtain ⟨t, htDef⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => htDef ▸ one_pos.trans_le (le_max_left _ _)
  have hxLe : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, htDef]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← htDef]
  have hValGt : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have hThetaNe2 : Θ ≠ 0 := fun e => hThetaNe ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨upper_companion φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (hValGt.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => hxLe U j, (hxLe I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d hdNe n0 hAux γ hγ ⟨a, p, hpSpec⟩ ⟨b, q, hqB⟩
  obtain ⟨e1, e2, hDetCond⟩ := curve_valuation_ratio_cases (v := v) (fun i e => hdNe (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (map_log_jacobian_det Δ v) hThetaNe r
  have hLevelTheta : LevelFunction φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have hbSatisfies : LevelFunction φ (b : L) _ := ⟨b.2, hqB⟩
  obtain ⟨m, hm, am⟩ := exists_residue_lift_with_height_bound hAdaptedBasis hLocalJacobianBounds lim hres ε hScalarSub lo cs f coordWeight un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) hdNe n0 hAux hγ
    (by rw [e1]; exact ⟨a.2, hpSpec⟩) (by rw [e1, ← e2, mul_left_comm]; exact hbSatisfies.mul hLevelTheta)
  have hBound := level_function_div lo hm hLevelTheta hThetaNe
  rw [mul_div_mul_left _ _ un.1, hDetCond] at hBound
  have hDiffI := hDiffBound I (.inl rfl)
  refine ⟨⟨_, hBound.1⟩, ⟨fun U k => ?_, b1 hLocalJacobianBounds f hDiffI.1 hThetaNe2 hDiffI.2 (am I hDiffI.1) (mul_pos (pow_pos (one_pos.trans hValGt) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, hBound.2⟩
  · have hDiffU := hDiffBound U (.inr k)
    exact b2 hLocalJacobianBounds f hDiffU.1 hThetaNe2 hDiffU.2 (am U hDiffU.1) hJacobianOrBasis n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hValGt (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end UniformPoints2.DerivationRatioBounds.C
