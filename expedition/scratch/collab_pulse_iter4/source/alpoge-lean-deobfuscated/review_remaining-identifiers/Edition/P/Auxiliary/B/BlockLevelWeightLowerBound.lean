/- Reading edition
Approximates Gram pairings against families with block level weights by local data with
small error, and concludes these Gram pairings are bounded above by the height function D.
-/

module

public import P.Auxiliary.C.CongruentFamilyDistanceBound
public import P.Auxiliary.H.HeightEstimateLowerBounds
import P.Auxiliary.U.UniformResiduesToStabilizers
import P.Auxiliary.F.FloorWeightRoundingAndParameterChoice

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {σ : Type} [Fintype σ]

theorem exists_local_data_gram_lower_bound {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toHeightModel.LocalPointData, τ.bound ≤ ε ∧
      ∀ x, pairing2 x (W.K Z (blockLevelWeights o t)) - ε * norm2 x ≤ τ.weightedBusemannSlopeSum x := by
  set N := norm2 (W.K Z (blockLevelWeights o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, hVPos, hVSmall, hParamBound⟩ := Approximation13.exists_pos_mul_and_rpow_le N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, hApproximation, hg⟩ := Approximation13.exists_local_data_approx_blocks W h o ht (by positivity : 0 < ε / 4) hVPos
  have hApproxBound := Approximation13.rpow_three_quarters_mul_le (Nat.cast_nonneg τ.m) hVPos hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [HeightModel.LocalPointData.bound, hApproximation]
    nlinarith [mul_le_mul_of_nonneg_right hApproxBound (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right hVSmall (dist_nonneg : 0 ≤ norm2 x)]

theorem block_gram_le_height {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α))
    (x : W.X) : pairing2 x (W.K Z (blockLevelWeights o t)) ≤ W.D x := by
  have hx : 0 ≤ norm2 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.exists_local_data_gram_lower_bound h o ht (ε := δ / (2 * (norm2 x + 1))) (by positivity)
  have := W.bound3 τ x
  have : δ / (2 * (norm2 x + 1)) * norm2 x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end HeightEstimateModel
end AuxiliaryTheory.GrowthScaleModels
