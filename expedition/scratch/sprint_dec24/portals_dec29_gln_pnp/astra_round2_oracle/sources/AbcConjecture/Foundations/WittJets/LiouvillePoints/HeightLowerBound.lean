module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.CongruentConfigurations
public import AbcConjecture.Foundations.Heights.LimitSpace.LowerBound
import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderTwist.ResidueIndexing
import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderTwist.Twist

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c) {σ : Type} [Fintype σ]

theorem exists_twist_ord {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.sz (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLimData.Twist, τ.bound ≤ ε ∧
      ∀ x, ip x (W.K Z (ordWt o t)) - ε * nrm x ≤ τ.gain x := by
  set M := nrm (W.K Z (ordWt o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hv, hv₁, hv₂⟩ := OrderTwist.exists_rate M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, h𝔞, gain⟩ := OrderTwist.exists_twist W h o ht (e := ε / 4) (by positivity) hv
  refine ⟨τ, ?_, fun x => le_trans ?_ (gain x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [LimData.Twist.bound, h𝔞]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact OrderTwist.rpow_mul_le τ.m.cast_nonneg hv count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem inner_K_ordWt_le_D {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.sz (z α))
    (x : W.X) : ip x (W.K Z (ordWt o t)) ≤ W.D x := by
  have hx : 0 ≤ nrm x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, gain⟩ := W.exists_twist_ord h o ht (ε := δ / (2 * nrm x + 1)) (by positivity)
  have small : δ / (2 * nrm x + 1) * (2 * nrm x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.twist_gain_le τ x, gain x, mul_le_mul_of_nonneg_right bound hx]

end LimitHeightInequalities
end AbcFoundations.Heights
