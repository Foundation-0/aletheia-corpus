module

public import AbcConjecture.Foundations.HarderNarasimhan.Contact
public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.Sequence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem ContactBounds.le_inner_sub_inner {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (p p' y y' : X) :
    ip y y' - √(dist p p' ^ 2 + nrm y ^ 2 - 2 * (ip p' y - ip p y)) * nrm y' ≤ ip p' y' - ip p y' := by
  have near : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + nrm y ^ 2 - 2 * (ip p' y - ip p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := coneInner_box_superadditive p' p y
    rw [dist_sq_eq, dist_sq_eq, nrm_box_sq, coneInner_comm _ p', coneInner_comm p p']
    linarith
  have h₁ := (product_sub_product_le y' _ _).trans (mul_le_mul_of_nonneg_left near (nrm_nonneg y'))
  have h₂ := coneInner_box_superadditive y' p y
  rw [coneInner_comm y y', coneInner_comm p' y', coneInner_comm p y']
  linarith

namespace Curve
variable (c : Curve M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def incr (z z' : M.F) (q : ℕ) : ℝ := ip (jetLabel z' q) (c.jet g hg q) - ip (jetLabel z q) (c.jet g hg q)

theorem tendsto_incr (z z' : M.F) :
    Tendsto (fun q : ℕ => c.incr hg z z' q / q) atTop (𝓝 (c.con g z' - c.con g z)) := by
  simpa only [incr, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_con hg z').sub (c.tendsto_con hg z)
end Curve

theorem ContactBounds.le_of_slopes {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (hv : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hv fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem ContactBounds.tendsto_slope (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem ContactBounds.sqrt_mul_sqrt (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end HarderNarasimhan
end AbcFoundations
