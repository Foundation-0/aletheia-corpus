import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations HCone

namespace ConeFibre

variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem dist_box_le_zero {h z V : X} {c : ℝ≥0} {κ : ℝ} (hhz : (c + 2) * nrm z ^ 2 - κ ≤ ip h z)
    (hhV : dist h V ≤ c * nrm z) (hzV : ip z V = 2 * nrm z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := coneInner_box_superadditive h (c • z) V
  rw [coneInner_smul_right] at hy
  have hn := nrm_box_sq (c • z) V
  rw [nrm_smul, coneInner_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * nrm z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hhV 2
  rw [dist_sq_eq] at hsq
  have hd := dist_sq_eq h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_two_smul {z V : X} {κ : ℝ} (hVV : ip V V + 4 * nrm z ^ 2 - 4 * ip z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq V ((2 : ℝ≥0) • z)
  rw [nrm_smul, coneInner_smul_right, ← coneInner_self, coneInner_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem dist_box_smul_le (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_box_smul c 2 z]
  simpa using dist_box (c • z) V (c • z) ((2 : ℝ≥0) • z)

end ConeFibre

theorem coneFibre : ConeFibre := by
  intro p _ _ W h z V c κ hhz hhV hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (ConeFibre.dist_box_le_zero hhz hhV hzV) (ConeFibre.dist_box_smul_le z V c)
    _ = √(2 * κ) := by rw [zero_add, ConeFibre.dist_two_smul hVV]

end AbcNumberFields.DegreeFree.Continued.Curve
