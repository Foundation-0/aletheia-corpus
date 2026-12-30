import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.SectionDegreeStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcNumberFields.DegreeFree

namespace SectionDegree

theorem log_two_mul_mul_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end SectionDegree

theorem sectionDegree (gam : CurveA.GamLower) : SectionDegree := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := SectionDegree.log_two_mul_mul_nonneg E.H E.RR hR
  have hsq : 0 ≤ (E.RR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end AbcNumberFields.DegreeFree.Laws.CurveB
