import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cleared integer inequalities enclose the root. The last lemma extracts
a ratio limit from a coefficient asymptotic with a nonzero leading term. -/
namespace InverseThueMorse

def Q : ℕ := 10^36
def M : ℕ := 1405177106052044382954383665084982310

/-- Numerator of the seven-factor product, including the prefactor (1+x)^2. -/
def partialNumerator (m : ℕ) : ℕ :=
  (m+Q)^2 * (([2,4,8,16,32,64,128] : List ℕ).map (fun e => m^e - Q^e)).prod

theorem upper_test : partialNumerator M < M^256 := by decide +kernel

theorem lower_test :
    (M+1)^256 * ((M+1)^256-Q^256) <
      partialNumerator (M+1) * ((M+1)^256-2*Q^256) := by decide +kernel

open Filter
open scoped Topology

theorem ratio_of_scaled_limit {a : ℕ → ℝ} {L C : ℝ} (hL : L ≠ 0) (hC : C ≠ 0)
    (h : Tendsto (fun n => a n / L^n) atTop (𝓝 C)) :
    Tendsto (fun n => a (n+1) / a n) atTop (𝓝 L) := by
  have hnext := h.comp (tendsto_add_atTop_nat 1)
  have hquot := (hnext.div h hC).mul_const L
  rw [div_self hC, one_mul] at hquot
  convert hquot using 1
  funext n
  change a (n+1) / a n = ((a (n+1) / L^(n+1)) / (a n / L^n)) * L
  by_cases ha : a n = 0
  · simp [ha]
  · rw [pow_succ]
    field_simp

end InverseThueMorse
