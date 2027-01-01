import Erdos1183.TerminalBinary
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Field.Rat

/-! Finite-dimensional obstruction to many pairwise perpendicular
nonzero differences in independent blocks. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {r : ℕ}

theorem orthogonal_card (F : Finset (Fin r → ℚ))
    (hn : ∀ v ∈ F, v ≠ 0) (ho : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ⬝ᵥ v = 0) :
    F.card ≤ r := by
  have hlin : LinearIndependent ℚ (fun x : ↥F => x.1) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf x
    have h := congrArg (fun v => v ⬝ᵥ x.1) hf
    rw [sum_dotProduct,zero_dotProduct,sum_eq_single x] at h
    · rw [smul_dotProduct,smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (mt dotProduct_self_eq_zero.mp (hn x.1 x.2))
    · intro y _ hy
      rw [smul_dotProduct,ho _ y.2 _ x.2 (fun h => hy (Subtype.ext h)),smul_zero]
    · simp
  have := hlin.fintype_card_le_finrank
  simpa [Module.finrank_pi] using this

end Erdos1183.Terminal
