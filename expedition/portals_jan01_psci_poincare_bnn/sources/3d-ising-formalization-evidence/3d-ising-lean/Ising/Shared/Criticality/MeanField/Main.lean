import Ising.Shared.Criticality.PlusStates.Interface
import Ising.Shared.Criticality.MeanField.Limit

/-!
# Mean-field lower bound for the spontaneous magnetization (interface statement)

`spontaneousMagnetization_sq_ge`: for `β ≥ β_c`, `M(β)² ≥ 1 - β_c / β`; in particular
`M(β) > 0` for `β > β_c` and `M(β) ≥ ((β - β_c) / β)^{1/2}`. This file holds the statement
used by the rest of the development.
-/

namespace Ising3D

/-- **Mean-field lower bound for the spontaneous magnetization.** For `β ≥ β_c`,
`1 - β_c / β ≤ M(β)²` (Duminil-Copin–Tassion differential inequality with a ghost field,
using `φ_β(S) ≥ 1` for every finite `S ∋ 0` when `β ≥ β_c`). -/
theorem spontaneousMagnetization_sq_ge {β : ℝ} (hβ : criticalCoupling ≤ β) :
    1 - criticalCoupling / β ≤ spontaneousMagnetization β ^ 2 := by
  exact magMF_spontaneousMagnetization_sq_ge hβ

/-- **Positivity of the spontaneous magnetization above the critical coupling.** For
`β > β_c`, `M(β) > 0`: `M(β)² ≥ 1 - β_c / β > 0` and `M(β) ≥ 0`. -/
theorem spontaneousMagnetization_pos_of_criticalCoupling_lt {β : ℝ}
    (hβ : criticalCoupling < β) : 0 < spontaneousMagnetization β := by
  have h := spontaneousMagnetization_sq_ge hβ.le
  have hβ0 : 0 < β := criticalCoupling_pos.trans hβ
  have hpos : 0 < 1 - criticalCoupling / β := by
    rw [sub_pos, div_lt_one hβ0]
    exact hβ
  rcases (spontaneousMagnetization_nonneg β).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h
    nlinarith

/-- **Square-root lower bound for the spontaneous magnetization.** For `β ≥ β_c`,
`((β - β_c) / β)^{1/2} ≤ M(β)`. -/
theorem spontaneousMagnetization_sqrt_le {β : ℝ} (hβ : criticalCoupling ≤ β) :
    Real.sqrt ((β - criticalCoupling) / β) ≤ spontaneousMagnetization β := by
  have h := spontaneousMagnetization_sq_ge hβ
  have hβ0 : 0 < β := criticalCoupling_pos.trans_le hβ
  have he : (β - criticalCoupling) / β = 1 - criticalCoupling / β := by
    rw [sub_div, div_self hβ0.ne']
  rw [he]
  exact Real.sqrt_le_iff.2 ⟨spontaneousMagnetization_nonneg β, h⟩

end Ising3D
