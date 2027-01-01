import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Supplements.Connections.HighTemperature

set_option autoImplicit false

/-!
# Paper II challenge: C75 (section 8: the critical responses)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-- **C75 (eq:critical-responses).** Near `K = 0`, with `y = e^{-4K}` and
`U_n = ξ₀^n B_n(y)`, `ξ₀ = (1 - y)/4`: `χ₂ = ∂_h² ψ_3D|_{h=0} = 1 + 2 Σ_{n ≥ 1} U_n` and
`χ₄ = ∂_h⁴ ψ_3D|_{h=0} = -2 - 4 Σ_{n ≥ 1} (3n + 1) U_n`, both series converging. -/
theorem critical_responses : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, 0 ≤ K → K < K₀ →
    let y := Real.exp (-4 * K)
    Summable (fun n : ℕ ↦ ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y) ∧
    Summable (fun n : ℕ ↦ (3 * ((n : ℝ) + 1) + 1) * ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y) ∧
    iteratedDeriv 2 (pressure3D y) 0 =
      1 + 2 * ∑' n : ℕ, ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y ∧
    iteratedDeriv 4 (pressure3D y) 0 =
      -2 - 4 * ∑' n : ℕ, (3 * ((n : ℝ) + 1) + 1) * ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y := by
  refine ⟨1 / 227, by norm_num, fun K hK hK₀ ↦ ?_⟩
  intro y
  have hξ : 227 * Ising3D.exAE_d K < 1 := by
    have := Real.add_one_le_exp (-4 * K)
    rw [Ising3D.exAE_d, Ising3D.exAE_y]
    linarith
  obtain ⟨⟨-, -, hs1, hs2⟩, ⟨hc2, -⟩, hc4, -⟩ := Ising3D.p2Z_ht_cumulants K hK hξ
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hfun : pressure3D y = fun h : ℝ ↦ Ising3D.pressure (fun _ ↦ K) h := by
    funext h
    have hK' : Ising3D.p2F_K y = K := by
      simp only [Ising3D.p2F_K, y, Real.log_exp]
      ring
    rw [ch_pressure3D_eq y hy0 hy1 h, Ising3D.p2F_psi3D, hK']
  have hterm : ∀ n : ℕ, ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y =
      Ising3D.exAE_d K ^ (n + 1) * aeval (Ising3D.exAE_y K) (Ising3D.exAE_B (n + 1)) :=
    fun n ↦ by rw [ch_Bval_eq (n + 1) (by omega)]; rfl
  have hterm2 : ∀ n : ℕ, (3 * ((n : ℝ) + 1) + 1) * ((1 - y) / 4) ^ (n + 1) * Bval (n + 1) y =
      (3 * ((n : ℝ) + 1) + 1) *
        (Ising3D.exAE_d K ^ (n + 1) * aeval (Ising3D.exAE_y K) (Ising3D.exAE_B (n + 1))) :=
    fun n ↦ by rw [mul_assoc, hterm]
  simp only [hterm, hterm2, hfun]
  exact ⟨hs1.of_abs, hs2.of_abs, hc2, hc4⟩

end IsingGalois
