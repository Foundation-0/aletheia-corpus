import Ising.PaperII.Cubic.Derivatives.Parity
import Ising.PaperII.Cubic.ProductFormula.Real

/-!
# The finite-volume enclosure of the real pressure (stage AH)

`manuscript/cubic_ising_ams.tex`, tex 1783-1803 (inventory entry I49), eq.
`bulk:physical-enclosure`: for every `L ≥ 1` and every `K ∈ ℝ³`,
`p_L^-(K) ≤ p₃(K) ≤ p_L^+(K)` and `0 ≤ ε_L(K) ≤ C_*/L`.

The proof is the paper's: at the point `t = |tanh K| ∈ [0, 1]³` the difference
`p₃(K) - p̂_L(K)` is `φ₃(t) - f̂_L(t)`, and Theorem 5.2 (stage AE, `cubAE_abs_phi3_sub_fhatR`)
bounds it by `47 A(t)/(168 L) = ε_L(K)`; finally `A(t) = Σ_i log(1 + t_i) ≤ 3 log 2`.

`cubAH_gap_bounds` records the consequence used in the proof of Theorem 9.1 (tex 1906-1908):
`p₃ - p_L^-` and `p_L^+ - p₃` are nonnegative and at most `2 ε_L`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The point `|tanh K| = (|tanh K₁|, |tanh K₂|, |tanh K₃|)` lies in `[0, 1]³`. -/
theorem cubAH_absTanh_mem (K : Fin 3 → ℝ) :
    (fun i ↦ |Real.tanh (K i)|) ∈ Set.Icc (0 : Fin 3 → ℝ) 1 :=
  ⟨fun _ ↦ abs_nonneg _, fun i ↦ (Real.abs_tanh_lt_one (K i)).le⟩

/-- `ε_L(K) = 47 A(|tanh K|) / (168 L)`, with stage AD's `A(t) = Σ_i log(1 + t_i)`. -/
theorem cubAH_eps_eq (L : ℕ) (K : Fin 3 → ℝ) :
    cubAH_eps L K = 47 * cubAD_A (fun i ↦ |Real.tanh (K i)|) / (168 * L) := by
  rw [cubAH_eps, cubAD_A, div_mul_eq_mul_div]

/-- `p₃(K) - p̂_L(K) = φ₃(|tanh K|) - f̂_L(|tanh K|)`. -/
theorem cubAH_p3_sub_phat (L : ℕ) (K : Fin 3 → ℝ) :
    cubAH_p3 K - cubAH_phat L K = cubAD_phi3 (fun i ↦ |Real.tanh (K i)|) -
      cubAE_fhatR L (fun i ↦ |Real.tanh (K i)|) := by
  rw [cubAH_p3, cubAH_phat]
  ring

/-- Stage AE's Theorem 5.2 at `t = |tanh K|`: `|p₃(K) - p̂_L(K)| ≤ ε_L(K)` for `L ≥ 1`. -/
theorem cubAH_abs_p3_sub_phat (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) :
    |cubAH_p3 K - cubAH_phat L K| ≤ cubAH_eps L K := by
  rw [cubAH_p3_sub_phat, cubAH_eps_eq]
  exact cubAE_abs_phi3_sub_fhatR L hL (cubAH_absTanh_mem K)

/-- `p_L^-(K) ≤ p₃(K) ≤ p_L^+(K)` for `L ≥ 1` and every real `K` (eq.
`bulk:physical-enclosure`). -/
theorem cubAH_enclosure (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) :
    cubAH_pminus L K ≤ cubAH_p3 K ∧ cubAH_p3 K ≤ cubAH_pplus L K := by
  have h := abs_le.1 (cubAH_abs_p3_sub_phat L hL K)
  rw [cubAH_pminus, cubAH_pplus]
  constructor <;> linarith [h.1, h.2]

/-- `0 ≤ ε_L(K)`. -/
theorem cubAH_eps_nonneg (L : ℕ) (K : Fin 3 → ℝ) : 0 ≤ cubAH_eps L K := by
  unfold cubAH_eps
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_)
  linarith [abs_nonneg (Real.tanh (K i))]

/-- `ε_L(K) ≤ C_*/L` with `C_* = 47 log 2 / 56` (`log(1 + |tanh K_i|) ≤ log 2`). -/
theorem cubAH_eps_le (L : ℕ) (K : Fin 3 → ℝ) : cubAH_eps L K ≤ cubAH_Cstar / L := by
  have hS : ∑ i, Real.log (1 + |Real.tanh (K i)|) ≤ 3 * Real.log 2 := by
    calc ∑ i, Real.log (1 + |Real.tanh (K i)|) ≤ ∑ _i : Fin 3, Real.log 2 :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_log (by positivity)
            (by linarith [(Real.abs_tanh_lt_one (K i)).le])
      _ = 3 * Real.log 2 := by simp
  unfold cubAH_eps cubAH_Cstar
  calc 47 / (168 * (L : ℝ)) * ∑ i, Real.log (1 + |Real.tanh (K i)|)
      ≤ 47 / (168 * (L : ℝ)) * (3 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 47 * Real.log 2 / 56 / L := by
        rcases eq_or_ne (L : ℝ) 0 with h | h
        · simp [h]
        · field_simp
          ring

/-- **The physical enclosure** (eq. `bulk:physical-enclosure`, tex 1796-1802): for every `L ≥ 1`
and every `K ∈ ℝ³`, `p_L^-(K) ≤ p₃(K) ≤ p_L^+(K)` and `0 ≤ ε_L(K) ≤ C_*/L`. -/
theorem cubAH_physical_enclosure (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) :
    cubAH_pminus L K ≤ cubAH_p3 K ∧ cubAH_p3 K ≤ cubAH_pplus L K ∧
      0 ≤ cubAH_eps L K ∧ cubAH_eps L K ≤ cubAH_Cstar / L :=
  ⟨(cubAH_enclosure L hL K).1, (cubAH_enclosure L hL K).2, cubAH_eps_nonneg L K,
    cubAH_eps_le L K⟩

/-- The gaps (tex 1906-1908): `0 ≤ p₃ - p_L^- ≤ 2 ε_L` and `0 ≤ p_L^+ - p₃ ≤ 2 ε_L` for
`L ≥ 1`. -/
theorem cubAH_gap_bounds (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) :
    0 ≤ cubAH_p3 K - cubAH_pminus L K ∧ cubAH_p3 K - cubAH_pminus L K ≤ 2 * cubAH_eps L K ∧
      0 ≤ cubAH_pplus L K - cubAH_p3 K ∧ cubAH_pplus L K - cubAH_p3 K ≤ 2 * cubAH_eps L K := by
  have h := abs_le.1 (cubAH_abs_p3_sub_phat L hL K)
  rw [cubAH_pminus, cubAH_pplus]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]

end

end Ising3D
