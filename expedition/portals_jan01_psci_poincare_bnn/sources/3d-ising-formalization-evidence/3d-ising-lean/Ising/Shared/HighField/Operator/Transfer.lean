import Ising.Shared.HighField.Operator.Torus
import Ising.Shared.HighField.Operator.TransferGauge

/-!
# AOO construction, stage S7: transfer matrix, gauge and Perron eigenvalue

For real anchor fields the finite fixed point `U_{*,L}` yields the strictly positive right
eigenvector `r_L(n) = W^{|n|} e^{U_{*,L}(n)}` of the layer transfer matrix with eigenvalue
`e^{N (3K + h + c_L(U_{*,L}))}`, `N = L²` (gauge identity (8.2) of the source), and therefore
the longitudinal trace limit (8.3).

The proof combines the real fixed potential of `AooTorus.lean` (`aooUStarL_real_fixed`: the
potential `u` of `U_{*,L}` is real and solves `u(n) = log Z_L(u; n) - log Z_L(u; ∅)`, with
`c_L(U_{*,L}) = N⁻¹ log Z_L(u; ∅)`) with the gauge identity and the Perron squeeze of
`AooTransferGauge.lean` (`aooTransfer_tendsto_log_trace_of_fixed`); no spectral gap is used.
-/

open Filter Topology

namespace Ising3D

/-- **[S7] Longitudinal trace limit** (8.3):
`lim_M (L² M)⁻¹ log tr T^M = 3K + h + c_L(U_{*,L})` at real anchor fields
`h ≥ (log 32) / 2`. -/
theorem aooTransfer_tendsto_log_trace (L : ℕ) [NeZero L] (hL : 2 ≤ L) {K h : ℝ} (hK : 0 ≤ K)
    (hh : Real.log 32 / 2 ≤ h) :
    Tendsto (fun M : ℕ ↦ Real.log ((aooTransfer L K h ^ M).trace) / ((L : ℝ) ^ 2 * M)) atTop
      (𝓝 (3 * K + h + (aooCL L (Real.exp (-2 * K)) (Real.exp (-2 * h))
        (aooUStarL L (Real.exp (-2 * K)) (Real.exp (-2 * h)))).re)) := by
  have _ := hL
  have hw0 : 0 ≤ Real.exp (-2 * K) := (Real.exp_pos _).le
  have hw1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 ≤ Real.exp (-2 * h) := (Real.exp_pos _).le
  have hx : Real.exp (-2 * h) ≤ 1 / 32 := by
    have h1 : Real.exp (-2 * h) ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.2 (by linarith)
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h1
  obtain ⟨u, -, hu, hc⟩ := aooUStarL_real_fixed (L := L) hw0 hw1 hx0 hx
  rw [hc, Complex.ofReal_re]
  exact aooTransfer_tendsto_log_trace_of_fixed L K h hu

end Ising3D
