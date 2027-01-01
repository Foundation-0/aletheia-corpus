import Ising.Shared.Criticality.InfraredBounds.Main
import Ising.Shared.Criticality.BoundaryConditions.Main
import Ising.Shared.Criticality.PlusStates.Continuity
import Ising.Shared.Criticality.Peierls.Critical

/-!
# Continuity of the spontaneous magnetization at the critical point in dimension three

The infrared bound in averaged form at `β_c` (`infra_exists_pairAvg_le`), the finite-volume
theorem of Aizenman–Duminil-Copin–Sidoravicius type (`adcs_plusMag_le_of_pairAvg`) and the
identification of the spontaneous magnetization with the limit of the plus-boundary
magnetizations (`PlusMagMain.lean`, `PlusMagContinuity.lean`) combine to: the spontaneous
magnetization of the nearest-neighbour Ising model on `ℤ³` vanishes at `β_c` and is continuous
there.
-/

open Filter Topology

namespace Ising3D

/-- The plus-boundary magnetization at the origin of `cube M` tends to zero at the critical
coupling: for every `δ > 0` there is `M` with `⟨σ_0⟩⁺_{cube M, β_c} ≤ δ`. -/
theorem adcsPlusMag_criticalCoupling_le :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag criticalCoupling M ≤ δ :=
  adcs_plusMag_le_of_pairAvg criticalCoupling criticalCoupling_pos infra_exists_pairAvg_le

/-- **The spontaneous magnetization vanishes at the critical point** (`d = 3`). -/
theorem spontaneousMagnetization_criticalCoupling :
    spontaneousMagnetization criticalCoupling = 0 :=
  spontaneousMagnetization_criticalCoupling_of_adcs adcsPlusMag_criticalCoupling_le

/-- **Continuity of the spontaneous magnetization at the critical point** (`d = 3`):
`M(β) → 0` as `β → β_c`. -/
theorem tendsto_spontaneousMagnetization_criticalCoupling :
    Tendsto spontaneousMagnetization (𝓝 criticalCoupling) (𝓝 0) :=
  tendsto_spontaneousMagnetization_of_adcs adcsPlusMag_criticalCoupling_le

/-- The same in the low-temperature variable `u = e^{-4β}`: `M(u) → 0` as `u → u_c`. -/
theorem tendsto_magnetizationOfActivity_criticalActivity :
    Tendsto magnetizationOfActivity (𝓝 (Real.exp (-4 * criticalCoupling))) (𝓝 0) :=
  tendsto_magnetizationOfActivity_of_adcs adcsPlusMag_criticalCoupling_le

end Ising3D
