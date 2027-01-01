import Ising.Shared.Criticality.PlusStates.Continuity
import Ising.Shared.Criticality.BoundaryConditions.Main
import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono

/-!
# The spontaneous magnetization vanishes below the critical coupling

For `0 < β < criticalCoupling` the susceptibility `χ(β) = Σ_x twoPoint β x` is finite, so the
pair averages of the two-point function over the cubes satisfy
`adcsPairAvg β n ≤ χ(β) / |cube n| → 0` (`plusMag_adcsPairAvg_mul_card_le`). This is the
infrared input of the finite-volume Aizenman–Duminil-Copin–Sidoravicius theorem
`adcs_plusMag_le_of_pairAvg`, whose conclusion (the plus-boundary magnetizations
`adcsPlusMag β M` are arbitrarily small) gives, with the domination
`spontaneousMagnetization β ≤ adcsPlusMag β M` of `PlusMagMain`,

`spontaneousMagnetization β = 0` for `0 < β < criticalCoupling`
(`spontaneousMagnetization_eq_zero_of_lt`).
-/

open Finset Filter Topology

namespace Ising3D

/-- If the two-point function is summable (`β ≥ 0`), its pair average over `cube n` times the
number of sites of the cube is at most the susceptibility:
`adcsPairAvg β n · |cube n| ≤ Σ_x twoPoint β x`, since for each `u` the inner sum
`Σ_{v ∈ cube n} twoPoint β (v - u)` is a partial sum of the nonnegative series. -/
theorem plusMag_adcsPairAvg_mul_card_le {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (twoPoint β))
    (n : ℕ) : adcsPairAvg β n * ((cube n).card : ℝ) ≤ ∑' x, twoPoint β x := by
  have hc : (0 : ℝ) < (cube n).card := by
    rw [bubble_card_cube]; positivity
  have hinner : ∀ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u) ≤ ∑' x, twoPoint β x := by
    intro u _
    rw [← Finset.sum_image (f := twoPoint β) (g := fun v ↦ v - u)
      (fun a _ b _ h ↦ sub_left_injective h)]
    exact hs.sum_le_tsum _ fun x _ ↦ twoPoint_nonneg β hβ x
  have hsum : ∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u) ≤
      ((cube n).card : ℝ) * ∑' x, twoPoint β x := by
    have := Finset.sum_le_sum hinner
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  rw [adcsPairAvg, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **No spontaneous magnetization below the critical coupling.** For
`0 < β < criticalCoupling`, `spontaneousMagnetization β = 0`: the susceptibility is finite, so
the pair averages of the two-point function tend to `0`, the plus-boundary magnetizations are
arbitrarily small (`adcs_plusMag_le_of_pairAvg`), and they dominate the spontaneous
magnetization. -/
theorem spontaneousMagnetization_eq_zero_of_lt {β : ℝ} (hβ : 0 < β)
    (hlt : β < criticalCoupling) : spontaneousMagnetization β = 0 := by
  have hs := summable_twoPoint_of_lt_criticalCoupling hβ.le hlt
  refine spontaneousMagnetization_eq_zero_of_adcsPlusMag hβ.le
    (adcs_plusMag_le_of_pairAvg β hβ ?_)
  intro δ hδ
  set χ := ∑' x, twoPoint β x
  obtain ⟨n, hn⟩ := exists_nat_gt (χ / δ)
  refine ⟨n, ?_⟩
  have h1 := plusMag_adcsPairAvg_mul_card_le hβ.le hs n
  have hc : (n : ℝ) < (cube n).card := by
    rw [bubble_card_cube]; push_cast
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg h0 (sq_nonneg (n : ℝ))]
  have hc0 : (0 : ℝ) < (cube n).card := lt_of_le_of_lt (Nat.cast_nonneg n) hc
  have hpos : 0 ≤ adcsPairAvg β n := by
    unfold adcsPairAvg
    exact div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      twoPoint_nonneg β hβ.le _) (by positivity)
  have h2 : χ < δ * (cube n).card := by
    rw [div_lt_iff₀ hδ] at hn; nlinarith
  nlinarith

end Ising3D
