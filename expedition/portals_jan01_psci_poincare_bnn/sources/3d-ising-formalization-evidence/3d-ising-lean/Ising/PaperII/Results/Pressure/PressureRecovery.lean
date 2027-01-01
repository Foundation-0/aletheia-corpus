import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.Results.Pressure.ExactSolution
import Ising.PaperII.Pressure.Uniqueness.Germ

/-! # Recovery of the pressure and coefficient array -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- **C16 (Theorem 6.2).**
Taylor data or agreement on any positive-field interval determines the holomorphic function
on the disk and the pressure at every real field. For `0 < y < 1`, the inverse at zero
recovers each row value. An infinite set of parameters determines real rows, and one
transcendental parameter determines integer rows. The array recovers the pressure. -/
theorem pressure_recovery :
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (fy y) (ball 0 1) ∧ fy y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → fy y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
      IsExactRepresentation y (fy y) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
        (taylorAtZero F = taylorAtZero (fy y) ∨
          ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ h ∈ Set.Ioo a b,
            F ((Real.exp (-2 * h) : ℝ) : ℂ) =
              ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) →
        Set.EqOn F (fy y) (ball 0 1) ∧
        (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - |h| : ℝ) : ℂ)) ∧
        Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
          (𝓝 ((pressure3D y 0 - 3 * couplingOf y : ℝ) : ℂ))) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      (∃! T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2) ∧
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
        ∀ F : ℂ → ℂ, IsExactRepresentation y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
            ((Bval n y : ℝ) : ℂ)) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧
        (∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ) ∧
        ∀ F : ℂ → ℂ, IsExactRepresentation y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n (taylorAtZero fun ξ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) =
            (Bval n y : ℂ)) ∧
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, IsExactRepresentation y (F y)) →
      ∀ T : ℝ → ℂ⟦X⟧, (∀ y ∈ S, PowerSeries.constantCoeff (T y) = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T y = PowerSeries.X * (1 + T y) ^ 2) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T y) - (taylorAtZero (F y)).subst (T y))) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = ((Bpoly n).coeff k : ℝ)) ∧
    (∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ∀ F : ℂ → ℂ, IsExactRepresentation y F →
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
      ∀ a : ℕ → ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n →
          ((∑ k ∈ Finset.range (2 * n + 1), (a n k : ℝ) * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T)) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → ((a n k : ℤ) : ℚ) = (Bpoly n).coeff k) ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦
          (∑ k ∈ Finset.range (2 * (n + 1) + 1), ((Bpoly (n + 1)).coeff k : ℝ) * y ^ k) /
            ((n : ℝ) + 1) * xiOf y h ^ (n + 1))
        (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - pressure3D y h) := by
  obtain ⟨htaylor, hinv, hinf, hsum⟩ := pressure_uniqueness
  refine ⟨?_, ?_, ?_, hinf, uniqueness_transcendental, hsum⟩
  · intro y hy0 hy1
    obtain ⟨hphys, hdet⟩ := htaylor y hy0 hy1
    refine ⟨hphys, ⟨hphys.1 0 (mem_ball_self one_pos),
      ((eventually_gt_atTop (0 : ℝ)).mono hphys.2.2).frequently⟩, ?_⟩
    intro F hF hdata
    rcases hdata with hT | ⟨a, b, ha, hab, hI⟩
    · apply pressure_uniqueness_interval y hy0 hy1 1 2 one_pos one_lt_two F hF
      intro h hh
      have hp : 0 < h := one_pos.trans hh.1
      simpa only [abs_of_pos hp] using (hdet F hF hT).1 h hp.ne'
    · obtain ⟨c, hac, hcb⟩ := exists_between hab
      apply pressure_uniqueness_interval y hy0 hy1 c b (ha.trans_lt hac) hcb F hF
      exact fun h hh ↦ hI h ⟨hac.trans hh.1, hh.2⟩
  · intro y hy0 hy1
    obtain ⟨⟨T, h0, he⟩, hr⟩ := hinv y hy0 hy1
    refine ⟨⟨T, ⟨h0, he⟩, ?_⟩, hr⟩
    intro U hu
    have hc : ((1 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hy1.ne')
    exact (Ising3D.p2D_tinv_unique _ hc U hu.2).trans
      (Ising3D.p2D_tinv_unique _ hc T he).symm
  · intro y hy0 hy1
    obtain ⟨τ, ha, h0, hi⟩ := Ising3D.p2D_local_inverse_exists hy1.ne
    refine ⟨τ, ha, h0, hi, ?_⟩
    intro F hF n hn
    rw [ch_Bval_eq n hn y]
    exact (Ising3D.p2D_universal_rows_analytic hy0 hy1
      (chU_aux_isRep hy0 hy1.le hF) ha h0 hi).2 n hn

end IsingGalois

end
