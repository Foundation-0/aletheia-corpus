import Ising.PaperII.Results.Pressure.PressureRecovery

/-! # Analytic germs, the open disk and recovery of the rows -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- A pressure germ at `t = 0`. The function is analytic at zero and agrees with
`ψ_3D(y, h) - 3K - h` at `t = e^{-2h}` for arbitrarily large positive fields.
C16 proves equivalence to equality near zero. Uniqueness on the full disk also
requires holomorphy there. -/
def IsExactPressureGerm (y : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ᶠ h : ℝ in atTop,
    F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)

/-- The series defining `fy` converges throughout the open disk. -/
private theorem pressureSeries_hasSum (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1))
      (fy y t) := by
  rw [ch_fy_eq y hy0 hy1 (mem_ball_zero_iff.2 ht)]
  have hs := (Ising3D.p2I_series_sum hy0 hy1).1 t ht
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton] at hs
  convert hs using 1
  · funext m
    rw [ch_G_eq (m + 1) (by omega), Ising3D.p2C_fser, PowerSeries.coeff_map,
      PowerSeries.coeff_mk, ite_eq_right (by omega), Ising3D.p2Q_at_apply, map_neg, map_smul]
    have hy : aeval (y : ℂ) ((Ising3D.exAE_q (m + 1)).map (Int.castRingHom ℚ)) =
        ((aeval y ((Ising3D.exAE_q (m + 1)).map (Int.castRingHom ℚ)) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply ℂ y _
    rw [hy, Rat.smul_def]
    push_cast
    ring
  · simp [Ising3D.p2C_fser]

/-- Agreement along arbitrarily large fields determines the germ. -/
private theorem pressureGerm_iff (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (F : ℂ → ℂ) :
    IsExactPressureGerm y F ↔ F =ᶠ[𝓝 0] fy y := by
  have hg := chU_aux_fy_nhds hy0 hy1
  have hrep := Ising3D.p2D_isRep_iff hy0 hy1 F
  constructor
  · intro h
    exact (hrep.mp (chU_aux_isRep hy0 hy1 h)).trans hg.symm
  · intro h
    have hF := hrep.mpr (h.trans hg)
    exact ⟨hF.1, hF.2.mono fun t ht ↦ by rw [ht, chU_aux_K, chU_aux_psi hy0 hy1]⟩

/-- **C16 (Theorem 6.2).**
The Newton series sums throughout the disk. A pressure germ means equality near
zero and determines the full disk among holomorphic functions. Taylor or interval
data determine the pressure at all real fields. For `0 < y < 1`, formal and analytic
inversion recover row values. Infinitely many parameters determine real coefficients,
and one transcendental parameter determines integer coefficients. -/
theorem pressure_germ_and_recovery :
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1))
          (fy y t)) ∧
      (∀ F : ℂ → ℂ, IsExactPressureGerm y F ↔ F =ᶠ[𝓝 0] fy y) ∧
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F → DifferentiableOn ℂ F (ball 0 1) →
        Set.EqOn F (fy y) (ball 0 1)) ∧
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (fy y) (ball 0 1) ∧ fy y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → fy y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
      IsExactPressureGerm y (fy y) ∧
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
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
            ((Bval n y : ℝ) : ℂ)) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧
        (∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ) ∧
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n (taylorAtZero fun ξ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) =
            (Bval n y : ℂ)) ∧
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, IsExactPressureGerm y (F y)) →
      ∀ T : ℝ → ℂ⟦X⟧, (∀ y ∈ S, PowerSeries.constantCoeff (T y) = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T y = PowerSeries.X * (1 + T y) ^ 2) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T y) - (taylorAtZero (F y)).subst (T y))) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = ((Bpoly n).coeff k : ℝ)) ∧
    (∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F →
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
  refine ⟨?_, pressure_recovery⟩
  intro y hy0 hy1
  refine ⟨pressureSeries_hasSum y hy0 hy1, pressureGerm_iff y hy0 hy1, ?_⟩
  intro F hF hd
  have h := (pressureGerm_iff y hy0 hy1 F).mp hF
  exact ((pressure_recovery.1 y hy0 hy1).2.2 F hd (Or.inl (chU_aux_taylor h))).1

end IsingGalois

end
