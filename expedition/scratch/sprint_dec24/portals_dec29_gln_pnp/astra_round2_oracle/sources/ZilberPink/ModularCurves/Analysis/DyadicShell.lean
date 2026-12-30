import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements
import ZilberPink.ModularCurves.Analysis.CoverGrouping
import ZilberPink.ModularCurves.Analysis.MinimumModulus
import ZilberPink.ModularCurves.Analysis.GridCover
import ZilberPink.ModularCurves.Analysis.FlatEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.FlatTaylorEstimate

open Metric

theorem shell_fibre {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (ζ0 ζ : ℂ)
    (ZF : Finset ℂ) (near : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < theta μ κ)
    (hθ16 : theta μ κ ≤ 1 / 16) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (hTDP : ∀ a α, P a α → ∀ z ∈ ball ζ0 (theta μ κ * ρ), TaylorDomination μ κ ρ (fun z => c a z α) z)
    (hzero : ∀ a α, ¬ P a α → ∀ z ∈ ball ζ0 (3 * ρ), c a z α = 0)
    (hnzP : ∀ a, ∃ α, P a α)
    (hZzero : ∀ a α z, P a α → z ∈ ball ζ0 (theta μ κ * ρ) → c a z α = 0 → z ∈ ZF)
    (hnearmin : ∀ u, ∀ z ∈ ZF, ‖u - near u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball ζ0 (theta μ κ * ρ / 2) ∧ near u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < theta μ κ * ρ / 2) :
    Cov c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have hσ0 := sig_pos μ
  have hσ2 := sig_le μ
  set θ := theta μ κ with hθdef
  have hA5 := gridCover_holds ι J c c U ζ h (sig μ) r η hh hσ0 hr hη.le ?_ ?_ ?_
  · refine cov_mono_set c r η hA5 le_rfl ?_
    have hrσ : r * sig μ ≤ 1 := by nlinarith
    have hrσ0 : 0 < r * sig μ := mul_pos hr hσ0
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ hrσ0]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, hnu, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, hnu, hh0, -, hd⟩ := hU u0 hu0
    have hσh : sig μ * h ≤ h := by nlinarith
    have hball1 : ball u0 h ⊆ ball ζ0 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 ζ0
      linarith
    have hsub3 : ball ζ0 (θ * ρ) ⊆ ball ζ0 (3 * ρ) := ball_subset_ball (by nlinarith)
    have hu0θ : u0 ∈ ball ζ0 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have hnoz : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have hzZ := hZzero a α z hP (hball1 hz) h0
      have h1 := hnearmin u0 z hzZ
      rw [hnu] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (hTDP a α hP u0 hu0θ).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact hzero a α hP z (hsub3 (hball1 (ball_subset_ball hσh hz)))
    · obtain ⟨α, hP⟩ := hnzP a
      exact fun h0 => hnoz α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (minimumModulus_holds μ κ ρ (fun z => c a z α) u0 h hρ (hTDP a α hP u0 hu0θ) hh
          (by nlinarith) (hnoz α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [hzero a α hP z (hsub3 (hball1 (ball_subset_ball hσh hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end ZilberPinkModularCurves.A.FlatTaylorEstimate
