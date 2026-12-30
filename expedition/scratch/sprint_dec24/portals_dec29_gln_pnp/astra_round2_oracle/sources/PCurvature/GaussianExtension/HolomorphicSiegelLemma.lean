import PCurvature.GaussianExtension.PowerSeriesSiegelLemma
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
namespace PCurvatureTheory.Gain.Minors
open Metric PowerSeries

theorem exists_taylor {f : ℂ → ℂ} {Λ : ℝ} (h : DifferentiableOn ℂ f (ball 0 1) ∧ ∀ t ∈ ball 0 1, ‖f t‖ ≤ Λ) : ∃ p : ℂ⟦X⟧, constantCoeff p = f 0 ∧
    (∀ m, ∑ n ∈ .range m, ‖coeff n p‖ ≤ Λ * 2) ∧ ∀ t ∈ ball 0 1, HasSum (fun n => coeff n p * (4 * t) ^ n) (f t) := by
  have : 0 ≤ Λ := (norm_nonneg _).trans (h.2 0 (by simp))
  refine ⟨.mk fun n => (4 ^ n)⁻¹ / n.factorial * iteratedDeriv n f 0, by simp, fun m => ?_, fun t ht => ?_⟩
  · grw [← sum_geometric_two_le m, Finset.mul_sum]
    gcongr with n
    rw [coeff_mk, norm_mul]
    grw [Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_half_pos (h.1.diffContOnCl_ball (closedBall_subset_ball one_half_lt_one))
      fun t ht => h.2 t (sphere_subset_ball one_half_lt_one ht)]
    simp [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, field]
  · convert Complex.hasSum_taylorSeries_on_ball h.1 ht using 2
    simp [mul_pow, field]

theorem hasSum_mul {p q : ℂ⟦X⟧} {s a b : ℂ} (hp : HasSum (fun n => coeff n p * s ^ n) a) (hq : HasSum (fun n => coeff n q * s ^ n) b) :
    HasSum (fun n => coeff n (p * q) * s ^ n) (a * b) := by
  simp only [mul_comm _ (s ^ _), ← coeff_rescale, map_mul] at *
  simpa only [hp.tsum_eq, hq.tsum_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    hasSum_sum_range_mul_of_summable_norm hp.summable.norm hq.summable.norm

theorem exists_sum {x : ℕ → ℂ} {Θ : ℝ} (h : ∀ n, ‖x n‖ ≤ Θ) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 (1 / 8)) ∧
    ∀ t ∈ ball 0 (1 / 8), HasSum (fun n => coeff n (.mk x) * (4 * t) ^ n) (f t) ∧ ‖f t‖ ≤ Θ * 2 := by
  have s := hasSum_geometric_two.mul_left Θ
  have le (n) (t : ℂ) (ht : t ∈ ball 0 (1 / 8)) : ‖coeff n (.mk x) * (4 * t) ^ n‖ ≤ Θ * (1 / 2) ^ n := by
    rw [coeff_mk, norm_mul, norm_pow]
    grw [← h n, show ‖4 * t‖ ≤ 1 / 2 by simp at ht ⊢; linarith]
  exact ⟨_, Complex.differentiableOn_tsum_of_summable_norm s.summable (fun _ => by fun_prop) isOpen_ball le, fun t ht =>
    ⟨(s.summable.of_norm_bounded (le · t ht)).hasSum, tsum_of_norm_bounded s (le · t ht)⟩⟩

end PCurvatureTheory.Gain.Minors
namespace PCurvatureTheory.Gain
open Metric Matrix Fintype

theorem exists_kernel : ∃ C : ℕ, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ] (R : ℕ) (Λ : ℝ)
    (U : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ), 0 < R → card ι ≤ R * card κ → 2 ≤ Λ → card ι ≤ Λ → card κ ≤ Λ → U 0 = 1 →
    (∀ a b, DifferentiableOn ℂ (U · a b) (ball 0 1) ∧ ∀ t ∈ ball 0 1, ‖U t a b‖ ≤ Λ) →
    (∀ a b, DifferentiableOn ℂ (B · a b) (ball 0 1) ∧ ∀ t ∈ ball 0 1, ‖B t a b‖ ≤ Λ) →
    ∃ (u : ℂ → ι → ℂ) (h : ℂ → κ → ℂ), DifferentiableOn ℂ u (ball 0 (1 / 8)) ∧ DifferentiableOn ℂ h (ball 0 (1 / 8)) ∧ 1 ≤ ‖h 0‖ ∧
      ∀ t ∈ ball 0 (1 / 8), U t *ᵥ u t + B t *ᵥ h t = 0 ∧ ‖u t‖ ≤ Λ ^ (C * R) ∧ ‖h t‖ ≤ Λ ^ (C * R) := by
  refine ⟨8, fun ι κ _ _ _ _ R Λ U B hR le hΛ hι _ h₁ hU hB => ?_⟩
  have one : 1 < Λ := by linarith
  choose A A₀ A₁ A₂ using fun a (j : ι ⊕ κ) => Minors.exists_taylor (f := fun t => j.elim (U t a) (B t a)) (Λ := Λ) (j.rec (hU a) (hB a))
  obtain ⟨x, small, ⟨b, hb⟩, rel⟩ := Minors.exists_solution (A := A) (Θ := Λ ^ (7 * R)) (by simp [A₀, h₁, one_apply]) A₁ (one_le_pow₀ one.le) <| calc
    _ ≤ (Λ ^ 3) ^ (2 * card ι) := by rw [pow_three]; gcongr
    _ < _ := by rw [← pow_mul, ← pow_mul]; exact pow_lt_pow_right₀ one (by nlinarith [card_pos (α := κ)])
  choose f holo sum bound using fun j => Minors.exists_sum (small j)
  have bound (j t) (ht : t ∈ ball 0 (1 / 8)) : ‖f j t‖ ≤ Λ ^ (8 * R) := by
    grw [bound j t ht, hΛ, ← pow_succ]
    exact pow_le_pow_right₀ one.le (by omega)
  refine ⟨fun t a => f (.inl a) t, fun t b => f (.inr b) t, differentiableOn_pi.2 fun _ => holo _, differentiableOn_pi.2 fun _ => holo _, ?_, fun t ht =>
    ⟨funext fun a => ?_, by simp only [pi_norm_le_iff_of_nonneg (pow_pos (one_pos.trans one) _).le, bound _ t ht, implies_true, and_self]⟩⟩
  · grw [← norm_le_pi_norm _ b]
    simp [(sum (.inr b) 0 (by simp)).unique (hasSum_single 0 fun n h => by simp [h]), hb]
  · have := hasSum_sum (s := .univ) fun j _ => Minors.hasSum_mul (A₂ a j t (ball_subset_ball (by norm_num) ht)) (sum j t ht)
    simp only [← Finset.sum_mul, ← map_sum, rel, map_zero, zero_mul] at this
    simpa [mulVec, dotProduct] using this.unique hasSum_zero

end PCurvatureTheory.Gain
