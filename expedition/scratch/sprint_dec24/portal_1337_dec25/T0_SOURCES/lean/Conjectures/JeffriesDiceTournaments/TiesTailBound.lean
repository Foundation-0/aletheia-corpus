import Conjectures.JeffriesDiceTournaments.TiesTail

/-!
# Jeffries dice ties: exponentially small tail

`tail_bound`: if every `θ ∈ [δ, π]` separates two support phases, then
`|∫_δ^π cot(θ/2) 𝔼 sin(S_n θ) dθ| ≤ (π-δ)/sin(δ/2) · ρ^n` for some `ρ < 1` and all `n`.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem abs_sin_cot_bound {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ Real.pi) :
    |Real.cos (θ / 2) / Real.sin (θ / 2)| ≤ 1 / Real.sin (δ / 2) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hle : Real.sin (δ / 2) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [abs_div, abs_of_pos (hs.trans_le hle)]
  calc |Real.cos (θ / 2)| / Real.sin (θ / 2) ≤ 1 / Real.sin (θ / 2) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hs.trans_le hle).le
    _ ≤ 1 / Real.sin (δ / 2) := one_div_le_one_div_of_le hs hle

/-- Tail estimate: away from the phase-agreement points the integral is exponentially small. -/
theorem tail_bound (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ Real.pi)
    (hsep : ∀ θ ∈ Set.Icc δ Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      |∫ θ in δ..Real.pi, (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          E S p n (fun m => Real.sin (m * θ))| ≤
        (Real.pi - δ) / Real.sin (δ / 2) * ρ ^ n := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_phi_bound hn hsum hδπ hsep
  have hρ0 : 0 ≤ ρ := by
    have := hρ Real.pi ⟨hδπ, le_rfl⟩
    exact (norm_nonneg _).trans this
  refine ⟨ρ, hρ0, hρ1, fun n => ?_⟩
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
    (f := fun θ => (Real.cos (θ / 2) / Real.sin (θ / 2)) * E S p n (fun m => Real.sin (m * θ)))
    (C := 1 / Real.sin (δ / 2) * ρ ^ n) (by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc δ Real.pi := by
        rw [Set.uIoc_of_le hδπ] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      rw [norm_mul, E_sin_eq_im, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (abs_sin_cot_bound hδ hθ'.1 hθ'.2) ?_ (abs_nonneg _)
        (by positivity)
      calc |(phi S p θ ^ n).im| ≤ ‖phi S p θ ^ n‖ := Complex.abs_im_le_norm _
        _ = ‖phi S p θ‖ ^ n := norm_pow _ _
        _ ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg _) (hρ θ hθ') n)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδπ)] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end
end JeffriesDiceTournaments.Ties
