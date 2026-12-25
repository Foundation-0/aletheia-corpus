import Conjectures.JeffriesDiceTournaments.TiesLaplaceQ
import Conjectures.JeffriesDiceTournaments.TiesArc
import Mathlib.Tactic

/-!
# Jeffries dice ties: endgame of the local analysis

`eventually_ne_zero_of_leading`: if `h(η) = a η^m + O(η^(m+1))` on `[0,r]` with `a ≠ 0`
and `E n` is exponentially small, then `∫_0^r h(η)(1-η²)^n dη + E n ≠ 0` for all large `n`.
-/

open Set MeasureTheory Filter

namespace JeffriesDiceTournaments.Ties

theorem eventually_ne_zero_of_leading {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1))
    (E : ℕ → ℝ) {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hE : ∀ n, |E n| ≤ K * ρ ^ n) :
    ∀ᶠ n : ℕ in atTop, (∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) + E n ≠ 0 := by
  obtain ⟨N, c', hc', hN⟩ := laplace_leading_quant ha hr0 hr1 hcont hB
  obtain ⟨N2, hN2⟩ := geom_lt_laplace (K := K) hρ0 hρ hc' m
  filter_upwards [eventually_ge_atTop (max N N2)] with n hn
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  intro h0
  have : |∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n| = |E n| := by
    have : (∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) = - E n := by linarith
    rw [this, abs_neg]
  have h3 := hE n
  linarith

end JeffriesDiceTournaments.Ties
