import Ising.PaperII.Results.CriticalPhenomena.ThreeTermFormula
import Ising.PaperII.Results.CriticalPhenomena.PowerLawExponent

/-! # The three-term exponent formula from finite coefficient rows -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- `b_{N,j} = H_N(1/j)/j` for `j ≥ 4`. Each value uses the first `N` coefficient
rows and the largest root at order `N`. Neither `K_c` nor `α` is an input. -/
def heatBN (N j : ℕ) : ℝ := secondDiff (heatPN N) (1 / (j : ℝ)) / j

/-- The denominator of the three-term quotient in (8.13). -/
def heatThreeDenom (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2

/-- The truncation estimate and `K_N → K_c` suffice at each fixed step. -/
private theorem heatBN_tendsto (j : ℕ) (hj : 4 ≤ j) :
    Tendsto (fun N : ℕ ↦ heatBN N j) atTop (𝓝 (heatB j)) := by
  have hj3 : 3 < (j : ℝ) := by exact_mod_cast (show 3 < j by omega)
  have hj0 : (0 : ℝ) < j := by linarith
  have hjd : 1 / (j : ℝ) < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hj3
  have h := (chCr_aux_heatPN_tendsto _ (by positivity) hjd).div_const (j : ℝ)
  have heq : secondDiff heatP (1 / (j : ℝ)) / j = heatB j := by
    unfold secondDiff heatB heatD
    field_simp
  rwa [heq] at h

/-- The normalized product of the neighbouring terms eventually exceeds one.
This proves positivity before taking the quotient. -/
private theorem heatThreeDenom_eventually_gt (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∀ᶠ j : ℕ in atTop, 0 < heatB j ∧ heatB j ^ 2 < heatThreeDenom heatB j := by
  have hlt := heat_exponent_lt_one_power_law A α hA hα hsing
  have hc := chR6aD_aux_ratio_tendsto A α hA hlt hsing
  filter_upwards [chR6aD_aux_heatB_eventually_pos A α hA hlt hsing,
    hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with j hb hr
  have hb2 : 0 < heatB j ^ 2 := by positivity
  have hr' : 0 < heatB (j - 1) * heatB (j + 1) / heatB j ^ 2 - 1 :=
    pos_of_mul_pos_right hr (sq_nonneg (j : ℝ))
  have hgt := (lt_div_iff₀ hb2).mp (sub_pos.mp hr')
  rw [one_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt (show 0 < (j : ℝ) + 1 by positivity)
  exact ⟨hb, by unfold heatThreeDenom; linarith⟩

/-- **C106 (Equation (8.13) and its finite-row approximation).**
The high-temperature pressure is twice continuously differentiable on the open
interval and `b_{N,j} → b_j` at fixed `j ≥ 4`. Under (8.10) the exact and finite-row
denominators are eventually positive, and the three-term quotients recover `α`.
First take `N → ∞` at fixed sufficiently large `j`, then take `j → ∞`. -/
theorem heat_three_terms_from_finite_rows :
    ContDiffOn ℝ 2 heatP (Set.Ioo 0 1) ∧
    (∀ j : ℕ, 4 ≤ j → Tendsto (fun N : ℕ ↦ heatBN N j) atTop (𝓝 (heatB j))) ∧
    ∀ A α : ℝ, 0 < A → 0 < α →
      Asymptotics.IsEquivalent (𝓝[>] 0)
        (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α)) →
      α < 1 ∧
      (∀ᶠ j : ℕ in atTop, 0 < heatB j ∧ heatB j ^ 2 < heatThreeDenom heatB j ∧
        (∀ᶠ N : ℕ in atTop, 0 < heatThreeDenom (heatBN N) j) ∧
        Tendsto (fun N : ℕ ↦ heatThree (heatBN N) j) atTop (𝓝 (heatThree heatB j))) ∧
      Tendsto (heatThree heatB) atTop (𝓝 α) := by
  refine ⟨chR6aA_aux_heatP_contDiffOn, heatBN_tendsto, ?_⟩
  intro A α hA hα hsing
  refine ⟨heat_exponent_lt_one_power_law A α hA hα hsing, ?_,
    (heat_three_terms A α hA hα hsing).2.2⟩
  filter_upwards [eventually_ge_atTop 5, heatThreeDenom_eventually_gt A α hA hα hsing]
    with j hj hd
  have hsq := (heatBN_tendsto j (by omega)).pow 2
  have hprod := (heatBN_tendsto (j - 1) (by omega)).mul (heatBN_tendsto (j + 1) (by omega))
  have hden : Tendsto (fun N ↦ heatThreeDenom (heatBN N) j) atTop
      (𝓝 (heatThreeDenom heatB j)) :=
    (hprod.const_mul ((j : ℝ) + 1)).sub (hsq.const_mul (j : ℝ))
  have hpos : 0 < heatThreeDenom heatB j := (sq_nonneg _).trans_lt hd.2
  have hnum := (hsq.const_mul ((j : ℝ) ^ 2)).sub (hprod.const_mul ((j : ℝ) ^ 2 - 1))
  exact ⟨hd.1, hd.2, hden.eventually (lt_mem_nhds hpos), hnum.div hden hpos.ne'⟩

end IsingGalois

end
