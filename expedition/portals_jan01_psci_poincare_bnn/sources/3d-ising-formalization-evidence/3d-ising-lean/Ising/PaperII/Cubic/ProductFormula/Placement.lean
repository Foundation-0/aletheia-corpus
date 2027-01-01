import Ising.PaperII.Cubic.ProductFormula.Formal
import Ising.PaperII.Cubic.Lattices.Bridge
import Ising.PaperII.Cubic.BoundaryRecursion.Real

/-!
# The placement polynomial and formal exactness of `f̂_L` (stage AE)

`manuscript/cubic_ising_ams.tex`, Lemma 5.1 (`bulk:placement`, tex 856-897) and the formal part
of Theorem 5.2 (`bulk:accelerated`, eq. `bulk:formal-accuracy`, tex 911-949).

* `cubAE_logP_eq_logBox`: `log P^□_L` is stage AB's box logarithm of the cube `C_L`, so the exact
  box placement of stage AB applies: `[t^α] log P^□_L = Σ_ρ λ(ρ) ∏_i (L - s_i(ρ))_+`
  (`cubAE_coeff_logP`), a sum over the normal representatives `ρ` of the translation classes of
  directional degree `α`.
* For `2L ≥ |α|` every contributing class has `s_i ≤ L` (Lemma 2.3: `2 s_i ≤ α_i`), so the
  placement factor is the polynomial `∏_i (L - s_i)` (`cubAE_coeff_logP_of_le`); this gives
  the placement polynomial of Lemma 5.1 (`cubAE_placement`) with explicit constants.
* Odd directional exponents vanish (`cubAE_coeff_logP_eq_zero_of_odd`).
* `cubAE_fhat_sub_Phi3`: `f̂_L - Φ₃ = O_tot(t^{2L+2})` for `L ≥ 1`; the weights
  `(-8, 14, -7, 1)` at `(L, 2L, 4L, 8L)` satisfy
  `Σ_k w_k ∏_i (kL - s_i) = 168 L³` identically in `s` (`cubAE_weights_identity`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### `log P^□_L` and the box placement of stage AB -/

/-- `log P^□_L` (stage AD's cube polynomial) is stage AB's box logarithm `log P_{C_L}(t)` of the
cube with sides `(L, L, L)`. -/
theorem cubAE_logP_eq_logBox (L : ℕ) : cubAE_logP L = cubAB_logBox 3 (cubAB_cube 3 L) := by
  rw [cubAE_logP, cubAE_log, cubAE_Pser, cubAB_logBox, cubAB_boxPoly_three,
    cubAD_P_eq_htPolynomial]
  rfl

/-- `log P^□_L` is the library's `htLog` of the cube `box (L, L, L)`. -/
theorem cubAE_logP_eq_htLog (L : ℕ) : cubAE_logP L = htLog (box fun _ ↦ L) := by
  rw [cubAE_logP_eq_logBox, cubAB_logBox_three]
  rfl

/-- `P^□_L` has constant term `1` as a formal series. -/
theorem cubAE_constantCoeff_Pser (L : ℕ) : MvPowerSeries.constantCoeff (cubAE_Pser L) = 1 := by
  rw [cubAE_Pser, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, cubAD_P,
    MvPolynomial.constantCoeff_rename, cubAA_constantCoeff_P, map_one]

/-- `log P^□_L` has constant term `0`. -/
theorem cubAE_constantCoeff_logP (L : ℕ) : MvPowerSeries.constantCoeff (cubAE_logP L) = 0 :=
  cubAE_constantCoeff_log (cubAE_constantCoeff_Pser L)

/-- Exact placement for the cube `C_L` (Lemma 2.5 with `ℓ = (L, L, L)`):
`[t^α] log P^□_L = Σ_{ρ ∈ normReps α} λ(ρ) ∏_i (L - s_i(ρ))_+`. -/
theorem cubAE_coeff_logP (L : ℕ) (α : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff α (cubAE_logP L) =
      ∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ * ∏ i, ((L - cubAB_span ρ i : ℕ) : ℚ) := by
  rw [cubAE_logP_eq_logBox, cubAB_coeff_logBox_eq_normReps]
  rfl

/-- The span bound of Lemma 2.3 for a contributing representative: if `ρ` is a normal
representative of directional degree `α` with `λ(ρ) ≠ 0`, then `2 s_i(ρ) ≤ α_i ≤ |α|`
(eq. `bulk:span-bound`). -/
theorem cubAE_two_mul_span_le {α : Fin 3 →₀ ℕ} {ρ : cubAB_Bond 3 →₀ ℕ}
    (hρ : ρ ∈ cubAB_normReps 3 α) (hl : cubAB_lam ρ ≠ 0) (i : Fin 3) :
    2 * cubAB_span ρ i ≤ α.degree := by
  obtain ⟨-, hc, he⟩ := cubAB_conn_even_of_lam_ne_zero hl
  have h := cubAB_two_mul_span_le_alpha hc he i
  rw [cubAB_alpha_of_mem_normReps hρ] at h
  exact h.trans (Finsupp.le_degree i α)

/-- For `|α| ≤ 2L` the placement factor is the polynomial `∏_i (L - s_i)` (tex 880-882):
`[t^α] log P^□_L = Σ_ρ λ(ρ) ∏_i (L - s_i(ρ))` with rational subtraction. -/
theorem cubAE_coeff_logP_of_le {L : ℕ} {α : Fin 3 →₀ ℕ} (hL : α.degree ≤ 2 * L) :
    MvPowerSeries.coeff α (cubAE_logP L) =
      ∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ * ∏ i, ((L : ℚ) - cubAB_span ρ i) := by
  rw [cubAE_coeff_logP]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  by_cases hl : cubAB_lam ρ = 0
  · rw [hl, zero_mul, zero_mul]
  · have h := cubAE_two_mul_span_le hρ hl
    rw [Finset.prod_congr rfl fun i _ ↦ Nat.cast_sub (R := ℚ)
      (show cubAB_span ρ i ≤ L by have := h i; omega)]

/-- Every coefficient of `log P^□_L` with an odd directional exponent vanishes (Lemma 5.1, last
sentence; Lemma 2.3 gives evenness of every contributing class). -/
theorem cubAE_coeff_logP_eq_zero_of_odd (L : ℕ) (α : Fin 3 →₀ ℕ) {i : Fin 3} (h : Odd (α i)) :
    MvPowerSeries.coeff α (cubAE_logP L) = 0 := by
  rw [cubAE_coeff_logP]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  by_cases hl : cubAB_lam ρ = 0
  · rw [hl, zero_mul]
  · exfalso
    have he := cubAB_even_alpha (cubAB_conn_even_of_lam_ne_zero hl).2.2 i
    rw [cubAB_alpha_of_mem_normReps hρ] at he
    exact Nat.not_even_iff_odd.2 h he

/-- A multi-index of odd total degree has an odd directional exponent. -/
theorem cubAE_exists_odd_of_odd_degree {α : Fin 3 →₀ ℕ} (h : Odd α.degree) :
    ∃ i, Odd (α i) := by
  by_contra hne
  push Not at hne
  have hev : Even α.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.even_sum _ fun i _ ↦ hne i
  exact Nat.not_even_iff_odd.2 h hev

/-! ### Lemma 5.1: the placement polynomial -/

/-- The cube placement factor divided by `L³` (tex 883-889):
`∏_i (L - s_i) / L³ = 1 - (s₁+s₂+s₃)/L + (s₁s₂+s₁s₃+s₂s₃)/L² - s₁s₂s₃/L³` for `L ≠ 0`. -/
theorem cubAE_prod_div_cube {L : ℚ} (hL : L ≠ 0) (s : Fin 3 → ℚ) :
    (L ^ 3)⁻¹ * ∏ i, (L - s i) =
      1 - (s 0 + s 1 + s 2) / L + (s 0 * s 1 + s 0 * s 2 + s 1 * s 2) / L ^ 2 -
        s 0 * s 1 * s 2 / L ^ 3 := by
  rw [Fin.prod_univ_three]
  field_simp
  ring

/-- **Placement polynomial** (Lemma 5.1, `bulk:placement`, tex 856-869), with explicit
constants: for `|α| ≤ 2L` and `L ≠ 0`,
`[t^α] L^{-3} log P^□_L = a + b/L + c/L² + d/L³` with `a = Σ λ`, `b = -Σ λ (s₁+s₂+s₃)`,
`c = Σ λ (s₁s₂+s₁s₃+s₂s₃)`, `d = -Σ λ s₁s₂s₃`, sums over the normal representatives. -/
theorem cubAE_placement_explicit {L : ℕ} (hL0 : L ≠ 0) {α : Fin 3 →₀ ℕ}
    (hL : α.degree ≤ 2 * L) :
    MvPowerSeries.coeff α (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) =
      (∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ) +
        (-∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ *
          ((cubAB_span ρ 0 : ℚ) + cubAB_span ρ 1 + cubAB_span ρ 2)) / L +
        (∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ * ((cubAB_span ρ 0 : ℚ) * cubAB_span ρ 1 +
          (cubAB_span ρ 0 : ℚ) * cubAB_span ρ 2 + (cubAB_span ρ 1 : ℚ) * cubAB_span ρ 2)) /
          (L : ℚ) ^ 2 +
        (-∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ *
          ((cubAB_span ρ 0 : ℚ) * cubAB_span ρ 1 * cubAB_span ρ 2)) / (L : ℚ) ^ 3 := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
  rw [MvPowerSeries.coeff_smul, cubAE_coeff_logP_of_le hL, Finset.mul_sum]
  simp only [neg_div, Finset.sum_div, ← sub_eq_add_neg, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [mul_left_comm, cubAE_prod_div_cube hL']
  ring

/-- **Lemma 5.1** (`bulk:placement`, tex 856-869): for `α ∈ ℕ³` of total degree `N = |α| > 0`
there are rationals `a, b, c, d`, independent of `L`, with
`[t^α] L^{-3} log P^□_L = a + b/L + c/L² + d/L³` for every integer `L ≥ N/2`, and
`a = [t^α] Φ₃`. -/
theorem cubAE_placement (α : Fin 3 →₀ ℕ) (hα : 0 < α.degree) :
    ∃ a b c d : ℚ, a = MvPowerSeries.coeff α cubAB_Phi3 ∧
      ∀ L : ℕ, (α.degree : ℚ) / 2 ≤ L →
        MvPowerSeries.coeff α (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) =
          a + b / L + c / (L : ℚ) ^ 2 + d / (L : ℚ) ^ 3 := by
  refine ⟨∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ,
    -∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ *
      ((cubAB_span ρ 0 : ℚ) + cubAB_span ρ 1 + cubAB_span ρ 2),
    ∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ * ((cubAB_span ρ 0 : ℚ) * cubAB_span ρ 1 +
      (cubAB_span ρ 0 : ℚ) * cubAB_span ρ 2 + (cubAB_span ρ 1 : ℚ) * cubAB_span ρ 2),
    -∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ *
      ((cubAB_span ρ 0 : ℚ) * cubAB_span ρ 1 * cubAB_span ρ 2),
    (cubAB_coeff_Phi α).symm, fun L hL ↦ ?_⟩
  have hL2 : α.degree ≤ 2 * L := by
    have : (α.degree : ℚ) ≤ 2 * L := by linarith
    exact_mod_cast this
  exact cubAE_placement_explicit (by omega) hL2

/-! ### Theorem 5.2, formal part -/

/-- The cancellation identity behind `f̂_L` (tex 935-945): for all `L, s₁, s₂, s₃`,
`-8 ∏(L - sᵢ) + 14 ∏(2L - sᵢ) - 7 ∏(4L - sᵢ) + ∏(8L - sᵢ) = 168 L³`. -/
theorem cubAE_weights_identity (L : ℚ) (s : Fin 3 → ℚ) :
    -8 * ∏ i, (L - s i) + 14 * ∏ i, (2 * L - s i) - 7 * ∏ i, (4 * L - s i) +
      ∏ i, (8 * L - s i) = 168 * L ^ 3 := by
  simp only [Fin.prod_univ_three]
  ring

/-- The coefficients of `f̂_L` in terms of those of the four cube logarithms. -/
theorem cubAE_coeff_fhat (L : ℕ) (α : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff α (cubAE_fhat L) =
      (168 * (L : ℚ) ^ 3)⁻¹ * (-8 * MvPowerSeries.coeff α (cubAE_logP L) +
        14 * MvPowerSeries.coeff α (cubAE_logP (2 * L)) -
        7 * MvPowerSeries.coeff α (cubAE_logP (4 * L)) +
        MvPowerSeries.coeff α (cubAE_logP (8 * L))) := by
  simp only [cubAE_fhat, MvPowerSeries.coeff_smul, map_add, map_sub]

/-- The formal `f̂_L` in terms of `L'^{-3} log P^□_{L'}` (tex 928-934):
`f̂_L = -(1/21) L^{-3} log P^□_L + (14/21) (2L)^{-3} log P^□_{2L} - (56/21) (4L)^{-3} log P^□_{4L}
+ (64/21) (8L)^{-3} log P^□_{8L}` for `L ≠ 0`. -/
theorem cubAE_fhat_eq_comb {L : ℕ} (hL : L ≠ 0) :
    cubAE_fhat L = (-(1 / 21) : ℚ) • (((L : ℚ) ^ 3)⁻¹ • cubAE_logP L) +
      (14 / 21 : ℚ) • ((((2 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (2 * L)) -
      (56 / 21 : ℚ) • ((((4 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (4 * L)) +
      (64 / 21 : ℚ) • ((((8 * L : ℕ) : ℚ) ^ 3)⁻¹ • cubAE_logP (8 * L)) := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  ext α
  rw [cubAE_coeff_fhat]
  simp only [MvPowerSeries.coeff_smul, map_add, map_sub]
  push_cast
  field_simp
  ring

/-- `f̂_L` has constant term `0`. -/
theorem cubAE_constantCoeff_fhat (L : ℕ) : MvPowerSeries.constantCoeff (cubAE_fhat L) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cubAE_coeff_fhat]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cubAE_constantCoeff_logP]
  ring

/-- For `|α| ≤ 2L`, `L ≥ 1`, the coefficient of `f̂_L` is `[t^α] Φ₃` (tex 943-946). -/
theorem cubAE_coeff_fhat_of_le {L : ℕ} (hL : 1 ≤ L) {α : Fin 3 →₀ ℕ}
    (hα : α.degree ≤ 2 * L) :
    MvPowerSeries.coeff α (cubAE_fhat L) = MvPowerSeries.coeff α cubAB_Phi3 := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  rw [cubAE_coeff_fhat, cubAE_coeff_logP_of_le hα, cubAE_coeff_logP_of_le (by omega),
    cubAE_coeff_logP_of_le (by omega), cubAE_coeff_logP_of_le (by omega), cubAB_Phi3,
    cubAB_coeff_Phi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have h := cubAE_weights_identity (L : ℚ) fun i ↦ (cubAB_span ρ i : ℚ)
  push_cast
  simp only [Fin.prod_univ_three] at h ⊢
  field_simp
  linear_combination (cubAB_lam ρ) * h

/-- **Theorem 5.2, formal part** (eq. `bulk:formal-accuracy`, tex 913-918): for every `L ≥ 1`,
`f̂_L - Φ₃ = O_tot(t^{2L+2})`. -/
theorem cubAE_fhat_sub_Phi3 (L : ℕ) (hL : 1 ≤ L) :
    cubAB_IsOTot (cubAE_fhat L - cubAB_Phi3) (2 * L + 2) := by
  rw [cubAB_isOTot_iff]
  intro α hα
  rw [map_sub, sub_eq_zero]
  rcases Nat.lt_or_ge α.degree (2 * L + 1) with h | h
  · exact cubAE_coeff_fhat_of_le hL (by omega)
  · have hodd : Odd α.degree := ⟨L, by omega⟩
    obtain ⟨i, hi⟩ := cubAE_exists_odd_of_odd_degree hodd
    rw [cubAE_coeff_fhat, cubAE_coeff_logP_eq_zero_of_odd _ _ hi,
      cubAE_coeff_logP_eq_zero_of_odd _ _ hi, cubAE_coeff_logP_eq_zero_of_odd _ _ hi,
      cubAE_coeff_logP_eq_zero_of_odd _ _ hi, cubAB_Phi3, cubAB_coeff_Phi_eq_zero_of_odd α hi]
    ring

end

end Ising3D
