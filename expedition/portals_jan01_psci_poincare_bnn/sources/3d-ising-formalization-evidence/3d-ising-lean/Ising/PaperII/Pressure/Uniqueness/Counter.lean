import Ising.PaperII.MagneticField.Overview.Main

/-!
# Paper II, stage P2D: zero-field data do not determine the rows (the algebraic example)

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`, l.206-210): "On the curve `ξ = (1-y)/4`, adding
`ξ(4ξ - 1 + y)` to `𝓕` leaves both its restriction to that curve and its value at `ξ = 0`
unchanged, yet changes `B_1` and `B_2`. This algebraic example illustrates the information lost
by restriction."

Here `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n / n` (eq:Bndef), the curve `ξ = (1-y)/4` is zero field
(`ξ = (1-y)/(4 cosh² h)` at `h = 0`) and `ξ = 0` is infinite field.

* `p2D_delta ξ y = ξ (4ξ - 1 + y)`, the perturbation;
* `p2D_Balt n`, the altered rows `B'_n = B_n + n [ξ^n] ξ(4ξ - 1 + y)`: `B'_1 = B_1 - (1 - y)`,
  `B'_2 = B_2 + 8`, `B'_n = B_n` otherwise;
* `p2D_counterexample`: all clauses of the example, and its meaning for the pressure: the
  altered rows reproduce the zero-field pressure at every temperature, and give a wrong pressure
  in every nonzero field for `0 < y < 1`.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The perturbation `ξ (4ξ - 1 + y)` of section 6.3, l.207. -/
def p2D_delta (ξ y : ℝ) : ℝ := ξ * (4 * ξ - 1 + y)

/-- The altered rows `B'_n = B_n + n [ξ^n] ξ(4ξ - 1 + y) ∈ ℤ[y]`: `B'_1 = B_1 - (1 - y)`,
`B'_2 = B_2 + 8`, and `B'_n = B_n` for `n ≠ 1, 2`. -/
def p2D_Balt (n : ℕ) : ℤ[X] :=
  exAE_B n + (if n = 1 then -(1 - X) else 0) + (if n = 2 then 8 else 0)

/-- **The algebraic example of section 6.3** (l.206-210).

(1) The perturbation `δ(ξ, y) = ξ(4ξ - 1 + y)` vanishes at `ξ = 0` and on the curve
`ξ = (1-y)/4`, for every `y`.

(2) Adding `δ` to `𝓕(ξ, y) = Σ_n B_n(y) ξ^n/n` replaces the rows `B_n` by `B'_n`: as power
series in `ξ`, `Σ_n B'_n(y) ξ^n/n = 𝓕(ξ, y) + ξ(4ξ - (1 - y))`, for every real `y`.

(3) It changes `B_1` and `B_2`, and only these: `B'_1 = B_1 - (1 - y) ≠ B_1`,
`B'_2 = B_2 + 8 ≠ B_2`, `B'_n = B_n` for `n ≠ 1, 2`; the `B'_n` are again integer polynomials.

(4) For every `K ≥ 0` and every real field `h`, with `ξ = (1-y)/(4 cosh² h)`, the altered
series converges to the true value plus `δ(ξ, y)`:
`Σ_{n ≥ 1} B'_n(y) ξ^n/n = 3K + log(2 cosh h) - ψ_{3D}(y, h) + δ(ξ, y)`.

(5) Restriction to the curve: at zero field the altered rows give the zero-field pressure
exactly, `Σ_{n ≥ 1} B'_n(y) ((1-y)/4)^n/n = 3K + log 2 - ψ_{3D}(y, 0)`, for every `K ≥ 0`.

(6) The information lost: for `K > 0` (`0 < y < 1`) and every `h ≠ 0`, `δ(ξ, y) < 0`, so the
altered rows give a wrong pressure in every nonzero field. -/
theorem p2D_counterexample :
    (∀ y : ℝ, p2D_delta 0 y = 0 ∧ p2D_delta ((1 - y) / 4) y = 0) ∧
    (∀ y : ℝ,
      PowerSeries.mk (fun n : ℕ ↦ aeval y (p2D_Balt n) / (n : ℝ)) =
        PowerSeries.mk (fun n : ℕ ↦ aeval y (exAE_B n) / (n : ℝ)) +
          ((X * (4 * X - C (1 - y)) : ℝ[X]) : PowerSeries ℝ) ∧
      ∀ ξ : ℝ, (X * (4 * X - C (1 - y)) : ℝ[X]).eval ξ = p2D_delta ξ y) ∧
    (p2D_Balt 1 = exAE_B 1 - (1 - X) ∧ p2D_Balt 2 = exAE_B 2 + 8 ∧
      p2D_Balt 1 ≠ exAE_B 1 ∧ p2D_Balt 2 ≠ exAE_B 2 ∧
      ∀ n : ℕ, n ≠ 1 → n ≠ 2 → p2D_Balt n = exAE_B n) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (p2D_Balt (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h +
          p2D_delta (exAE_d K / Real.cosh h ^ 2) (exAE_y K))) ∧
    (∀ K : ℝ, 0 ≤ K →
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (p2D_Balt (n + 1)) / (n + 1) * exAE_d K ^ (n + 1))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    ∀ K : ℝ, 0 < K → ∀ h : ℝ, h ≠ 0 →
      p2D_delta (exAE_d K / Real.cosh h ^ 2) (exAE_y K) < 0 := by
  have h1 : ∀ y : ℝ, p2D_delta 0 y = 0 ∧ p2D_delta ((1 - y) / 4) y = 0 := by
    intro y
    constructor <;> (unfold p2D_delta; ring)
  have hrest : ∀ n : ℕ, n ≠ 1 → n ≠ 2 → p2D_Balt n = exAE_B n := by
    intro n hn1 hn2
    simp [p2D_Balt, hn1, hn2]
  have hB1 : p2D_Balt 1 = exAE_B 1 - (1 - X) := by
    simp only [p2D_Balt, ↓reduceIte, OfNat.one_ne_ofNat, add_zero]
    ring
  have hB2 : p2D_Balt 2 = exAE_B 2 + 8 := by
    simp only [p2D_Balt, OfNat.ofNat_ne_one, ↓reduceIte, add_zero]
  have h4 : ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (p2D_Balt (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h +
          p2D_delta (exAE_d K / Real.cosh h ^ 2) (exAE_y K)) := by
    intro K hK h
    have h0 := exAQ_field_global.2.1 K hK h
    have hg : HasSum (fun n : ℕ ↦ (aeval (exAE_y K) (p2D_Balt (n + 1)) -
        aeval (exAE_y K) (exAE_B (n + 1))) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (p2D_delta (exAE_d K / Real.cosh h ^ 2) (exAE_y K)) := by
      have hz : ∀ n ∉ Finset.range 2, (aeval (exAE_y K) (p2D_Balt (n + 1)) -
          aeval (exAE_y K) (exAE_B (n + 1))) / ((n : ℝ) + 1) *
            (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) = 0 := by
        intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        rw [hrest (n + 1) (by omega) (by omega), sub_self, zero_div, zero_mul]
      have hs : HasSum (fun n : ℕ ↦ (aeval (exAE_y K) (p2D_Balt (n + 1)) -
          aeval (exAE_y K) (exAE_B (n + 1))) / ((n : ℝ) + 1) *
            (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
          (∑ n ∈ Finset.range 2, (aeval (exAE_y K) (p2D_Balt (n + 1)) -
            aeval (exAE_y K) (exAE_B (n + 1))) / ((n : ℝ) + 1) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) :=
        hasSum_sum_of_ne_finset_zero hz
      convert hs using 1
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add, Nat.cast_zero, Nat.cast_one, hB1, hB2, map_sub, map_add, map_one,
        aeval_X, map_ofNat]
      unfold p2D_delta
      ring
    have hfun : (fun n : ℕ ↦ aeval (exAE_y K) (p2D_Balt (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) =
        fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) +
          (aeval (exAE_y K) (p2D_Balt (n + 1)) - aeval (exAE_y K) (exAE_B (n + 1))) / (n + 1) *
            (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) := by
      funext n
      ring
    rw [hfun]
    exact h0.add hg
  refine ⟨h1, fun y ↦ ⟨?_, fun ξ ↦ ?_⟩, ⟨hB1, hB2, ?_, ?_, hrest⟩, h4, ?_, ?_⟩
  · have hpoly : (X * (4 * X - C (1 - y)) : ℝ[X]) = C 4 * X ^ 2 - C (1 - y) * X := by
      rw [map_ofNat]
      ring
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe, hpoly,
      coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
    rcases n with _ | _ | _ | n
    · simp
    · rw [hB1, map_sub, map_sub, map_one, aeval_X]
      norm_num
      ring
    · rw [hB2, map_add, map_ofNat]
      norm_num
      ring
    · rw [hrest (n + 1 + 1 + 1) (by omega) (by omega)]
      have e1 : ¬ (n + 1 + 1 + 1 = 2) := by omega
      have e2 : ¬ (1 = n + 1 + 1 + 1) := by omega
      simp only [e1, e2, ↓reduceIte, mul_zero, sub_zero, add_zero]
  · simp only [eval_mul, eval_X, eval_sub, eval_ofNat, eval_C]
    unfold p2D_delta
    ring
  · intro h
    have h' : (1 - X : ℤ[X]) = 0 := by linear_combination hB1 - h
    have := congrArg (Polynomial.eval 0) h'
    simp at this
  · intro h
    have h' : (8 : ℤ[X]) = 0 := by linear_combination h - hB2
    have := congrArg (Polynomial.eval 0) h'
    simp at this
  · intro K hK
    have h := h4 K hK 0
    rw [Real.cosh_zero, one_pow, div_one, mul_one] at h
    have hd : p2D_delta (exAE_d K) (exAE_y K) = 0 := by
      unfold exAE_d
      exact (h1 (exAE_y K)).2
    rw [hd, add_zero] at h
    exact h
  · intro K hK h hh
    have hy : exAE_y K < 1 := by
      unfold exAE_y
      rw [Real.exp_lt_one_iff]
      linarith
    have hc : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh
    have hc2 : 1 < Real.cosh h ^ 2 := by nlinarith
    have hd : 0 < exAE_d K := by
      unfold exAE_d
      linarith
    have hξ : 0 < exAE_d K / Real.cosh h ^ 2 := div_pos hd (by linarith)
    have hlt : exAE_d K / Real.cosh h ^ 2 < exAE_d K := div_lt_self hd hc2
    unfold p2D_delta
    refine mul_neg_of_pos_of_neg hξ ?_
    have : exAE_d K = (1 - exAE_y K) / 4 := rfl
    linarith

end

end Ising3D
