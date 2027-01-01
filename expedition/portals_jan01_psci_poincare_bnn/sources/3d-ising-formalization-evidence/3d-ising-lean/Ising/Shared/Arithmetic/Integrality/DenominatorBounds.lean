import Ising.Shared.Foundations.Prelude

/-!
# Denominators of rational numbers in the bootstrap interval

The exact arithmetic of Theorem HB of the handoff: a rational value of `Δ_ε` in the rigorous
bootstrap interval `[1.41262499, 1.41262557]` has denominator at least `1299`, and then
`α = (3 - 2Δ_ε)/(3 - Δ_ε)` and `ν = 1/(3 - Δ_ε)` have denominators at least `1844` and
`2062`.
-/

namespace Ising3D

/-- Boolean certificate that no fraction with denominator `0 < d < N` lies in `[a / b, a' / b']`:
for each such `d`, the largest natural `m` with `m * b' ≤ a' * d`, namely `a' * d / b'`, still
satisfies `m * b < a * d`. Designed to be evaluated by the kernel (`decide +kernel`). -/
def noFracBelow (a b a' b' : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (d == 0 || decide (a' * d / b' * b < a * d)) && noFracBelow a b a' b' d

/-- Soundness of the certificate `noFracBelow`. -/
theorem lt_of_noFracBelow {a b a' b' N : ℕ} (h : noFracBelow a b a' b' N = true) {d : ℕ}
    (hd₀ : 0 < d) (hd : d < N) : a' * d / b' * b < a * d := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [noFracBelow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
    · exact ih h.2 hd
    · exact h.1.resolve_left (by omega)

/-- If no fraction with denominator `0 < d < N` lies in `[a / b, a' / b']` (certified by
`noFracBelow`), then every rational in `[a / b, a' / b']` has denominator at least `N`. -/
theorem den_ge_of_noFracBelow (a b a' b' N : ℕ) (hb : 0 < b) (hb' : 0 < b')
    (h : noFracBelow a b a' b' N = true) (y : ℚ) (h₁ : (a : ℚ) / b ≤ y)
    (h₂ : y ≤ (a' : ℚ) / b') : N ≤ y.den := by
  by_contra! hlt
  have key := lt_of_noFracBelow h y.den_pos hlt
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hbq' : (0 : ℚ) < b' := by exact_mod_cast hb'
  have hdq : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
  rw [← Rat.num_div_den y, div_le_div_iff₀ hbq hdq] at h₁
  rw [← Rat.num_div_den y, div_le_div_iff₀ hdq hbq'] at h₂
  have hn : (0 : ℚ) ≤ y.num := by
    have h0 : (0 : ℚ) ≤ (y.num : ℚ) * b := le_trans (by positivity) h₁
    exact (mul_nonneg_iff_of_pos_right hbq).mp h0
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hn : (0 : ℤ) ≤ y.num)
  rw [hm] at h₁ h₂
  have h₁' : a * y.den ≤ m * b := by exact_mod_cast h₁
  have h₂' : m * b' ≤ a' * y.den := by exact_mod_cast h₂
  have hm' : m ≤ a' * y.den / b' := (Nat.le_div_iff_mul_le hb').mpr h₂'
  have := Nat.mul_le_mul_right b hm'
  omega

/-- A rational number in `[1.41262499, 1.41262557]` has denominator at least `1299`. -/
theorem den_ge_of_mem_box (x : ℚ) (h₁ : (141262499 : ℚ) / 100000000 ≤ x)
    (h₂ : x ≤ 141262557 / 100000000) : 1299 ≤ x.den :=
  den_ge_of_noFracBelow 141262499 100000000 141262557 100000000 1299 (by norm_num)
    (by norm_num) (by decide +kernel) x (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- For rational `x ∈ [1.41262499, 1.41262557]`, `(3 - 2x)/(3 - x)` has denominator at least
`1844`. -/
theorem den_alpha_ge_of_mem_box (x : ℚ) (h₁ : (141262499 : ℚ) / 100000000 ≤ x)
    (h₂ : x ≤ 141262557 / 100000000) : 1844 ≤ ((3 - 2 * x) / (3 - x)).den := by
  have hpos : (0 : ℚ) < 3 - x := by linarith
  refine den_ge_of_noFracBelow 5824962 52912481 17475002 158737501 1844 (by norm_num)
    (by norm_num) (by decide +kernel) _ ?_ ?_
  · rw [le_div_iff₀ hpos]
    push_cast
    linarith
  · rw [div_le_iff₀ hpos]
    push_cast
    linarith

/-- For rational `x ∈ [1.41262499, 1.41262557]`, `1/(3 - x)` has denominator at least `2062`. -/
theorem den_nu_ge_of_mem_box (x : ℚ) (h₁ : (141262499 : ℚ) / 100000000 ≤ x)
    (h₂ : x ≤ 141262557 / 100000000) : 2062 ≤ (1 / (3 - x)).den := by
  have hpos : (0 : ℚ) < 3 - x := by linarith
  refine den_ge_of_noFracBelow 100000000 158737501 100000000 158737443 2062 (by norm_num)
    (by norm_num) (by decide +kernel) _ ?_ ?_
  · rw [le_div_iff₀ hpos]
    push_cast
    linarith
  · rw [div_le_iff₀ hpos]
    push_cast
    linarith

end Ising3D
