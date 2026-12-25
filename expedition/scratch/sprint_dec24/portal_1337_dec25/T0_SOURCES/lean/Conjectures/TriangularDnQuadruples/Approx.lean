import Conjectures.TriangularDnQuadruples.Reduction
import Conjectures.TriangularDnQuadruples.Rickert

/-!
# Simultaneous approximations from a Pell solution (Section 4)

From a solution of the Pell system, with `M = Tp l ^ 2` (`= 16 n c' + 1`), `q = p · Tp l · Sp j`,
`p₁ = 4 n Z'`, `p₂ = p · Sp l · Tp j`:
`|q √(1 - 1/M) - p₁| + |q √(1 + 1/M) - p₂| ≤ 2 p² M / q` (`approx_bound`), and hence, by
`rickert_gap`, `1 ≤ q · Rb k M + Pb k M · 2 p² M / q` for every `k ≥ 1` (`gap_of_pellSolution`).
`gap_iterate` turns such a family of inequalities into an upper bound for `q`.
-/

namespace TriangularDnQuadruples

noncomputable section

theorem abs_sub_le_of_sq (q θ r A : ℝ) (hqθ : 0 < q * θ) (hr : 0 ≤ r) (h : (q * θ) ^ 2 - r ^ 2 = A) :
    |q * θ - r| ≤ |A| / (q * θ) := by
  have hpos : 0 < q * θ + r := by linarith
  have e : |q * θ - r| * (q * θ + r) = |A| := by
    rw [← h, show (q * θ) ^ 2 - r ^ 2 = (q * θ - r) * (q * θ + r) by ring, abs_mul,
      abs_of_pos hpos]
  rw [le_div_iff₀ hqθ, ← e]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem Pb_nonneg (k : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ Pb k M := by
  unfold Pb; positivity

theorem Sp_one : Sp 1 = 5 := rfl

theorem key_ineq (M : ℝ) (hM : 1 ≤ M) : 2 * (M - 1) ≤ (3 * M - 1) * Real.sqrt (1 - 1 / M) := by
  have h3M : 0 < 3 * M - 1 := by linarith
  rw [← div_le_iff₀' h3M]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : (1 - 1 / M) * (3 * M - 1) ^ 2 = (M - 1) * (3 * M - 1) ^ 2 / M := by
    field_simp
  rw [this, le_div_iff₀ (by linarith)]
  have := mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 5 * M ^ 2 - 2 * M + 1 by nlinarith)
  nlinarith

/-- Section 4: the approximation errors. -/
theorem approx_bound (p n c' d' Z' l j : ℕ) (hn : 8 * n + 1 = p ^ 2)
    (hsol : PellSolution p n c' d' Z' l j) :
    |((p * Tp l * Sp j : ℕ) : ℝ) * Real.sqrt (1 - 1 / ((Tp l ^ 2 : ℕ) : ℝ)) - ((4 * n * Z' : ℕ) : ℝ)| +
      |((p * Tp l * Sp j : ℕ) : ℝ) * Real.sqrt (1 + 1 / ((Tp l ^ 2 : ℕ) : ℝ)) -
        ((p * Sp l * Tp j : ℕ) : ℝ)| ≤
      2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ) / ((p * Tp l * Sp j : ℕ) : ℝ) := by
  obtain ⟨hl, hlj, h1, h2, h3, h4, h5⟩ := hsol
  have hc' : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · subst h
      have : Sp 1 ≤ Sp l := Sp_strictMono.monotone hl
      rw [Sp_one] at this; nlinarith
    · exact h
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : Sp 1 ≤ Sp l := Sp_strictMono.monotone hl
      rw [Sp_one] at this; nlinarith
    · exact h
  have hp1 : 1 ≤ p := by nlinarith
  have hT : 1 ≤ Tp l := by nlinarith
  have hS : 1 ≤ Sp j := by nlinarith
  -- real versions
  set P : ℝ := ((p : ℕ) : ℝ)
  set N : ℝ := ((n : ℕ) : ℝ)
  set C : ℝ := ((c' : ℕ) : ℝ)
  set D : ℝ := ((d' : ℕ) : ℝ)
  set T : ℝ := ((Tp l : ℕ) : ℝ)
  set S : ℝ := ((Sp l : ℕ) : ℝ)
  set X : ℝ := ((Sp j : ℕ) : ℝ)
  set Y : ℝ := ((Tp j : ℕ) : ℝ)
  set Z : ℝ := ((Z' : ℕ) : ℝ)
  have rn : 8 * N + 1 = P ^ 2 := by simp only [N, P]; exact_mod_cast hn
  have r1 : 8 * N * C + 1 = S ^ 2 := by simp only [N, C, S]; exact_mod_cast h1
  have r2 : 16 * N * C + 1 = T ^ 2 := by simp only [N, C, T]; exact_mod_cast h2
  have r3 : 8 * N * D + 1 = X ^ 2 := by simp only [N, D, X]; exact_mod_cast h3
  have r4 : 2 * X ^ 2 = Y ^ 2 + 1 := by
    have := Tp_sq j; simp only [X, Y]; exact_mod_cast this.symm
  have r5 : 8 * P ^ 2 * C * D + 1 = Z ^ 2 := by simp only [P, C, D, Z]; exact_mod_cast h5
  have hC : 1 ≤ C := by simp only [C]; exact_mod_cast hc'
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast hn0
  have hPp : 1 ≤ P := by simp only [P]; exact_mod_cast hp1
  have hTp : 1 ≤ T := by simp only [T]; exact_mod_cast hT
  have hXp : 1 ≤ X := by simp only [X]; exact_mod_cast hS
  have hS0 : 0 ≤ S := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  push_cast
  set M : ℝ := T ^ 2 with hMdef
  have hM : 17 ≤ M := by nlinarith
  set q : ℝ := P * T * X
  have hq : 0 < q := by positivity
  set θ₁ := Real.sqrt (1 - 1 / M)
  set θ₂ := Real.sqrt (1 + 1 / M)
  have hθ₁sq : θ₁ ^ 2 = 1 - 1 / M := Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
  have hθ₂sq : θ₂ ^ 2 = 1 + 1 / M := Real.sq_sqrt (by positivity)
  have hθ₁ : 0 < θ₁ := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
  have hθ₂ : 1 ≤ θ₂ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by have h : (0 : ℝ) ≤ 1 / M := (by positivity); linarith)
  have hM0 : M ≠ 0 := by positivity
  -- first error
  have e1 : (q * θ₁) ^ 2 - (4 * N * Z) ^ 2 = 16 * N * (P ^ 2 * C - N) := by
    rw [mul_pow, hθ₁sq]
    have : (q ^ 2 * (1 - 1 / M)) = P ^ 2 * X ^ 2 * (M - 1) := by
      simp only [q, M]; field_simp
    rw [this]
    have hM1 : M - 1 = 16 * N * C := by simp only [M]; linarith
    rw [hM1]
    linear_combination (-16 * N * P ^ 2 * C) * r3 + 16 * N ^ 2 * r5
  have b1 := abs_sub_le_of_sq q θ₁ (4 * N * Z) (16 * N * (P ^ 2 * C - N)) (by positivity)
    (by positivity) e1
  have hA1 : |16 * N * (P ^ 2 * C - N)| ≤ P ^ 2 * (M - 1) := by
    have hM1 : M - 1 = 16 * N * C := by simp only [M]; linarith
    have hNC : N ≤ P ^ 2 * C := by
      have := mul_le_mul_of_nonneg_left hC (sq_nonneg P)
      linarith
    rw [hM1, abs_le]; constructor
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ 2 * (P ^ 2 * C) - N)
      linarith
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ N)
      linarith
  -- second error
  have e2 : (q * θ₂) ^ 2 - (P * S * Y) ^ 2 = P ^ 2 * S ^ 2 := by
    rw [mul_pow, hθ₂sq]
    have : (q ^ 2 * (1 + 1 / M)) = P ^ 2 * X ^ 2 * (M + 1) := by
      simp only [q, M]; field_simp
    rw [this]
    have hM1 : M + 1 = 2 * S ^ 2 := by simp only [M]; linarith
    rw [hM1]
    linear_combination P ^ 2 * S ^ 2 * r4
  have b2 := abs_sub_le_of_sq q θ₂ (P * S * Y) (P ^ 2 * S ^ 2) (by positivity) (by positivity) e2
  have hA2 : |P ^ 2 * S ^ 2| = P ^ 2 * (M + 1) / 2 := by
    have hM1 : M + 1 = 2 * S ^ 2 := by simp only [M]; linarith
    rw [abs_of_nonneg (by positivity), hM1]; ring
  -- combine
  have key := key_ineq M (by linarith)
  calc |q * θ₁ - 4 * N * Z| + |q * θ₂ - P * S * Y|
      ≤ P ^ 2 * (M - 1) / (q * θ₁) + P ^ 2 * (M + 1) / 2 / (q * θ₂) := by
        refine add_le_add (b1.trans ?_) (b2.trans (le_of_eq (by rw [hA2])))
        exact div_le_div_of_nonneg_right hA1 (by positivity)
    _ ≤ P ^ 2 * (M - 1) / (q * θ₁) + P ^ 2 * (M + 1) / 2 / q := by
        gcongr
        calc q = q * 1 := by ring
          _ ≤ q * θ₂ := by gcongr
    _ ≤ P ^ 2 * (3 * M - 1) / 2 / q + P ^ 2 * (M + 1) / 2 / q := by
        gcongr ?_ + _
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left key (show 0 ≤ P ^ 2 * q by positivity)
        linarith
    _ = 2 * P ^ 2 * M / q := by ring

end

/-- The gap principle applied to a solution of the Pell system. -/
theorem gap_of_pellSolution (p n c' d' Z' l j : ℕ) (hn : 8 * n + 1 = p ^ 2)
    (hsol : PellSolution p n c' d' Z' l j) (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ ((p * Tp l * Sp j : ℕ) : ℝ) * Rb k ((Tp l ^ 2 : ℕ) : ℝ) + Pb k ((Tp l ^ 2 : ℕ) : ℝ) *
      (2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ) / ((p * Tp l * Sp j : ℕ) : ℝ)) := by
  have hb := approx_bound p n c' d' Z' l j hn hsol
  obtain ⟨hl, -⟩ := hsol
  have hT : 7 ≤ Tp l := by
    have : Tp 1 ≤ Tp l := by
      unfold Tp; have := Vx_strictMono.monotone hl; have := Uy_strictMono.monotone hl; omega
    exact le_trans (by decide) this
  have hM : 2 ≤ Tp l ^ 2 := by nlinarith
  have hq : p * Tp l * Sp j ≠ 0 := by
    have hp : p ≠ 0 := by rintro rfl; omega
    have hS : Sp j ≠ 0 := by
      have : Sp 0 ≤ Sp j := Sp_strictMono.monotone (Nat.zero_le j)
      rw [Sp_zero] at this; omega
    positivity
  have g := rickert_gap k hk (Tp l ^ 2) hM (p * Tp l * Sp j) (4 * n * Z') (p * Sp l * Tp j)
    (by exact_mod_cast hq)
  push_cast at g hb ⊢
  rw [abs_of_nonneg (by positivity)] at g
  calc (1 : ℝ) ≤ _ := g
    _ ≤ _ := by gcongr; exact Pb_nonneg _ _ (by positivity)

/-- Iterating the gap principle: if consecutive orders overlap from `k₀` on, then
`q ≤ 2 P(k₀) E`. -/
theorem gap_iterate (q E : ℝ) (R P : ℕ → ℝ) (k₀ : ℕ) (hq : 0 < q) (hE : 0 ≤ E)
    (hP : ∀ k, 0 ≤ P k) (hgap : ∀ k, k₀ ≤ k → 1 ≤ q * R k + P k * E / q)
    (hstep : ∀ k, k₀ ≤ k → 4 * P (k + 1) * E * R k < 1)
    (hlim : ∀ ε > 0, ∃ k, k₀ ≤ k ∧ R k < ε) : q ≤ 2 * P k₀ * E := by
  by_contra hcon
  push Not at hcon
  have claim : ∀ k, k₀ ≤ k → 2 * P k * E < q := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hcon
    | succ k hk ih =>
      have h1 := hgap k hk
      have h2 : P k * E / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
      have hR : 1 < 2 * q * R k := by linarith
      have hPE : 0 ≤ P (k + 1) * E := mul_nonneg (hP _) hE
      calc 2 * P (k + 1) * E ≤ 2 * P (k + 1) * E * (2 * q * R k) := by nlinarith
        _ = q * (4 * P (k + 1) * E * R k) := by ring
        _ < q * 1 := by gcongr; exact hstep k hk
        _ = q := mul_one q
  obtain ⟨k, hk, hRk⟩ := hlim (1 / (2 * q)) (by positivity)
  have h1 := hgap k hk
  have h2 : P k * E / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith [claim k hk]
  have : q * R k < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hRk
    linarith
  linarith

end TriangularDnQuadruples
