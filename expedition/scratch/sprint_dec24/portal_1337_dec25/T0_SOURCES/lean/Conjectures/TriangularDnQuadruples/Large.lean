import Conjectures.TriangularDnQuadruples.Approx

/-!
# Iterating the gap principle (Sections 5–7)

`q_le_of_gap`: for a solution of the Pell system, if consecutive orders of the gap principle
overlap from `k₀` on, then `q = p · Tp l · Sp j ≤ 2 · Pb k₀ M · 2 p² M`, `M = Tp l ^ 2`.
`step_of_ratio` and `Rb_lim_of` reduce the overlap to finitely many numerical inequalities; they are
used for `l ≤ 4` in `Small.lean`.

For `M ≥ 65918161` (that is, `l ≥ 5`), `k₀ = 4` works (`large_step`) and gives `q ≤ 157 M⁸`
(`q_le_of_large`).
-/

namespace TriangularDnQuadruples

noncomputable section

theorem Pb_eq (k : ℕ) (M : ℝ) :
    Pb k M = 5 / 3 * (1 + 5 * (M + 1) / 2) / (5 * (M + 1) / 2) *
      (5 * (5 / 3) * (1 + 5 * (M + 1) / 2)) ^ k := by
  rw [mul_pow, mul_pow]; unfold Pb; ring

theorem Rb_eq (k : ℕ) (M : ℝ) (hM1 : 1 < M) :
    Rb k M = 27 / 64 / (1 - 1 / M) * (8 * (4 / 27) * (1 / M) ^ 2 / (1 - 1 / M) ^ 2) ^ k := by
  have hM : 0 < M := by linarith
  have e : M ^ k * (1 / M) ^ (3 * k) = ((1 / M) ^ 2) ^ k := by
    rw [show 3 * k = k + 2 * k by ring, pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel hM.ne',
      one_pow, one_mul, pow_mul]
  unfold Rb
  rw [show (8 : ℝ) ^ k * M ^ k * (27 / 64 * (4 / 27) ^ k) * (1 / M) ^ (3 * k) =
    8 ^ k * (27 / 64 * (4 / 27) ^ k) * (M ^ k * (1 / M) ^ (3 * k)) by ring, e]
  have hρ : (1 - 1 / M) ≠ 0 := by
    have : 1 / M < 1 := by rw [div_lt_one hM]; exact hM1
    linarith
  rw [div_pow (8 * (4 / 27) * (1 / M) ^ 2), mul_pow, mul_pow, pow_succ (1 - 1 / M) (2 * k),
    pow_mul]
  field_simp

/-- The consecutive gap orders overlap for every `k ≥ 4` once `M ≥ 65918161`. -/
theorem large_step (k : ℕ) (hk : 4 ≤ k) (M E : ℝ) (hM : 65918161 ≤ M) (hE0 : 0 ≤ E)
    (hE : E ≤ M * (M + 1)) : 4 * Pb (k + 1) M * E * Rb k M < 1 := by
  have hM0 : 0 < M := by linarith
  rw [Pb_eq, Rb_eq k M (by linarith)]
  set y := 1 / M with hy
  have hMy : M * y = 1 := by rw [hy]; field_simp
  have hy0 : 0 < y := by positivity
  have hys : y ≤ 1 / 65918161 := by rw [hy]; gcongr
  set ρ := 1 - y with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρi : 1 / ρ ≤ 1.0000001 := by rw [div_le_iff₀ hρ0, hρ]; linarith
  have hρi0 : 0 ≤ 1 / ρ := by positivity
  set a := 1 + 5 * (M + 1) / 2 with ha
  set w := 5 * (M + 1) / 2 with hw
  have hw0 : 0 < w := by positivity
  have haw : a / w ≤ 1.0000001 := by
    rw [div_le_iff₀ hw0, ha, hw]; linarith
  have haw0 : 0 ≤ a / w := by positivity
  set h := 5 * (5 / 3) * a with hh
  set g := 8 * (4 / 27) * y ^ 2 / ρ ^ 2 with hg
  have hh0 : 0 ≤ h := by positivity
  have hhle : h ≤ 25 / 3 * 2.5000001 * M := by rw [hh, ha]; linarith
  have hg0 : 0 ≤ g := by positivity
  have hgle : g ≤ 32 / 27 * 1.0000001 ^ 2 * y ^ 2 := by
    have e : g = 32 / 27 * (1 / ρ) ^ 2 * y ^ 2 := by rw [hg]; field_simp; ring
    rw [e]
    have : (1 / ρ) ^ 2 ≤ 1.0000001 ^ 2 := pow_le_pow_left₀ hρi0 hρi 2
    gcongr
  have hr0 : 0 ≤ h * g := mul_nonneg hh0 hg0
  have hr : h * g ≤ 24.7 * y := by
    have h1 : h * g ≤ (25 / 3 * 2.5000001 * M) * (32 / 27 * 1.0000001 ^ 2 * y ^ 2) :=
      mul_le_mul hhle hgle hg0 (by positivity)
    have e : (25 / 3 * 2.5000001 * M) * (32 / 27 * 1.0000001 ^ 2 * y ^ 2) =
        (25 / 3 * 2.5000001 * (32 / 27 * 1.0000001 ^ 2)) * y * (M * y) := by ring
    rw [e, hMy] at h1
    have c : (25 / 3 * 2.5000001 * (32 / 27 * 1.0000001 ^ 2) : ℝ) ≤ 24.7 := by norm_num
    nlinarith
  have hr1 : h * g ≤ 1 := by linarith
  have hpow : (h * g) ^ k ≤ (24.7 * y) ^ 4 :=
    (pow_le_pow_of_le_one hr0 hr1 hk).trans (pow_le_pow_left₀ hr0 hr 4)
  have hhE : h * E ≤ (25 / 3 * 2.5000001 * M) * (M * (M + 1)) := mul_le_mul hhle hE hE0 (by positivity)
  have hhE0 : 0 ≤ h * E := mul_nonneg hh0 hE0
  calc 4 * (5 / 3 * a / w * h ^ (k + 1)) * E * (27 / 64 / ρ * g ^ k)
      = 4 * (5 / 3) * (27 / 64) * (a / w) * (1 / ρ) * (h * E) * (h * g) ^ k := by
        rw [mul_pow]; simp only [hh]; ring_nf
    _ ≤ 4 * (5 / 3) * (27 / 64) * 1.0000001 * 1.0000001 * ((25 / 3 * 2.5000001 * M) * (M * (M + 1)))
        * (24.7 * y) ^ 4 := by
        have h1 : 4 * (5 / 3) * (27 / 64) * (a / w) * (1 / ρ) ≤
            4 * (5 / 3) * (27 / 64) * 1.0000001 * 1.0000001 := by
          have := mul_le_mul haw hρi hρi0 (by norm_num)
          nlinarith
        have h2 := mul_le_mul h1 hhE hhE0 (by norm_num)
        exact mul_le_mul h2 hpow (by positivity) (by positivity)
    _ = 4 * (5 / 3) * (27 / 64) * 1.0000001 * 1.0000001 * (25 / 3 * 2.5000001) * 24.7 ^ 4 *
        ((M * y) ^ 2 * (M * y + y) * y) := by ring
    _ < 1 := by
        rw [hMy]
        have : (1 + y) * y ≤ (1 + 1 / 65918161) * (1 / 65918161) :=
          mul_le_mul (by linarith) hys hy0.le (by norm_num)
        norm_num at this ⊢
        linarith

/-- The orders of the gap principle overlap from `k₀` on, once they overlap at `k₀` and the ratio of
consecutive terms is at most `1`. -/
theorem step_of_ratio (M E : ℝ) (hM : 1 < M) (hE0 : 0 ≤ E) (k₀ : ℕ)
    (hr : 5 * (5 / 3) * (1 + 5 * (M + 1) / 2) * (8 * (4 / 27) * (1 / M) ^ 2 / (1 - 1 / M) ^ 2) ≤ 1)
    (hA : 4 * Pb (k₀ + 1) M * E * Rb k₀ M < 1) (k : ℕ) (hk : k₀ ≤ k) :
    4 * Pb (k + 1) M * E * Rb k M < 1 := by
  rw [Pb_eq, Rb_eq k M hM]
  rw [Pb_eq, Rb_eq k₀ M hM] at hA
  have hM0 : 0 < M := by linarith
  have hρ : 0 < 1 - 1 / M := by
    have : 1 / M < 1 := (div_lt_one hM0).mpr hM
    linarith
  set a := 1 + 5 * (M + 1) / 2 with ha
  set w := 5 * (M + 1) / 2 with hw
  set h := 5 * (5 / 3) * a with hh
  set g := 8 * (4 / 27) * (1 / M) ^ 2 / (1 - 1 / M) ^ 2 with hg
  set C := 4 * (5 / 3 * a / w * h) * E * (27 / 64 / (1 - 1 / M)) with hC
  have key : ∀ i : ℕ, 4 * (5 / 3 * a / w * h ^ (i + 1)) * E * (27 / 64 / (1 - 1 / M) * g ^ i) =
      C * (h * g) ^ i := fun i => by rw [mul_pow, pow_succ, hC]; simp only [hh]; ring_nf
  rw [key] at hA ⊢
  have hC0 : 0 ≤ C := by positivity
  have hhg : 0 ≤ h * g := by positivity
  calc C * (h * g) ^ k ≤ C * (h * g) ^ k₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hhg hr hk) hC0
    _ < 1 := hA

/-- `Rb k M → 0`. -/
theorem Rb_lim_of (M : ℝ) (hM : 1 < M) (hg : 8 * (4 / 27) * (1 / M) ^ 2 / (1 - 1 / M) ^ 2 < 1)
    (k₀ : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ k, k₀ ≤ k ∧ Rb k M < ε := by
  have hg0 : 0 ≤ 8 * (4 / 27) * (1 / M) ^ 2 / (1 - 1 / M) ^ 2 := by positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg).const_mul (27 / 64 / (1 - 1 / M))
  rw [mul_zero] at ht
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_order.1 ht).2 ε hε).and (Filter.eventually_ge_atTop k₀)).exists
  exact ⟨k, hk2, by rw [Rb_eq k M hM]; exact hk1⟩

theorem Rb_lim (M : ℝ) (hM : 65918161 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ k, 4 ≤ k ∧ Rb k M < ε := by
  have hM0 : 0 < M := by linarith
  have hy : 1 / M ≤ 1 / 65918161 := by gcongr
  have hρ1 : 1 / 2 ≤ 1 - 1 / M := by linarith
  refine Rb_lim_of M (by linarith) ?_ 4 ε hε
  rw [div_lt_one (by nlinarith)]
  have h1 : (1 / M) ^ 2 ≤ (1 / 65918161) ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
  have h2 : (1 / 2) ^ 2 ≤ (1 - 1 / M) ^ 2 := pow_le_pow_left₀ (by norm_num) hρ1 2
  norm_num at h1 h2 ⊢
  linarith

/-- The final value of the iteration. -/
theorem Pb_four_le (M E : ℝ) (hM : 65918161 ≤ M) (hE0 : 0 ≤ E) (hE : E ≤ M * (M + 1)) :
    2 * Pb 4 M * E ≤ 157 * M ^ 8 := by
  have hM0 : 0 < M := by linarith
  set a := 1 + 5 * (M + 1) / 2 with ha
  set w := 5 * (M + 1) / 2 with hw
  have hw0 : 0 < w := by positivity
  have hEw : E / w ≤ 2 / 5 * M := by
    rw [div_le_iff₀ hw0, hw]; nlinarith
  have hE' : 0 ≤ E / w := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha5 : a ^ 5 ≤ (3 * M) ^ 5 := pow_le_pow_left₀ ha0 (by rw [ha]; linarith) 5
  have e : 2 * Pb 4 M * E = 2 * (5 ^ 4 * (5 / 3) ^ 5) * a ^ 5 * (E / w) := by
    unfold Pb; ring
  rw [e]
  have h1 : 2 * (5 ^ 4 * (5 / 3) ^ 5) * a ^ 5 * (E / w) ≤
      2 * (5 ^ 4 * (5 / 3) ^ 5) * (3 * M) ^ 5 * (2 / 5 * M) := by gcongr
  have hM2 : 10000 ≤ M ^ 2 := by nlinarith
  have hM6 : 0 ≤ M ^ 6 := by positivity
  have h2 : 2 * (5 ^ 4 * (5 / 3) ^ 5) * (3 * M) ^ 5 * (2 / 5 * M) = 1562500 * M ^ 6 := by ring
  have h3 : M ^ 6 * 10000 ≤ M ^ 6 * M ^ 2 := mul_le_mul_of_nonneg_left hM2 hM6
  have h4 : M ^ 8 = M ^ 6 * M ^ 2 := by ring
  linarith

/-- The gap principle iterated from `k₀` for a solution of the Pell system:
`q ≤ 2 · Pb k₀ M · 2 p² M` with `M = Tp l ^ 2`. -/
theorem q_le_of_gap (p n c' d' Z' l j : ℕ) (hn : 8 * n + 1 = p ^ 2)
    (hsol : PellSolution p n c' d' Z' l j) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hstep : ∀ k, k₀ ≤ k → 4 * Pb (k + 1) ((Tp l ^ 2 : ℕ) : ℝ) *
      (2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ)) * Rb k ((Tp l ^ 2 : ℕ) : ℝ) < 1)
    (hlim : ∀ ε > 0, ∃ k, k₀ ≤ k ∧ Rb k ((Tp l ^ 2 : ℕ) : ℝ) < ε) :
    ((p * Tp l * Sp j : ℕ) : ℝ) ≤
      2 * Pb k₀ ((Tp l ^ 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ)) := by
  have hsol' := hsol
  obtain ⟨_, _, _, h2, h3, _, _⟩ := hsol
  have hp : p ≠ 0 := by rintro rfl; omega
  have hT : Tp l ≠ 0 := by rintro h; rw [h] at h2; omega
  have hS : Sp j ≠ 0 := by rintro h; rw [h] at h3; omega
  have hq : (0 : ℝ) < ((p * Tp l * Sp j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  exact gap_iterate _ _ (fun k => Rb k ((Tp l ^ 2 : ℕ) : ℝ)) (fun k => Pb k ((Tp l ^ 2 : ℕ) : ℝ)) k₀ hq
    (by positivity) (fun k => Pb_nonneg k _ (by positivity))
    (fun k hk => by
      have := gap_of_pellSolution p n c' d' Z' l j hn hsol' k (by omega)
      rw [mul_div_assoc]; exact this)
    hstep hlim

/-- **The Rickert bound for `l ≥ 5`.** -/
theorem q_le_of_large (p n c' d' Z' l j : ℕ) (hn : 8 * n + 1 = p ^ 2)
    (hsol : PellSolution p n c' d' Z' l j) (hM : 65918161 ≤ Tp l ^ 2) :
    ((p * Tp l * Sp j : ℕ) : ℝ) ≤ 157 * ((Tp l ^ 2 : ℕ) : ℝ) ^ 8 := by
  have hsol' := hsol
  obtain ⟨_, _, _, h2, _, _, _⟩ := hsol
  have hc : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · subst h; omega
    · exact h
  have hpM : 2 * p ^ 2 ≤ Tp l ^ 2 + 1 := by
    have : 16 * n ≤ 16 * n * c' := Nat.le_mul_of_pos_right _ hc
    omega
  set M : ℝ := ((Tp l ^ 2 : ℕ) : ℝ) with hMdef
  have hMr : (65918161 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hE0 : 0 ≤ 2 * (p : ℝ) ^ 2 * M := by positivity
  have hE : 2 * (p : ℝ) ^ 2 * M ≤ M * (M + 1) := by
    have : 2 * (p : ℝ) ^ 2 ≤ M + 1 := by rw [hMdef]; exact_mod_cast hpM
    nlinarith
  exact (q_le_of_gap p n c' d' Z' l j hn hsol' 4 (by norm_num)
    (fun k hk => large_step k hk M _ hMr hE0 hE) (fun ε hε => Rb_lim M hMr ε hε)).trans
    (Pb_four_le M _ hMr hE0 hE)

end

end TriangularDnQuadruples
