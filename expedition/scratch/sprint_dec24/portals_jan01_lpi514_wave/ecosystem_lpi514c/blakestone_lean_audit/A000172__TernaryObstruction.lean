import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Arithmetic certificates for the paired dyadic offsets of Sun's polynomials. -/
namespace SunFranel

/-- The quotient after removing the exact ternary power is 1 modulo 3. -/
theorem ternary_unit (h : ℕ) :
    ∃ k : ℤ, (2 : ℤ) ^ (3 ^ h) + 1 = 3 ^ (h + 1) * (3 * k + 1) := by
  induction h with
  | zero => exact ⟨0, by norm_num⟩
  | succ h ih =>
    obtain ⟨k, hk⟩ := ih
    let w : ℤ := 3 ^ h * (3 * k + 1)
    have hx : (2 : ℤ) ^ (3 ^ h) = 3 * w - 1 := by
      dsimp [w]
      rw [pow_succ] at hk
      linarith
    refine ⟨k + (3 * k + 1) * (w ^ 2 - w), ?_⟩
    rw [pow_succ (3 : ℕ) h, pow_mul, hx]
    dsimp [w]
    rw [show h.succ + 1 = h + 1 + 1 by rfl, pow_succ (3 : ℤ) (h+1), pow_succ (3 : ℤ) h]
    ring

/-- Divisibility on the bases B = 2^(3^h+1)+2. -/
theorem base_exact_power (h : ℕ) :
    (3 : ℤ) ^ (h + 1) ∣ 2 ^ (3 ^ h + 1) + 2 ∧
    ¬ (3 : ℤ) ^ (h + 2) ∣ 2 ^ (3 ^ h + 1) + 2 := by
  obtain ⟨k, hk⟩ := ternary_unit h
  have hb : (2 : ℤ) ^ (3^h + 1) + 2 = 3 ^ (h + 1) * (6*k+2) := by
    rw [pow_succ]
    linarith
  rw [hb]
  constructor
  · exact dvd_mul_right _ _
  · rintro ⟨u, hu⟩
    rw [show h + 2 = (h+1)+1 by omega, pow_succ (3 : ℤ) (h+1)] at hu
    have hh : (3 : ℤ) ^ (h+1) ≠ 0 := by positivity
    have hz : (3 : ℤ) ^ (h+1) * (6*k+2-3*u) = 0 := by linarith
    have := (mul_eq_zero.mp hz).resolve_left hh
    omega

/-- The archimedean bound used to control both endpoint multiplicities. -/
theorem ternary_size (H : ℕ) (hH : 9 ≤ H) : 2 ^ (H + 2) + 6 < 3 ^ H := by
  induction H, hH using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, pow_succ (3 : ℕ)]
    omega

/-- Valuations of the literal constant and leading coefficients on both rows. -/
theorem endpoint_bounds (h δ : ℕ) (hh : 2 ≤ h) (hδ : δ ≤ 1) :
    let H := 3 ^ h
    let B := 2 ^ (H + 1) + 2
    let n := B + δ
    let lead := (n.choose (B / 2)) ^ 2 * (n + δ).choose δ
    2 * ((2*n).choose n).factorization 3 < 3*H ∧
    lead.factorization 3 < 3*H-1 := by
  let H := 3 ^ h
  let B := 2 ^ (H + 1) + 2
  let n := B + δ
  change 2 * ((2*n).choose n).factorization 3 < 3*H ∧
    ((n.choose (B/2))^2 * (n+δ).choose δ).factorization 3 < 3*H-1
  have hH : 9 ≤ H := by
    change 3 ^ 2 ≤ (3 : ℕ) ^ h
    exact Nat.pow_le_pow_right (by decide) hh
  have hn : 2*n < 3^H := by
    have hh' := ternary_size H hH
    dsimp [n, B]
    rw [show H+2 = (H+1)+1 by omega, pow_succ] at hh'
    omega
  have hlog := Nat.log_lt_of_lt_pow' (by omega : H ≠ 0) hn
  have hlog' := Nat.log_lt_of_lt_pow' (by omega : H ≠ 0) (by omega : n < 3^H)
  have hconst : ((2*n).choose n).factorization 3 ≤ Nat.log 3 (2*n) :=
    Nat.factorization_choose_le_log
  have hbin : (n.choose (B/2)).factorization 3 ≤ Nat.log 3 n :=
    Nat.factorization_choose_le_log
  have hQ : (3 : ℤ) ^ (h+1) ∣ (B : ℤ) := by
    simpa [B, H] using (base_exact_power h).1
  have hdivZ : (3 : ℤ) ∣ (B : ℤ) := by
    obtain ⟨k,hk⟩ := hQ
    exact ⟨3^h*k, by rw [hk, pow_succ]; ring⟩
  have hdiv : 3 ∣ B := by exact_mod_cast hdivZ
  have he : ((n+δ).choose δ).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
    · simp
    · simp [n]
      omega
  have hchoose : n.choose (B/2) ≠ 0 :=
    (Nat.choose_pos (by dsimp [n]; omega)).ne'
  have hextra : (n+δ).choose δ ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.factorization_mul (pow_ne_zero 2 hchoose) hextra,
    Finsupp.add_apply, he, Nat.factorization_pow, Finsupp.smul_apply]
  simp only [add_zero, nsmul_eq_mul]
  omega

/-- Core of the local obstruction, applicable to either orientation of the polynomial.
Small-index coefficients have norm at most that of the constant term. At
larger indices the powers of x alone dominate every integer coefficient. -/
theorem no_root_of_coefficient_band (c : ℤ) (a : ℕ → ℤ) (cutoff d : ℕ) (x : ℚ)
    (hx : padicNorm 3 x ≤ 1/3) (hgap : (1/3 : ℚ)^cutoff < padicNorm 3 c)
    (hband : ∀ i < d, i+1 < cutoff → padicNorm 3 (a i) ≤ padicNorm 3 c) :
    (c : ℚ) + ∑ i ∈ Finset.range d, (a i : ℚ) * x^(i+1) ≠ 0 := by
  have hc : 0 < padicNorm 3 c := lt_trans (by positivity) hgap
  have hterm (i : ℕ) (hi : i < d) :
      padicNorm 3 ((a i : ℚ) * x^(i+1)) < padicNorm 3 c := by
    rw [padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm 3) x (i+1)]
    by_cases h : i+1 < cutoff
    · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hband i hi h)
          (pow_nonneg (padicNorm.nonneg _) _))
      exact mul_lt_of_lt_one_right hc (pow_lt_one₀ (padicNorm.nonneg _) (by linarith) (by omega))
    · calc
        _ ≤ 1 * (1/3 : ℚ)^(i+1) :=
          mul_le_mul (padicNorm.of_int _) (pow_le_pow_left₀ (padicNorm.nonneg _) hx _)
            (pow_nonneg (padicNorm.nonneg _) _) (by norm_num)
        _ ≤ (1/3 : ℚ)^cutoff := by
          rw [one_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < _ := hgap
  have hsum (s : Finset ℕ) (hs : s ⊆ Finset.range d) :
      padicNorm 3 (∑ i ∈ s, (a i : ℚ) * x^(i+1)) < padicNorm 3 c := by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply lt_of_le_of_lt padicNorm.nonarchimedean
      apply max_lt_iff.mpr
      constructor
      · exact hterm i (Finset.mem_range.mp (hs (Finset.mem_insert_self i s)))
      · exact ih (Finset.Subset.trans (Finset.subset_insert i s) hs)
  intro hz
  have hneg := eq_neg_of_add_eq_zero_left hz
  have hlt := hsum (Finset.range d) (fun _ hi => hi)
  rw [hneg, padicNorm.neg] at hlt
  exact lt_irrefl _ hlt

#print axioms base_exact_power
#print axioms endpoint_bounds
#print axioms no_root_of_coefficient_band
end SunFranel
