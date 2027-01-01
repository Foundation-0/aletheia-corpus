import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage B: Galochkin's condition makes the bad primes thin

`ackGalochkin_thin` (L-B1): if the operator `Σ_{i ≤ n} c i ∂ ^ i` over `ℤ[X]` satisfies
Galochkin's condition, then `Σ log p / p < ∞` over the primes `p ∈ ackNonNilpPrimes c n`.
-/

open Polynomial

namespace Ising3D

/-- `p ^ k` divides `(k p)!`. -/
theorem ack_pow_dvd_factorial_mul (p k : ℕ) (hp : p.Prime) : p ^ k ∣ (k * p).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k * p).factorial * p.factorial ∣ ((k + 1) * p).factorial := by
      rw [Nat.succ_mul]
      exact Nat.factorial_mul_factorial_dvd_factorial_add _ _
    have h2 : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    rw [pow_succ]
    exact (mul_dvd_mul ih h2).trans h1

/-- For a prime `p` of `ackNonNilpPrimes c n` dividing `s`, Galochkin's denominator `D` of level
`s` is divisible by `p ^ (s / p)`. -/
theorem ack_pow_dvd_galochkinDen (c : ℕ → ℤ[X]) (n s D : ℕ)
    (hD : ∀ m ≤ s, ∀ i < n, ∀ j : ℕ,
      ((m.factorial : ℕ) : ℤ) ∣ (D : ℤ) * (ackRemU c n m i).coeff j)
    (p : ℕ) (hp : p ∈ ackNonNilpPrimes c n) (hps : p ∣ s) (hs : 0 < s) :
    p ^ (s / p) ∣ D := by
  have hpp : p.Prime := hp.1
  have hk : 1 ≤ s / p := Nat.div_pos (Nat.le_of_dvd hs hps) hpp.pos
  have hkp : s / p * p = s := Nat.div_mul_cancel hps
  obtain ⟨i, hi, hne⟩ := hp.2 (s / p) hk
  rw [hkp] at hne
  obtain ⟨j, hj⟩ : ∃ j, ((ackRemU c n s i).map (Int.castRingHom (ZMod p))).coeff j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext j; simpa using hcon j)
  rw [coeff_map, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hj
  have hfac := hD s le_rfl i hi j
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hfac
  have h1 : p ^ (s / p) ∣ D * ((ackRemU c n s i).coeff j).natAbs := by
    have h2 := ack_pow_dvd_factorial_mul p (s / p) hpp
    rw [hkp] at h2
    exact h2.trans hfac
  exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hj)).dvd_of_dvd_mul_right
    h1

/-- The finite partial sums of `Σ log p / p` over primes of `ackNonNilpPrimes c n` are bounded
by `2 log C`, `C` the constant of Galochkin's condition. -/
theorem ack_sum_log_div_le (c : ℕ → ℤ[X]) (n : ℕ) (C : ℝ)
    (hC : ∀ s : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ C ^ (s + 1) ∧ ∀ m ≤ s, ∀ i < n, ∀ j : ℕ,
      ((m.factorial : ℕ) : ℤ) ∣ (D : ℤ) * (ackRemU c n m i).coeff j)
    (P : Finset Nat.Primes) (hP : ∀ p ∈ P, (p : ℕ) ∈ ackNonNilpPrimes c n) :
    ∑ p ∈ P, Real.log (p : ℕ) / (p : ℕ) ≤ 2 * Real.log C := by
  classical
  have hC1 : 1 ≤ C := by
    obtain ⟨D0, hD0, hD0C, -⟩ := hC 0
    have h1 : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0
    simpa using h1.trans hD0C
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hspos : 0 < ∏ p ∈ P, (p : ℕ) := Finset.prod_pos fun p _ ↦ p.prop.pos
  obtain ⟨D, hDpos, hDC, hDdiv⟩ := hC (∏ p ∈ P, (p : ℕ))
  -- each prime power divides `D`
  have hdvd : ∀ p ∈ P, (p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ)) ∣ D := fun p hp ↦
    ack_pow_dvd_galochkinDen c n _ D hDdiv p (hP p hp)
      (Finset.dvd_prod_of_mem (fun q : Nat.Primes ↦ (q : ℕ)) hp) hspos
  -- hence their product divides `D`
  have hprod : (∏ p ∈ P, (p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ))) ∣ D := by
    have h1 : (∏ p ∈ P, (((p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ)) : ℕ) : ℤ)) ∣ (D : ℤ) := by
      refine Finset.prod_dvd_of_coprime (fun p _ q _ hpq ↦ ?_) fun p hp ↦
        Int.natCast_dvd_natCast.mpr (hdvd p hp)
      exact Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow _ _
        ((Nat.coprime_primes p.prop q.prop).mpr fun h ↦ hpq (Subtype.ext h)))
    rw [← Nat.cast_prod] at h1
    exact Int.natCast_dvd_natCast.mp h1
  have hle : ((∏ p ∈ P, (p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ)) : ℕ) : ℝ) ≤ D := by
    exact_mod_cast Nat.le_of_dvd hDpos hprod
  -- take logarithms
  have hlog : ∑ p ∈ P, (((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) / (p : ℕ)) * Real.log (p : ℕ) ≤
      (((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) + 1) * Real.log C := by
    have h1 : Real.log ((∏ p ∈ P, (p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ)) : ℕ) : ℝ) ≤
        Real.log (C ^ ((∏ q ∈ P, (q : ℕ)) + 1)) := by
      have hpos : 0 < ∏ p ∈ P, (p : ℕ) ^ ((∏ q ∈ P, (q : ℕ)) / (p : ℕ)) :=
        Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
      exact Real.log_le_log (by exact_mod_cast hpos) (hle.trans hDC)
    rw [Real.log_pow, Nat.cast_prod, Real.log_prod] at h1
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)) (by exact_mod_cast h1)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_div
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes ↦ (q : ℕ)) hp)
        (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
    · intro p _
      exact_mod_cast (pow_pos p.prop.pos _).ne'
  -- divide by `s`
  have hs1 : (1 : ℝ) ≤ ((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) := by exact_mod_cast hspos
  have hsum : ((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) * ∑ p ∈ P, Real.log (p : ℕ) / (p : ℕ) ≤
      (((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) + 1) * Real.log C := by
    refine le_trans (le_of_eq ?_) hlog
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have h2 : (((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) + 1) * Real.log C ≤
      ((∏ q ∈ P, (q : ℕ) : ℕ) : ℝ) * (2 * Real.log C) := by nlinarith
  exact le_of_mul_le_mul_left (hsum.trans h2) (by linarith)

/-- **L-B1.** Galochkin's condition forces `Σ_{p ∈ ackNonNilpPrimes c n} log p / p < ∞`.

Proof (referee report, section 2). Let `C`, `D_s` be as in `AckGalochkin c n` (`C ≥ 1` from
`s = 0`). Fix a finite set `P` of primes of `ackNonNilpPrimes c n` and put `s = ∏_{p ∈ P} p`.
For `p ∈ P` the index `k = s / p ≥ 1` gives `i < n` and `j` with
`¬ p ∣ (ackRemU c n s i).coeff j`, while `s! ∣ D_s * (ackRemU c n s i).coeff j`; hence
`p ^ (s / p) ∣ s! ∣ D_s` up to the unit part, i.e. `p ^ (s / p) ∣ D_s`. The primes being
distinct, `∏_{p ∈ P} p ^ (s / p) ∣ D_s ≤ C ^ (s + 1)`, so
`Σ_{p ∈ P} (s / p) log p ≤ (s + 1) log C` and `Σ_{p ∈ P} log p / p ≤ 2 log C`. The partial sums
of a nonnegative family being bounded, it is summable. -/
theorem ackGalochkin_thin (c : ℕ → ℤ[X]) (n : ℕ) (hG : AckGalochkin c n) :
    Summable (fun p : Nat.Primes ↦
      (ackNonNilpPrimes c n).indicator (fun q : ℕ ↦ Real.log q / q) (p : ℕ)) := by
  classical
  obtain ⟨C, hC⟩ := hG
  refine summable_of_sum_le (c := 2 * Real.log C) (fun p ↦ Set.indicator_nonneg (fun q _ ↦
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)) _) fun u ↦ ?_
  have h1 := ack_sum_log_div_le c n C hC (u.filter fun p ↦ (p : ℕ) ∈ ackNonNilpPrimes c n)
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [Finset.sum_filter] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)) h1
  by_cases h : (p : ℕ) ∈ ackNonNilpPrimes c n
  · rw [Set.indicator_of_mem h]
    simp only [h, ↓reduceIte]
  · rw [Set.indicator_of_notMem h]
    simp only [h, ↓reduceIte]

end Ising3D
