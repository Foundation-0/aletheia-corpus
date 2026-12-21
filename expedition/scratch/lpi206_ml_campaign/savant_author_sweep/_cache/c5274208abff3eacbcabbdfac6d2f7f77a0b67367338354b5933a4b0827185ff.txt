import Mathlib

open scoped BigOperators

namespace ChowlaReflectedExceptionalPairsProof

section ElementaryBounds

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast factorial_le_pow_self n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hstep : Real.log ((k + 1 : ℕ).factorial : ℝ) =
        Real.log (k + 1 : ℝ) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hk1_pos.ne' hfac_pos.ne']
    have hlog_diff : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have hdiv : Real.log ((k + 1 : ℝ) / (k : ℝ)) ≤ (k + 1 : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hk_pos.le
      have hsimp : (k : ℝ) * ((k + 1 : ℝ) / (k : ℝ) - 1) = 1 := by
        field_simp [hk_pos.ne']
        ring
      linarith
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

private lemma primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      by_cases heven : Even (k + 3)
      · have hnotp : ¬ Nat.Prime (k + 3) := by
          intro hp
          obtain ⟨m, hm⟩ := heven
          have h2 : 2 ∣ k + 3 := ⟨m, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have hsub : (Finset.Icc 1 (k + 3)).filter Nat.Prime =
            (Finset.Icc 1 (k + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have heq : p = k + 3 := by omega
            exact hnotp (heq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (k + 2) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · obtain ⟨m, hm⟩ : ∃ m, k + 3 = 2 * m + 1 := by
          refine ⟨(k + 3) / 2, ?_⟩
          have hmod : (k + 3) % 2 = 1 := by
            by_contra h0
            apply heven
            exact ⟨(k + 3) / 2, by omega⟩
          omega
        have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hm, hsplit, Finset.prod_union hdisj]
        have hlow : (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * m + 1) m := by
          refine Finset.prod_primes_dvd _ ?_ ?_
          · intro p hp
            exact (Finset.mem_filter.mp hp).2.prime
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIoc, hpPrime⟩
            rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
            have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub_eq] at hfac_eq
            have hdvd_num : p ∣ (2 * m + 1).factorial := hpPrime.dvd_factorial.mpr hhi
            rw [← hfac_eq] at hdvd_num
            have hndvd1 : ¬ p ∣ m.factorial := by
              rw [hpPrime.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hpPrime.dvd_factorial]; omega
            have h1 := (hpPrime.dvd_mul.mp hdvd_num).resolve_right hndvd2
            exact (hpPrime.dvd_mul.mp h1).resolve_right hndvd1
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m :=
          Nat.choose_pos (by omega)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hmem1 : m ∈ Finset.range (2 * m + 2) := by
            simp only [Finset.mem_range]; omega
          have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by
            simp only [Finset.mem_range]; omega
          have hne : m ≠ m + 1 := by omega
          have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
              ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc
              Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
                  = ∑ i ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) i := by
                    rw [Finset.sum_pair hne]
              _ ≤ ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
                    Finset.sum_le_sum_of_subset hsub
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            have hsub_eq : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub_eq] at this
          rw [hsym, hsum] at hpair
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ', pow_mul]
            norm_num
          omega
        have hhigh : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 4 ^ m :=
          (Nat.le_of_dvd hchoose_pos hdvd).trans hchoose_le
        calc
          (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
              ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhigh
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma theta_le_two_mul (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hlog_prod : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2
  have hle : ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    push_cast
    linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ))
        = Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) := hlog_prod
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg n)
    _ = 2 * (n : ℝ) := by ring

private lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma sum_log_div_sq_tail (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
    exact Finset.mem_Icc.mpr ⟨hpPrime.two_le, (Finset.mem_Icc.mp hIcc).2⟩
  have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hle1 : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2N : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2N
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ m - 1 := by omega
      exact_mod_cast this
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      calc
        _ = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
            rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
        _ = 1 := by rw [hcast]; ring
    have hinv_diff : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      have h1 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsq_pos.ne', hsq1_pos.ne', hsum_pos.ne']
        linarith
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hprod : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc
          Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
              ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
                mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hsum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        linarith
      nlinarith [mul_le_mul hprod hsum (by positivity) (by positivity)]
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := log_le_two_sqrt (m : ℝ) hm_pos
    have hden : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) := by
      refine div_le_div₀ (by positivity) hlog (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden hm_pos.le
    have hstep2 : (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) =
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsq_pos.ne']
      nlinarith
    have hstep3 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
        8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
    linarith
  have hteles : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc 2 N,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) ≤ 1 := by
    intro N
    by_cases hN : N < 2
    · have hE : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]
      norm_num
    · have hsum_eq : ∀ M : ℕ, 1 ≤ M →
          (∑ m ∈ Finset.Icc 2 (M + 1),
            (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have h2 : Finset.Icc 2 2 = {2} := by decide
          rw [h2, Finset.sum_singleton]
          norm_num
        | succ r hr ihr =>
          have hIr : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp only [Finset.mem_Icc]; omega
          rw [hIr, Finset.sum_insert hnm, ihr]
          have hsub1 : r + 2 - 1 = r + 1 := by omega
          rw [hsub1]
          ring
      have hNeq : N = (N - 1) + 1 := by omega
      rw [hNeq, hsum_eq (N - 1) (by omega)]
      have : (0 : ℝ) ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := hle1
    _ ≤ ∑ m ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ m ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hteles n) (by norm_num)
    _ = 8 := by ring

private lemma factorization_factorial_bounds (n p : ℕ) (hp : Nat.Prime p) (hpn : p ≤ n) :
    ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) ∧
    (n.factorial.factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hlt : n < p ^ (n + 1) := by
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hlog_lt : Nat.log p n < n + 1 :=
    Nat.log_lt_of_lt_pow (by have := hp.pos; omega) hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact multiplicity_factorial hlog_lt
  have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := by
    simp only [Finset.mem_Ico]; have := hp.two_le; omega
  constructor
  · rw [hleg]
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    rw [pow_one] at hle
    exact_mod_cast hle
  · rw [hleg, Nat.cast_sum]
    have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hp.two_le; omega
    have hnm : 1 ∉ Finset.Ico 2 (n + 1) := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnm, pow_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    have htail : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hle_sum : (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h := (Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ))
        simpa [Nat.cast_pow] using h
      have hgeom : (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i) ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by
          rw [div_lt_one hp_pos]; linarith
        have hsub : Finset.Ico 2 (n + 1) ⊆ (Finset.range (n + 1)).image (fun k => k + 2) := by
          intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨h2, hhi⟩
          exact Finset.mem_image.mpr ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i)
              ≤ ∑ i ∈ (Finset.range (n + 1)).image (fun k => k + 2), ((1 : ℝ) / (p : ℝ)) ^ i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ (k + 2) := by
                rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ = ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _; rw [pow_add, mul_comm]
          _ ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [geom_sum_eq hr_lt.ne]
                have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
                have heq : (((1 : ℝ) / (p : ℝ)) ^ (n + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                    (1 - ((1 : ℝ) / (p : ℝ)) ^ (n + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                  rw [← neg_div_neg_eq]
                  ring
                rw [heq]
                refine div_le_div_of_nonneg_right ?_ hpos.le
                have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (n + 1) := by positivity
                linarith
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
      calc
        (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ))
            ≤ ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) / (p : ℝ) ^ i := hle_sum
        _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 1), ((1 : ℝ) / (p : ℝ)) ^ i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [one_div_pow, mul_one_div]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial.factorization.prod (fun p k => p ^ k) = n.factorial :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hsupp : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_lt.le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization, hsupp, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hpPrime.ne_zero)

private noncomputable def mertens1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma mertens1_abs_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |mertens1 n - Real.log (n : ℝ)| ≤ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hleg := log_factorial_eq_sum_factorization n
  have hlow_fac := log_factorial_ge n hn
  have hhi_fac := log_factorial_le n
  have hsum_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by
    rw [hleg]
    calc
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
            have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp hIcc).2).2
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
            exact mul_le_mul_of_nonneg_right hbd hlog_nn
      _ = (n : ℝ) * mertens1 n +
            (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            simp only [mertens1, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _; ring
      _ ≤ (n : ℝ) * mertens1 n + (n : ℝ) * 8 := by
            linarith [mul_le_mul_of_nonneg_left (sum_log_div_sq_tail n) hn_pos.le]
      _ = (n : ℝ) * mertens1 n + 8 * (n : ℝ) := by ring
  have hsum_lower : (n : ℝ) * mertens1 n - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hleg]
    have hdiff : (n : ℝ) * mertens1 n -
        (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      simp only [mertens1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIcc, hpPrime⟩
      have hbd := (factorization_factorial_bounds n p hpPrime (Finset.mem_Icc.mp hIcc).2).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpPrime.one_lt.le)
      have hfloor : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hlt : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpPrime.pos
          nlinarith
        have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      have h1 : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) -
          (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - (n.factorial.factorization p : ℝ)) * Real.log (p : ℝ) := by ring
      rw [h1]
      nlinarith
    linarith [theta_le_two_mul n]
  rw [abs_le]
  constructor
  · have h1 : (n : ℝ) * Real.log (n : ℝ) - 9 * (n : ℝ) ≤ (n : ℝ) * mertens1 n := by linarith
    have h2 : (n : ℝ) * (Real.log (n : ℝ) - 10) ≤ (n : ℝ) * mertens1 n := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos
    linarith
  · have h1 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by linarith
    have h2 : (n : ℝ) * mertens1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + 10) := by nlinarith
    have := le_of_mul_le_mul_left h2 hn_pos
    linarith

end ElementaryBounds

section MertensSecond

private lemma mertens1_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    mertens1 m - mertens1 (m - 1) =
      if Nat.Prime m then Real.log (m : ℝ) / (m : ℝ) else 0 := by
  unfold mertens1
  have hI : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by intro h; exact hnm (Finset.mem_filter.mp h).1)]
    ring
  · ring

private lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (f m - f (m - 1)) * g m) =
      f b * g b - f a * g (a + 1) +
        ∑ m ∈ Finset.Ioo a b, f m * (g m - g (m + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioo a (a + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]
    ring
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm1 : k + 1 ∉ Finset.Ioc a k := by simp only [Finset.mem_Ioc]; omega
    have hIoo : Finset.Ioo a (k + 1) = insert k (Finset.Ioo a k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm2 : k ∉ Finset.Ioo a k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoc, Finset.sum_insert hnm1, hIoo, Finset.sum_insert hnm2, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma tele_inv_log (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) =
    1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnm, ih]
    ring

private lemma tele_loglog (N₁ N₂ : ℕ) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂,
      (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) =
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty]; ring
  | succ k hk ih =>
    have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnm, ih]
    ring

private lemma tele_rec_le_one (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 := by
  have hEq : (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
      1 / (N₁ : ℝ) - 1 / ((N₂ - 1 : ℕ) : ℝ) := by
    induction N₂, hN using Nat.le_induction with
    | base =>
      have hE : Finset.Ioo N₁ (N₁ + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hE, Finset.sum_empty, Nat.succ_sub_one]; ring
    | succ k hk ih =>
      have hIoo : Finset.Ioo N₁ (k + 1) = insert k (Finset.Ioo N₁ k) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnm : k ∉ Finset.Ioo N₁ k := by simp only [Finset.mem_Ioo]; omega
      rw [hIoo, Finset.sum_insert hnm, ih, Nat.succ_sub_one]
      ring
  rw [hEq]
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have h1 : 1 / (N₁ : ℝ) ≤ 1 := by
    rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
  have h2 : (0 : ℝ) ≤ 1 / ((N₂ - 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma log_mul_inv_diff_bounds (N₁ m : ℕ) (hN₁ : 3 ≤ N₁) (hmN1 : N₁ < m) :
    Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) -
      (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
      Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  constructor
  · have hlm_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hN1_pos (by exact_mod_cast hmN1.le)
    have hlm1_ge : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlm1 hlm)
    rw [Real.log_div hlm1.ne' hlm.ne'] at h1
    have hdiff_log : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', Nat.cast_add, Nat.cast_one] at h
      have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h, h2]
    have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      linarith [Real.log_le_log hm_pos (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1))]
    have hgap : (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1) -
        Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
          (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hlm.ne', hlm1.ne']
    have hsq_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        exact_mod_cast this
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hrec : 1 / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        have hEq : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
          linarith
        rw [hEq]
        apply one_div_le_one_div_of_le (by positivity)
        rw [hcast]
        nlinarith
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2
            ≤ (1 / (m : ℝ)) ^ 2 := by nlinarith
        _ = 1 / ((m : ℝ) ^ 2) := by ring
        _ ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := hrec
    have hden_ge : Real.log (N₁ : ℝ) ≤ Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      nlinarith
    have hdiv_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
        (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
        (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      calc
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
            (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
            ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) /
                (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hsq_le (by positivity)
        _ ≤ (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log (N₁ : ℝ) :=
              div_le_div_of_nonneg_left (by linarith [sq_nonneg (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))])
                hlogN1_pos hden_ge
        _ = (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by ring
    linarith only [h1, hgap, hdiv_le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hlm hlm1)
    rw [Real.log_div hlm.ne' hlm1.ne'] at h1
    have h2 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
        1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) := by
      field_simp [hlm.ne', hlm1.ne']
    linarith only [h1, h2]

private lemma reciprocal_prime_sum_interval (N₁ N₂ : ℕ) (hN₁ : 3 ≤ N₁) (hN : N₁ < N₂) :
    Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) - 25 / Real.log (N₁ : ℝ) ≤
      (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) + 25 / Real.log (N₁ : ℝ) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlogN1p1_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ + 1))
  have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₂))
  have hlog_mono_1 : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_le_log hN1_pos (by exact_mod_cast (by omega : N₁ ≤ N₁ + 1))
  have hsum_eq : (∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ m ∈ Finset.Ioc N₁ N₂, (mertens1 m - mertens1 (m - 1)) * (1 / Real.log (m : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_gt : N₁ < m := (Finset.mem_Ioc.mp hm).1
    have hm1 : 1 ≤ m := by omega
    rw [mertens1_succ_sub m hm1]
    split_ifs with hp
    · have hlm : Real.log (m : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      field_simp [hlm]
    · simp
  rw [hsum_eq, sum_by_parts_Ioc mertens1 (fun m => 1 / Real.log (m : ℝ)) N₁ N₂ hN]
  have htele_inv := tele_inv_log N₁ N₂ hN
  have htele_loglog := tele_loglog N₁ N₂ hN
  have htele_rec := tele_rec_le_one N₁ N₂ hN₁ hN
  have hm1_N1 := abs_le.mp (mertens1_abs_sub_log_le N₁ (by omega))
  have hm1_N2 := abs_le.mp (mertens1_abs_sub_log_le N₂ (by omega))
  have hlog_step_N1 : Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ) ≤ 1 / (N₁ : ℝ) := by
    have hN1p_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN1p_pos hN1_pos)
    rw [Real.log_div hN1p_pos.ne' hN1_pos.ne', Nat.cast_add, Nat.cast_one] at h1
    have h2 : ((N₁ : ℝ) + 1) / (N₁ : ℝ) - 1 = 1 / (N₁ : ℝ) := by field_simp [hN1_pos.ne']; ring
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2]
  have hll_N1 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      1 / Real.log (N₁ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogN1p1_pos hlogN1_pos)
    rw [Real.log_div hlogN1p1_pos.ne' hlogN1_pos.ne'] at h1
    have h2 : Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log (N₁ : ℝ) - 1 =
        (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by
      field_simp [hlogN1_pos.ne']
    have h3 : 1 / (N₁ : ℝ) ≤ 1 := by
      rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
    calc
      Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log (N₁ : ℝ))
          ≤ (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log (N₁ : ℝ) := by linarith only [h1, h2]
      _ ≤ (1 / (N₁ : ℝ)) / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right hlog_step_N1 hlogN1_pos.le
      _ ≤ 1 / Real.log (N₁ : ℝ) := div_le_div_of_nonneg_right h3 hlogN1_pos.le
  have hterm_diff_nn : ∀ m ∈ Finset.Ioo N₁ N₂,
      0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))
    linarith only [one_div_le_one_div_of_le hlm hle]
  have hinv_le : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log (N₁ : ℝ) :=
    one_div_le_one_div_of_le hlogN1_pos hlog_mono_1
  have hinv_pos : 0 < 1 / Real.log (N₁ : ℝ) := one_div_pos.mpr hlogN1_pos
  have hten1 : 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) = 10 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by ring
  have hten2 : 10 / Real.log (N₂ : ℝ) = 10 * (1 / Real.log (N₂ : ℝ)) := by ring
  have hten3 : 25 / Real.log (N₁ : ℝ) = 25 * (1 / Real.log (N₁ : ℝ)) := by ring
  constructor
  · have hsum_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).1
      have hdnn := hterm_diff_nn m hm
      have hml := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).1
      nlinarith only [hmbd, hdnn, hml]
    have hsplit_lb :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
            (1 / Real.log (N₁ : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) -
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) -
        (1 / Real.log (N₁ : ℝ)) * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) -
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_lb, htele_loglog, htele_inv] at hsum_lb
    have hrec_mul : (1 / Real.log (N₁ : ℝ)) *
        (∑ m ∈ Finset.Ioo N₁ N₂, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤
        1 / Real.log (N₁ : ℝ) := by
      nlinarith only [htele_rec, hinv_pos]
    have hN2_end : 1 - 10 / Real.log (N₂ : ℝ) ≤ mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) := by
      have h1 : Real.log (N₂ : ℝ) - 10 ≤ mertens1 N₂ := by linarith only [hm1_N2.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) - 10) * (1 / Real.log (N₂ : ℝ)) = 1 - 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) ≤
        1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      have h1 : mertens1 N₁ ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) + 10 := by linarith only [hm1_N1.2, hlog_mono_1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log ((N₁ + 1 : ℕ) : ℝ) + 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 + 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
        field_simp [hlogN1p1_pos.ne']
      linarith only [h2, h3]
    linarith only [hsum_lb, hrec_mul, hN2_end, hN1_end, hll_N1, hinv_le, hinv_pos, hten1, hten2, hten3]
  · have hsum_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          mertens1 m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) ≤
        ∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmN1 : N₁ < m := (Finset.mem_Ioo.mp hm).1
      have hmbd := (abs_le.mp (mertens1_abs_sub_log_le m (by omega))).2
      have hdnn := hterm_diff_nn m hm
      have hmu := (log_mul_inv_diff_bounds N₁ m hN₁ hmN1).2
      nlinarith only [hmbd, hdnn, hmu]
    have hsplit_ub :
        (∑ m ∈ Finset.Ioo N₁ N₂,
          ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            10 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.Ioo N₁ N₂, (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) +
        10 * (∑ m ∈ Finset.Ioo N₁ N₂, (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_ub, htele_loglog, htele_inv] at hsum_ub
    have hN2_end : mertens1 N₂ * (1 / Real.log (N₂ : ℝ)) ≤ 1 + 10 / Real.log (N₂ : ℝ) := by
      have h1 : mertens1 N₂ ≤ Real.log (N₂ : ℝ) + 10 := by linarith only [hm1_N2.2]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log (N₂ : ℝ))
      have h3 : (Real.log (N₂ : ℝ) + 10) * (1 / Real.log (N₂ : ℝ)) = 1 + 10 / Real.log (N₂ : ℝ) := by
        field_simp [hlogN2_pos.ne']
      linarith only [h2, h3]
    have hN1_end : 1 - 1 / Real.log (N₁ : ℝ) - 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
        mertens1 N₁ * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log (N₁ : ℝ) - 10 ≤ mertens1 N₁ := by linarith only [hm1_N1.1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ))
      have h3 : (Real.log (N₁ : ℝ) - 10) * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ)) =
          1 - (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) -
            10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
        field_simp [hlogN1p1_pos.ne']
        ring
      have h4 : (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
          1 / Real.log (N₁ : ℝ) := by
        have hN1_ge1 : (1 : ℝ) / (N₁ : ℝ) ≤ 1 := by
          rw [div_le_one hN1_pos]; exact_mod_cast (by omega : 1 ≤ N₁)
        calc
          (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ)
              ≤ (1 / (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog_step_N1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hN1_ge1 hlogN1p1_pos.le
          _ ≤ 1 / Real.log (N₁ : ℝ) := hinv_le
      linarith only [h2, h3, h4]
    have hll_mono : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN1_pos hlog_mono_1
    linarith only [hsum_ub, hN2_end, hN1_end, hll_mono, hinv_le, hinv_pos, hten1, hten2, hten3]

end MertensSecond

section BrunPureSieve

private lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) =
        ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpascal, pow_succ]
    ring

private lemma bonferroni_even_upper {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℝ) ^ t.card := by
  by_cases hs : s = ∅
  · subst hs
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * r) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]
      intro rfl
      simp
    rw [if_pos rfl, h1, Finset.sum_singleton]
    simp
  · rw [if_neg hs]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩
        exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩
        exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ)
        (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
          ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl
        intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
    rw [pow_mul]
    norm_num

private lemma bad_residues_card (H : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ ¬ p ∣ H) :
    let d := ∏ p ∈ D, p
    ((Finset.range d).filter (fun a => ∀ p ∈ D, a % p = 0 ∨ a % p = H % p)).card =
      2 ^ D.card := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp ih =>
    intro d
    have hp_cond := hD p (Finset.mem_insert_self p s)
    have hs_cond : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ H :=
      fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have ihs := ih hs_cond
    dsimp only at ihs
    set ds := ∏ q ∈ s, q
    have hd_eq : d = p * ds := Finset.prod_insert hp
    have hcop : Nat.Coprime p ds := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqPrime := (hs_cond q hq).1
      exact (Nat.coprime_primes hp_cond.1 hqPrime).mpr (fun heq => hp (heq ▸ hq))
    have hHmod_ne : H % p ≠ 0 := by
      intro h0
      exact hp_cond.2 (Nat.dvd_of_mod_eq_zero h0)
    have hHmod_lt : H % p < p := Nat.mod_lt H hp_cond.1.pos
    have hds_pos : 0 < ds := Finset.prod_pos (fun q hq => (hs_cond q hq).1.pos)
    have hp_pos : 0 < p := hp_cond.1.pos
    let S_p : Finset ℕ := {0, H % p}
    let S_s : Finset ℕ := (Finset.range ds).filter (fun b => ∀ q ∈ s, b % q = 0 ∨ b % q = H % q)
    have hSp_card : S_p.card = 2 := Finset.card_pair hHmod_ne.symm
    have hbij : ((Finset.range d).filter (fun a => ∀ q ∈ insert p s, a % q = 0 ∨ a % q = H % q)).card =
        (S_p ×ˢ S_s).card := by
      refine Finset.card_bij (fun a _ => (a % p, a % ds)) ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hcp := hcond p (Finset.mem_insert_self p s)
          simp only [S_p, Finset.mem_insert, Finset.mem_singleton]
          exact hcp
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hds_pos), ?_⟩
          intro q hq
          have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hq
          rw [Nat.mod_mod_of_dvd a hqdvd]
          exact hcond q (Finset.mem_insert_of_mem hq)
      · intro a₁ ha₁ a₂ ha₂ heq
        have hlt1 : a₁ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
        have hlt2 : a₂ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
        have hm1 : a₁ ≡ a₂ [MOD p] := congrArg Prod.fst heq
        have hm2 : a₁ ≡ a₂ [MOD ds] := congrArg Prod.snd heq
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
        exact hm
      · intro ⟨r, b⟩ hrb
        rcases Finset.mem_product.mp hrb with ⟨hr, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have hr_lt : r < p := by
          simp only [S_p, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hp_pos
          · exact hHmod_lt
        obtain ⟨a, ha_p, ha_ds⟩ := Nat.chineseRemainder hcop r b
        refine ⟨a % (p * ds), ?_, ?_⟩
        · have hlt_d : a % (p * ds) < d := by
            rw [hd_eq]; exact Nat.mod_lt a (Nat.mul_pos hp_pos hds_pos)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with hqp | hqs
          · subst hqp
            rw [Nat.mod_mod_of_dvd a (dvd_mul_right q ds)]
            have : a % q = r := by
              rw [Nat.ModEq] at ha_p
              rwa [Nat.mod_eq_of_lt hr_lt] at ha_p
            rw [this]
            simp only [S_p, Finset.mem_insert, Finset.mem_singleton] at hr
            exact hr
          · have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hqs
            rw [Nat.mod_mod_of_dvd a (dvd_mul_of_dvd_right hqdvd p)]
            have : a % ds = b := by
              rw [Nat.ModEq] at ha_ds
              rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at ha_ds
            rw [← Nat.mod_mod_of_dvd a hqdvd, this]
            exact hb_cond q hqs
        · ext
          · dsimp only
            rw [Nat.mod_mod_of_dvd a (dvd_mul_right p ds)]
            rw [Nat.ModEq] at ha_p
            rwa [Nat.mod_eq_of_lt hr_lt] at ha_p
          · dsimp only
            rw [Nat.mod_mod_of_dvd a (dvd_mul_left ds p)]
            rw [Nat.ModEq] at ha_ds
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at ha_ds
    rw [hbij, Finset.card_product, hSp_card, ihs, Finset.card_insert_of_notMem hp, pow_succ']

private lemma count_Ioo_mod_approx (H d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) - (H : ℝ) / (d : ℝ)| ≤ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hupper : ((Finset.Ioo 0 H).filter (fun n => n % d = r)).card ≤ H / d + 1 := by
    have hinj : Set.InjOn (fun n => n / d)
        (((Finset.Ioo 0 H).filter (fun n => n % d = r)) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxr : x % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyr : y % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hx_eq := Nat.div_add_mod x d
      have hy_eq := Nat.div_add_mod y d
      calc
        x = d * (x / d) + x % d := hx_eq.symm
        _ = d * (y / d) + y % d := by rw [hxy, hxr, hyr]
        _ = y := hy_eq
    have hmap : Set.MapsTo (fun n => n / d)
        (((Finset.Ioo 0 H).filter (fun n => n % d = r)) : Set ℕ)
        ((Finset.range (H / d + 1)) : Set ℕ) := by
      intro x hx
      have hxlt : x < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxlt.le)))
    simpa using Finset.card_le_card_of_injOn (fun n => n / d) hmap hinj
  have hlower : H / d - 1 ≤ ((Finset.Ioo 0 H).filter (fun n => n % d = r)).card := by
    have hinj : Set.InjOn (fun q => (q + 1) * d + r)
        ((Finset.range (H / d - 1)) : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have h1 : (x + 1) * d = (y + 1) * d := Nat.add_right_cancel hxy
      have h2 := Nat.eq_of_mul_eq_mul_right hd h1
      omega
    have hmap : Set.MapsTo (fun q => (q + 1) * d + r)
        ((Finset.range (H / d - 1)) : Set ℕ)
        (((Finset.Ioo 0 H).filter (fun n => n % d = r)) : Set ℕ) := by
      intro q hq
      have hqlt : q < H / d - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hltH : (q + 1) * d + r < H := by
        have h1 : (q + 2) * d ≤ (H / d) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (H / d) * d ≤ H := Nat.div_mul_le_self H d
        nlinarith
      have hpos : 0 < (q + 1) * d + r := by nlinarith
      have hmod : ((q + 1) * d + r) % d = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hltH⟩, hmod⟩)
    simpa using Finset.card_le_card_of_injOn (fun q => (q + 1) * d + r) hmap hinj
  have hdiv_le : ((H / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_ge : (H : ℝ) / (d : ℝ) - 1 ≤ ((H / d : ℕ) : ℝ) := by
    have hlt : H < (H / d + 1) * d := by
      have := Nat.div_add_mod H d
      have := Nat.mod_lt H hd
      nlinarith
    have hltR : (H : ℝ) < (((H / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith
  have hupperR : (((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) ≤ ((H / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hupper
  have hlowerR : ((H / d : ℕ) : ℝ) - 1 ≤ (((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) := by
    by_cases h0 : H / d = 0
    · rw [h0]; simp; linarith
    · have : ((H / d - 1 : ℕ) : ℝ) = ((H / d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
      rw [← this]
      exact_mod_cast hlower
  rw [abs_le]
  constructor <;> linarith

private lemma count_divisible_approx (H : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ ¬ p ∣ H) :
    let d := ∏ p ∈ D, p
    |(((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n))).card : ℝ) -
      (H : ℝ) * (∏ p ∈ D, (2 : ℝ) / (p : ℝ))| ≤ 2 * (2 : ℝ) ^ D.card := by
  classical
  intro d
  have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hD p hp).1.pos)
  let bad := (Finset.range d).filter (fun a => ∀ p ∈ D, a % p = 0 ∨ a % p = H % p)
  have hbad_card : bad.card = 2 ^ D.card := bad_residues_card H D hD
  have hiff : ∀ n ∈ Finset.Ioo 0 H,
      (∀ p ∈ D, p ∣ n ∨ p ∣ (H - n)) ↔ n % d ∈ bad := by
    intro n hn
    have hnlt : n < H := (Finset.mem_Ioo.mp hn).2
    simp only [bad, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hd_pos, true_and]
    refine forall₂_congr fun p hp => ?_
    have hpdvd : p ∣ d := Finset.dvd_prod_of_mem _ hp
    rw [Nat.mod_mod_of_dvd n hpdvd]
    constructor
    · rintro (h1 | h2)
      · left; exact Nat.mod_eq_zero_of_dvd h1
      · right
        have hEq : H = n + (H - n) := (Nat.add_sub_of_le hnlt.le).symm
        obtain ⟨k, hk⟩ := h2
        rw [hEq, hk, Nat.add_mul_mod_self_left]
    · rintro (h1 | h2)
      · left; exact Nat.dvd_of_mod_eq_zero h1
      · right
        have hEq : H = n + (H - n) := (Nat.add_sub_of_le hnlt.le).symm
        have hmod : (n + (H - n)) % p = n % p := by rw [← hEq, h2]
        have hadd := Nat.add_mod n (H - n) p
        have hlt1 : n % p < p := Nat.mod_lt n (hD p hp).1.pos
        have hlt2 : (H - n) % p < p := Nat.mod_lt (H - n) (hD p hp).1.pos
        have h0 : (H - n) % p = 0 := by
          rw [hmod] at hadd
          by_contra hne
          have hsum_pos : 0 < (H - n) % p := Nat.pos_of_ne_zero hne
          by_cases hltp : n % p + (H - n) % p < p
          · rw [Nat.mod_eq_of_lt hltp] at hadd; omega
          · have hsublt : n % p + (H - n) % p - p < p := by omega
            have hmodsub : (n % p + (H - n) % p) % p = n % p + (H - n) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsublt]
            rw [hmodsub] at hadd; omega
        exact Nat.dvd_of_mod_eq_zero h0
  have hpart : ((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n))).card =
      ∑ r ∈ bad, ((Finset.Ioo 0 H).filter (fun n => n % d = r)).card := by
    rw [Finset.filter_congr hiff]
    have hbi : (Finset.Ioo 0 H).filter (fun n => n % d ∈ bad) =
        bad.biUnion (fun r => (Finset.Ioo 0 H).filter (fun n => n % d = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hn, hr⟩; exact ⟨n % d, hr, hn, rfl⟩
      · rintro ⟨r, hr, hn, heq⟩; exact ⟨hn, heq ▸ hr⟩
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro n hn1 hn2
    exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  have hprod_eq : (H : ℝ) * (∏ p ∈ D, (2 : ℝ) / (p : ℝ)) =
      ∑ _r ∈ bad, (H : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, hbad_card, nsmul_eq_mul, Finset.prod_div_distrib,
      Finset.prod_const, Nat.cast_prod]
    push_cast
    ring
  rw [hpart, Nat.cast_sum, hprod_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ bad, ((((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) - (H : ℝ) / (d : ℝ))|
        ≤ ∑ r ∈ bad, |(((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) - (H : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ bad, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro r hr
          exact count_Ioo_mod_approx H d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = 2 * (2 : ℝ) ^ D.card := by
          rw [Finset.sum_const, hbad_card, nsmul_eq_mul]
          push_cast
          ring

private lemma elem_symm_le_pow_div_fact {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (m : ℕ) :
    (∑ D ∈ P.powersetCard m, ∏ x ∈ D, f x) ≤ (∑ x ∈ P, f x) ^ m / (m.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hE : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩
        simp at hc
      rw [hE, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k), zero_div]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : (insert a s).powersetCard (k + 1) =
          s.powersetCard (k + 1) ∪ (s.powersetCard k).image (insert a) := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases haD : a ∈ D
          · right
            refine ⟨D.erase a, ⟨?_, ?_⟩, Finset.insert_erase haD⟩
            · intro x hx
              have hxD := Finset.mem_of_mem_erase hx
              exact (Finset.mem_insert.mp (hsub hxD)).resolve_left (Finset.ne_of_mem_erase hx)
            · rw [Finset.card_erase_of_mem haD, hcard]; omega
          · left
            refine ⟨?_, hcard⟩
            intro x hx
            exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => haD (h ▸ hx))
        · rintro (⟨hsub, hcard⟩ | ⟨E, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨hsub.trans (Finset.subset_insert a s), hcard⟩
          · have haE : a ∉ E := fun h => ha (hsub h)
            exact ⟨Finset.insert_subset_insert a hsub, by rw [Finset.card_insert_of_notMem haE, hcard]⟩
      have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a E))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · have himg : (∑ E ∈ s.powersetCard k, ∏ x ∈ insert a E, f x) =
            f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro E hE
          have haE : a ∉ E := fun h => ha ((Finset.mem_powersetCard.mp hE).1 h)
          rw [Finset.prod_insert haE]
        rw [himg, Finset.sum_insert ha]
        set S := ∑ x ∈ s, f x
        have hS_nn : 0 ≤ S := Finset.sum_nonneg hfs
        have hih1 := ih hfs (k + 1)
        have hih2 := ih hfs k
        have hbinom : S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k ≤ (f a + S) ^ (k + 1) := by
          rw [add_comm (f a) S, add_pow]
          have hpair2 : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hpair2
            (f := fun m => S ^ m * f a ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
            (fun i _ _ => by positivity)
          rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle2
          have hch1 : (k + 1).choose k = k + 1 := by
            rw [Nat.choose_symm_add]
            simpa using Nat.choose_one_right (k + 1)
          have hch2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
          have hsub1 : k + 1 - k = 1 := by omega
          have hsub2 : k + 1 - (k + 1) = 0 := by omega
          rw [hch1, hch2, hsub1, hsub2] at hle2
          simp only [pow_one, pow_zero, Nat.cast_one, Nat.cast_add, mul_one] at hle2
          have hrw : S ^ k * f a * ((k : ℝ) + 1) + S ^ (k + 1) =
              S ^ (k + 1) + ((k : ℝ) + 1) * f a * S ^ k := by ring
          linarith only [hle2, hrw]
        have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        calc
          (∑ D ∈ s.powersetCard (k + 1), ∏ x ∈ D, f x) +
              f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x
              ≤ S ^ (k + 1) / ((k + 1).factorial : ℝ) + f a * (S ^ k / (k.factorial : ℝ)) := by
                linarith [mul_le_mul_of_nonneg_left hih2 hfa]
          _ = (S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k) / ((k + 1).factorial : ℝ) := by
                rw [hfac]
                field_simp [hkfac_pos.ne', (show (k + 1 : ℝ) ≠ 0 by positivity)]
          _ ≤ (f a + S) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right hbinom hfac_pos.le
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha1 : a ∉ E₁ := fun h => ha ((Finset.mem_powersetCard.mp hE₁).1 h)
        have ha2 : a ∉ E₂ := fun h => ha ((Finset.mem_powersetCard.mp hE₂).1 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

private lemma prod_one_sub_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 - f x)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (∏ x ∈ D, f x) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, (-1 : ℝ) ^ (insert a D).card * ∏ x ∈ insert a D, f x) =
            -f a * ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD, pow_succ]
          ring
        rw [himg]
        ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

private lemma brun_pure_sieve (H r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ H) :
    let Λ := ∑ p ∈ P, (2 : ℝ) / (p : ℝ)
    (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ P, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) ≤
      (H : ℝ) * Real.exp (-Λ) +
      (H : ℝ) * (∑ m ∈ Finset.Ioc (2 * r) P.card, Λ ^ m / (m.factorial : ℝ)) +
      2 * (∑ m ∈ Finset.range (2 * r + 1), (2 * (P.card : ℝ)) ^ m) := by
  classical
  intro Λ
  let badP := fun n => P.filter (fun p => p ∣ n ∨ p ∣ (H - n))
  have h1 : (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ P, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) =
      ∑ n ∈ Finset.Ioo 0 H, if badP n = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    apply Finset.filter_congr
    intro n _
    simp [badP, Finset.filter_eq_empty_iff]
  have h2 : (∑ n ∈ Finset.Ioo 0 H, if badP n = ∅ then (1 : ℝ) else 0) ≤
      ∑ n ∈ Finset.Ioo 0 H,
        ∑ D ∈ (badP n).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum (fun n _ => bonferroni_even_upper (badP n) r)
  have hswap :
      (∑ n ∈ Finset.Ioo 0 H,
        ∑ D ∈ (badP n).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n))).card : ℝ) := by
    trans (∑ n ∈ Finset.Ioo 0 H, ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n) then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [badP, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
          fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hdiv p hp⟩, hcard⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have herr :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n))).card : ℝ)) ≤
      (H : ℝ) * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) +
      2 * (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro D hD
    have hDsub : D ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have happrox := count_divisible_approx H D (fun p hp => hP p (hDsub hp))
    set c := (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ (H - n))).card : ℝ)
    set main := (H : ℝ) * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)
    have hsign : |(-1 : ℝ) ^ D.card * (c - main)| ≤ 2 * (2 : ℝ) ^ D.card := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact happrox
    have hle := (abs_le.mp hsign).2
    linarith [show (-1 : ℝ) ^ D.card * c - (H : ℝ) * ((-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) =
      (-1 : ℝ) ^ D.card * (c - main) by ring]
  have hmain_split :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) ≤
      Real.exp (-Λ) + ∑ m ∈ Finset.Ioc (2 * r) P.card, Λ ^ m / (m.factorial : ℝ) := by
    have hfull := prod_one_sub_eq_powerset P (fun p => (2 : ℝ) / (p : ℝ))
    have hcomp := Finset.sum_filter_add_sum_filter_not P.powerset
      (fun D => D.card ≤ 2 * r) (fun D => (-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ))
    have hprod_le_exp : (∏ p ∈ P, (1 - (2 : ℝ) / (p : ℝ))) ≤ Real.exp (-Λ) := by
      have hnonneg : ∀ p ∈ P, 0 ≤ 1 - (2 : ℝ) / (p : ℝ) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).1.two_le
        rw [sub_nonneg, div_le_one (by linarith)]
        exact hp2
      calc
        (∏ p ∈ P, (1 - (2 : ℝ) / (p : ℝ)))
            ≤ ∏ p ∈ P, Real.exp (-((2 : ℝ) / (p : ℝ))) := by
              refine Finset.prod_le_prod₀ hnonneg fun p _ => ?_
              have := Real.add_one_le_exp (-((2 : ℝ) / (p : ℝ)))
              linarith
        _ = Real.exp (∑ p ∈ P, -((2 : ℝ) / (p : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (-Λ) := by rw [Finset.sum_neg_distrib]
    have htail :
        -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) ≤
        ∑ m ∈ Finset.Ioc (2 * r) P.card, Λ ^ m / (m.factorial : ℝ) := by
      have habs : |∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)| ≤
          ∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ p ∈ D, (2 : ℝ) / (p : ℝ) := by
        calc
          _ ≤ ∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
                |(-1 : ℝ) ^ D.card * ∏ p ∈ D, (2 : ℝ) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ p ∈ D, (2 : ℝ) / (p : ℝ) := by
                apply Finset.sum_congr rfl
                intro D _
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))]
      have hset_tail : P.powerset.filter (fun D => ¬ D.card ≤ 2 * r) =
          (Finset.Ioc (2 * r) P.card).biUnion (fun m => P.powersetCard m) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Ioc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hgt⟩
          exact ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩
        · rintro ⟨m, ⟨hm1, _⟩, hsub, hcard⟩
          exact ⟨hsub, by omega⟩
      have hdisj_tail : Set.PairwiseDisjoint (Finset.Ioc (2 * r) P.card : Set ℕ)
          (fun m => P.powersetCard m) := by
        intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left]
        intro D hDi hDj
        exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
      have hgroup :
          (∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) =
          ∑ m ∈ Finset.Ioc (2 * r) P.card, ∑ D ∈ P.powersetCard m, ∏ p ∈ D, (2 : ℝ) / (p : ℝ) := by
        rw [hset_tail, Finset.sum_biUnion hdisj_tail]
      have hle_sum :
          (∑ m ∈ Finset.Ioc (2 * r) P.card, ∑ D ∈ P.powersetCard m, ∏ p ∈ D, (2 : ℝ) / (p : ℝ)) ≤
          ∑ m ∈ Finset.Ioc (2 * r) P.card, Λ ^ m / (m.factorial : ℝ) :=
        Finset.sum_le_sum (fun m _ => elem_symm_le_pow_div_fact P (fun p => (2 : ℝ) / (p : ℝ))
          (fun _ _ => by positivity) m)
      have hneg := (abs_le.mp habs).1
      linarith
    linarith
  have herr_sum :
      (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) ≤
      ∑ m ∈ Finset.range (2 * r + 1), (2 * (P.card : ℝ)) ^ m := by
    have hset_err : P.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun m => P.powersetCard m) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨D.card, by omega, hsub, rfl⟩
      · rintro ⟨m, hm, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    have hdisj_err : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ)
        (fun m => P.powersetCard m) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    rw [hset_err, Finset.sum_biUnion hdisj_err]
    apply Finset.sum_le_sum
    intro m _
    have hin : (∑ D ∈ P.powersetCard m, (2 : ℝ) ^ D.card) =
        ∑ _D ∈ P.powersetCard m, (2 : ℝ) ^ m := by
      apply Finset.sum_congr rfl
      intro D hD; rw [(Finset.mem_powersetCard.mp hD).2]
    rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_pow]
    have hch : (P.card.choose m : ℝ) ≤ (P.card : ℝ) ^ m := by
      exact_mod_cast Nat.choose_le_pow P.card m
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hmain_mul := mul_le_mul_of_nonneg_left hmain_split hH_nn
  linarith

end BrunPureSieve

section MainAssembly

private lemma pow_le_exp_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := hsingle.trans hexp
  rwa [div_le_iff₀ hfac_pos] at hle

private lemma tail_series_bound (Λ : ℝ) (r M : ℕ) (hΛ_nn : 0 ≤ Λ) (hr : 5 * Λ ≤ (2 * r : ℝ)) :
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ)) ≤
      3 * ((3 : ℝ) / 5) ^ (2 * r) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hterm : ∀ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ) ≤ ((3 : ℝ) / 5) ^ m := by
    intro m hm
    have hm_gt : 2 * r < m := (Finset.mem_Ioc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hst := pow_le_exp_mul_factorial m
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfac_ge : ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by rwa [← hexp_eq]
        _ ≤ 3 ^ m * (m.factorial : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hfac_pos.le
              exact pow_le_pow_left₀ (Real.exp_pos 1).le he m
        _ = (m.factorial : ℝ) * 3 ^ m := by ring
    have h5Λ : 5 * Λ ≤ (m : ℝ) := by
      have : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
      linarith
    have hratio : Λ / ((m : ℝ) / 3) ≤ 3 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      Λ ^ m / (m.factorial : ℝ)
          ≤ Λ ^ m / ((m : ℝ) / 3) ^ m :=
            div_le_div_of_nonneg_left (pow_nonneg hΛ_nn m) (by positivity) hfac_ge
      _ = (Λ / ((m : ℝ) / 3)) ^ m := (div_pow _ _ _).symm
      _ ≤ ((3 : ℝ) / 5) ^ m := pow_le_pow_left₀ (by positivity) hratio m
  calc
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Ioc (2 * r) M, ((3 : ℝ) / 5) ^ m := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun k => k + (2 * r + 1)), ((3 : ℝ) / 5) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_image.mpr ⟨m - (2 * r + 1), Finset.mem_range.mpr (by omega), by omega⟩
    _ = ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ (k + (2 * r + 1)) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ = ((3 : ℝ) / 5) ^ (2 * r + 1) * ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; rw [pow_add, mul_comm]
    _ ≤ ((3 : ℝ) / 5) ^ (2 * r + 1) * (5 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (3 : ℝ) / 5 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (M + 1) := by positivity
          have heq : (((3 : ℝ) / 5) ^ (M + 1) - 1) / ((3 : ℝ) / 5 - 1) =
              (5 / 2) * (1 - ((3 : ℝ) / 5) ^ (M + 1)) := by ring
          linarith
    _ ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (2 * r) := by positivity
          linarith

private lemma card_subsets_lt (B m : ℕ) :
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hpow, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hlt,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩⟩
  calc
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card
        ≤ ((Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, B.choose j := by
          apply Finset.sum_congr rfl
          intro j _; rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          calc
            B.choose j ≤ B ^ j := Nat.choose_le_pow B j
            _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
            _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos B) hjlt.le
    _ = m * (B + 1) ^ m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma interval_reciprocal_prime_bounds (lam : ℝ) (hlam : 100 ≤ lam) :
    Real.log 2 - 55 / lam ≤
      (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
      Real.log 2 + 55 / lam := by
  set N₁ := ⌊Real.exp lam⌋₊
  set N₂ := ⌊Real.exp (2 * lam)⌋₊
  have hexp_ge : 100 ≤ Real.exp lam := by
    have := Real.add_one_le_exp lam
    linarith
  have hexp2_ge : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hN1_le : (N₁ : ℝ) ≤ Real.exp lam := Nat.floor_le (Real.exp_pos lam).le
  have hN1_gt : Real.exp lam - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor (Real.exp lam)
  have hN2_le : (N₂ : ℝ) ≤ Real.exp (2 * lam) := Nat.floor_le (Real.exp_pos (2 * lam)).le
  have hN2_gt : Real.exp (2 * lam) - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor (Real.exp (2 * lam))
  have hN1_ge3 : 3 ≤ N₁ := Nat.le_floor (by linarith : (3 : ℝ) ≤ Real.exp lam)
  have hN1_lt_N2 : N₁ < N₂ := by
    have hlt : ((N₁ + 1 : ℕ) : ℝ) ≤ Real.exp (2 * lam) := by push_cast; nlinarith
    have h1 : N₁ + 1 ≤ N₂ := Nat.le_floor hlt
    omega
  have hN1_half : Real.exp lam / 2 ≤ (N₁ : ℝ) := by linarith
  have hN2_half : Real.exp (2 * lam) / 2 ≤ (N₂ : ℝ) := by nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogN1_le : Real.log (N₁ : ℝ) ≤ lam := by
    calc
      Real.log (N₁ : ℝ) ≤ Real.log (Real.exp lam) :=
        Real.log_le_log (by linarith) hN1_le
      _ = lam := Real.log_exp lam
  have hlogN1_ge : lam - 1 ≤ Real.log (N₁ : ℝ) := by
    have h1 : lam - Real.log 2 ≤ Real.log (N₁ : ℝ) := by
      calc
        lam - Real.log 2 = Real.log (Real.exp lam / 2) := by
            rw [Real.log_div (Real.exp_pos lam).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (by positivity) hN1_half
    linarith
  have hlogN2_le : Real.log (N₂ : ℝ) ≤ 2 * lam := by
    calc
      Real.log (N₂ : ℝ) ≤ Real.log (Real.exp (2 * lam)) :=
        Real.log_le_log (by nlinarith) hN2_le
      _ = 2 * lam := Real.log_exp (2 * lam)
  have hlogN2_ge : 2 * lam - 1 ≤ Real.log (N₂ : ℝ) := by
    have h1 : 2 * lam - Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      calc
        2 * lam - Real.log 2 = Real.log (Real.exp (2 * lam) / 2) := by
            rw [Real.log_div (Real.exp_pos (2 * lam)).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₂ : ℝ) := Real.log_le_log (by positivity) hN2_half
    linarith
  have h25_le : 25 / Real.log (N₁ : ℝ) ≤ 50 / lam := by
    have hhalf : lam / 2 ≤ Real.log (N₁ : ℝ) := by linarith
    calc
      25 / Real.log (N₁ : ℝ) ≤ 25 / (lam / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hhalf
      _ = 50 / lam := by ring
  have hll_upper : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      Real.log 2 + 2 / lam := by
    have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log (2 * lam) :=
      Real.log_le_log (by linarith) hlogN2_le
    have h2 : Real.log (lam - 1) ≤ Real.log (Real.log (N₁ : ℝ)) :=
      Real.log_le_log (by linarith) hlogN1_ge
    have h3 : Real.log (2 * lam) - Real.log (lam - 1) =
        Real.log 2 + Real.log (lam / (lam - 1)) := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) (by linarith)]
      ring
    have h4 : Real.log (lam / (lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < lam) (by linarith : 0 < lam - 1))
      have hb : lam / (lam - 1) - 1 = 1 / (lam - 1) := by
        field_simp [(show lam - 1 ≠ 0 by linarith)]
        ring
      have hc : 1 / (lam - 1) ≤ 2 / lam := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      linarith
    linarith
  have hll_lower : Real.log 2 - 2 / lam ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) := by
    have h1 : Real.log (2 * lam - 1) ≤ Real.log (Real.log (N₂ : ℝ)) :=
      Real.log_le_log (by linarith) hlogN2_ge
    have h2 : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log lam :=
      Real.log_le_log (by linarith) hlogN1_le
    have h3 : Real.log (2 * lam - 1) - Real.log lam =
        Real.log 2 - Real.log ((2 * lam) / (2 * lam - 1)) := by
      rw [Real.log_div (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]
      ring
    have h4 : Real.log ((2 * lam) / (2 * lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 * lam) (by linarith : 0 < 2 * lam - 1))
      have hb : (2 * lam) / (2 * lam - 1) - 1 = 1 / (2 * lam - 1) := by
        field_simp [(show 2 * lam - 1 ≠ 0 by linarith)]
        ring
      have hc : 1 / (2 * lam - 1) ≤ 2 / lam := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      linarith
    linarith
  have hrec := reciprocal_prime_sum_interval N₁ N₂ hN1_ge3 hN1_lt_N2
  have h52 : 50 / lam + 2 / lam ≤ 55 / lam := by
    have : 50 / lam + 2 / lam = 52 / lam := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  constructor
  · linarith only [hrec.1, hll_lower, h25_le, h52]
  · linarith only [hrec.2, hll_upper, h25_le, h52]

private lemma excised_primes_sum_le (H : ℕ) (hH : 4 ≤ H) (u : ℝ) (hu : 1 ≤ u) :
    (∑ p ∈ (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ)),
      (1 : ℝ) / (p : ℝ)) ≤
    (Real.log (H : ℝ) / u) * Real.exp (-u) := by
  set E := (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ))
  have hprod_dvd : (∏ p ∈ E, p) ∣ H := by
    refine Finset.prod_primes_dvd H ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2.1
  have hprod_le : ((∏ p ∈ E, p : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < H) hprod_dvd
  have hcard_bound : (E.card : ℝ) * u ≤ Real.log (H : ℝ) := by
    have h1 : (Real.exp u) ^ E.card ≤ ((∏ p ∈ E, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos u).le) ?_
      intro p hp
      exact (Finset.mem_filter.mp hp).2.2.2.le
    have h2 : Real.exp ((E.card : ℝ) * u) ≤ (H : ℝ) := by
      rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
      exact h1.trans hprod_le
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hcard_le : (E.card : ℝ) ≤ Real.log (H : ℝ) / u := by
    rwa [le_div_iff₀ (by linarith)]
  calc
    (∑ p ∈ E, (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ E, Real.exp (-u) := by
          apply Finset.sum_le_sum
          intro p hp
          have hgt : Real.exp u < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos u) hgt.le
    _ = (E.card : ℝ) * Real.exp (-u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le

private lemma eventually_asymptotic_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      100 ≤ L ∧
      100 ≤ L ^ (ε / 8) ∧
      6 * k + 10 ≤ B ∧
      2 * (L / L ^ (ε / 8)) * Real.exp (-(L ^ (ε / 8))) ≤ 1 ∧
      2 * ((10 * Real.log L + 2) * (Real.log 2 + L ^ (1 / 2 - ε / 8))) ≤ L / 2 ∧
      2 * (10 * Real.log L + 3) ≤ Real.exp (L / 4) ∧
      L ^ 2 ≤ Real.exp (L / 4) ∧
      ((6 * k : ℝ) * ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k)) ≤ L ^ (ε / 2) := by
  have hL_tendsto : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, 100 ≤ L := Filter.eventually_ge_atTop 100
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 100 ≤ L ^ (ε / 8) :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 8)).eventually_ge_atTop 100
  have h3 : ∀ᶠ L : ℝ in Filter.atTop,
      (6 * k + 11 : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
    have hcoeff : 0 < (1 / 2 - ε / 4) / Real.log 2 :=
      div_pos (by linarith) (Real.log_pos (by norm_num))
    have ht : Filter.Tendsto (fun L : ℝ => ((1 / 2 - ε / 4) / Real.log 2) * Real.log L)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hcoeff Real.tendsto_log_atTop
    filter_upwards [ht.eventually_ge_atTop (6 * k + 11 : ℝ)] with L hL
    have : ((1 / 2 - ε / 4) / Real.log 2) * Real.log L =
        (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by ring
    linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop,
      2 * (L / L ^ (ε / 8)) * Real.exp (-(L ^ (ε / 8))) ≤ 1 := by
    have hpow : ∃ N : ℕ, (1 : ℝ) ≤ (N : ℝ) * (ε / 8) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
      refine ⟨N, ?_⟩
      have h1 : 8 / ε * (ε / 8) = 1 := by field_simp [hε0.ne']
      nlinarith
    obtain ⟨N, hN⟩ := hpow
    have ht_exp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have ht_u : Filter.Tendsto (fun L : ℝ => L ^ (ε / 8)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by positivity : 0 < ε / 8)
    have ht_comp := ht_exp.comp ht_u
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      ht_comp.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL1 hsmall
    have hL_pos : 0 < L := by linarith
    have hL_le_uN : L ≤ (L ^ (ε / 8)) ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      calc
        L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ ((ε / 8) * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hdiv_le : L / L ^ (ε / 8) ≤ (L ^ (ε / 8)) ^ N := by
      have hu_ge1 : 1 ≤ L ^ (ε / 8) := Real.one_le_rpow hL1 (by positivity)
      exact (div_le_self hL_pos.le hu_ge1).trans hL_le_uN
    have hexp_pos : 0 < Real.exp (-(L ^ (ε / 8))) := Real.exp_pos _
    have hlt : (L ^ (ε / 8)) ^ N * Real.exp (-(L ^ (ε / 8))) < 1 / 2 := hsmall
    nlinarith
  have h5 : ∀ᶠ L : ℝ in Filter.atTop,
      2 * ((10 * Real.log L + 2) * (Real.log 2 + L ^ (1 / 2 - ε / 8))) ≤ L / 2 := by
    have hlo : (fun L : ℝ => Real.log L) =o[Filter.atTop] (fun L : ℝ => L ^ (ε / 8)) :=
      isLittleO_log_rpow_atTop (by positivity : 0 < ε / 8)
    have hlo_ev := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    have hL_rpow : Filter.Tendsto (fun L : ℝ => L ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ), hlo_ev,
      hL_rpow.eventually_ge_atTop (1000 : ℝ)] with L hL hlog_bd hsqrt
    have hL_pos : 0 < L := by linarith
    have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hlog_le : Real.log L ≤ L ^ (ε / 8) := by
      have := hlog_bd
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        abs_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at this
      linarith
    have h1_le_u : 1 ≤ L ^ (ε / 8) := Real.one_le_rpow (by linarith) (by positivity)
    have h1_le_v : 1 ≤ L ^ (1 / 2 - ε / 8) := Real.one_le_rpow (by linarith) (by linarith)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hprod_rpow : L ^ (ε / 8) * L ^ (1 / 2 - ε / 8) = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hsq_rpow : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have ha : 10 * Real.log L + 2 ≤ 12 * L ^ (ε / 8) := by linarith
    have hb : Real.log 2 + L ^ (1 / 2 - ε / 8) ≤ 2 * L ^ (1 / 2 - ε / 8) := by linarith
    have hc : 2 * ((10 * Real.log L + 2) * (Real.log 2 + L ^ (1 / 2 - ε / 8))) ≤
        48 * L ^ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      nlinarith
    nlinarith
  have h6 : ∀ᶠ L : ℝ in Filter.atTop,
      2 * (10 * Real.log L + 3) ≤ Real.exp (L / 4) ∧ L ^ 2 ≤ Real.exp (L / 4) := by
    have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have ht_lin : Filter.Tendsto (fun L : ℝ => L / 4) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
      (ht.comp ht_lin).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with L hL hsmall
    have h1 : (L / 4) ^ 2 * Real.exp (-(L / 4)) < 1 / 16 := hsmall
    have hL2 : L ^ 2 ≤ Real.exp (L / 4) := by
      have hpos : 0 < Real.exp (L / 4) := Real.exp_pos _
      rw [Real.exp_neg] at h1
      have h2 := mul_lt_mul_of_pos_right h1 hpos
      have h3 : (L / 4) ^ 2 * (Real.exp (L / 4))⁻¹ * Real.exp (L / 4) = L ^ 2 / 16 := by
        field_simp [hpos.ne']; ring
      linarith
    have hlog_le : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith)
      linarith
    exact ⟨by nlinarith, hL2⟩
  have h7 : ∀ᶠ L : ℝ in Filter.atTop,
      ((6 * k : ℝ) * ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k)) ≤ L ^ (ε / 2) := by
    by_cases hk0 : k = 0
    · subst hk0
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
      simp only [mul_zero, Nat.cast_zero, zero_mul]
      exact Real.rpow_nonneg (by linarith) _
    · have hk_pos : (0 : ℝ) < (6 * k : ℝ) := by exact_mod_cast (by omega : 0 < 6 * k)
      have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / (24 * (k : ℝ)) by positivity)
      have hlo_ev := hlo.bound (show (0 : ℝ) < 1 by norm_num)
      have hbig : Filter.Tendsto (fun L : ℝ => L ^ (ε / 4)) Filter.atTop Filter.atTop :=
        tendsto_rpow_atTop (by positivity : 0 < ε / 4)
      filter_upwards [Filter.eventually_ge_atTop (100 : ℝ), hlo_ev,
        hbig.eventually_ge_atTop ((6 * k : ℝ) * (4 : ℝ) ^ (6 * k))] with L hL hlog_bd hLbig
      have hL_pos : 0 < L := by linarith
      have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hlog_le : Real.log L ≤ L ^ (ε / (24 * (k : ℝ))) := by
        have := hlog_bd
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
          abs_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at this
        linarith
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hcoeff_le : (1 / 2 - ε / 4) / Real.log 2 ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hu_ge1 : 1 ≤ L ^ (ε / (24 * (k : ℝ))) := Real.one_le_rpow (by linarith) (by positivity)
      have hbase_le : (1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2 ≤
          4 * L ^ (ε / (24 * (k : ℝ))) := by
        have h1 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 =
            ((1 / 2 - ε / 4) / Real.log 2) * Real.log L := by ring
        nlinarith
      have hbase_nn : 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2 := by
        have : 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
          div_nonneg (mul_nonneg (by linarith) hlog_nn) (by linarith)
        linarith
      have hpow_le : ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k) ≤
          (4 : ℝ) ^ (6 * k) * L ^ (ε / 4) := by
        calc
          ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k)
              ≤ (4 * L ^ (ε / (24 * (k : ℝ)))) ^ (6 * k) :=
                pow_le_pow_left₀ hbase_nn hbase_le (6 * k)
          _ = (4 : ℝ) ^ (6 * k) * (L ^ (ε / (24 * (k : ℝ)))) ^ (6 * k) := mul_pow _ _ _
          _ = (4 : ℝ) ^ (6 * k) * L ^ (ε / 4) := by
                congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
                congr 1
                push_cast
                field_simp [(show (k : ℝ) ≠ 0 by exact_mod_cast hk0)]
                ring
      have hprod_eq : L ^ (ε / 4) * L ^ (ε / 4) = L ^ (ε / 2) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      calc
        (6 * k : ℝ) * ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k)
            ≤ (6 * k : ℝ) * ((4 : ℝ) ^ (6 * k) * L ^ (ε / 4)) :=
              mul_le_mul_of_nonneg_left hpow_le hk_pos.le
        _ = ((6 * k : ℝ) * (4 : ℝ) ^ (6 * k)) * L ^ (ε / 4) := by ring
        _ ≤ L ^ (ε / 4) * L ^ (ε / 4) :=
              mul_le_mul_of_nonneg_right hLbig (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (ε / 2) := hprod_eq
  have hall : ∀ᶠ H : ℕ in Filter.atTop,
      4 ≤ H ∧
      100 ≤ Real.log (H : ℝ) ∧
      100 ≤ (Real.log (H : ℝ)) ^ (ε / 8) ∧
      (6 * k + 11 : ℝ) ≤ (1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2 ∧
      2 * (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε / 8))) ≤ 1 ∧
      2 * ((10 * Real.log (Real.log (H : ℝ)) + 2) *
        (Real.log 2 + (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) ≤ Real.log (H : ℝ) / 2 ∧
      (2 * (10 * Real.log (Real.log (H : ℝ)) + 3) ≤ Real.exp (Real.log (H : ℝ) / 4) ∧
        (Real.log (H : ℝ)) ^ 2 ≤ Real.exp (Real.log (H : ℝ) / 4)) ∧
      ((6 * k : ℝ) * ((1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2 + 2) ^ (6 * k)) ≤
        (Real.log (H : ℝ)) ^ (ε / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hL_tendsto.eventually h1,
      hL_tendsto.eventually h2, hL_tendsto.eventually h3, hL_tendsto.eventually h4,
      hL_tendsto.eventually h5, hL_tendsto.eventually h6, hL_tendsto.eventually h7]
      with H h4H ha hb hc hd he hf hg
    exact ⟨h4H, ha, hb, hc, hd, he, hf, hg⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨H₀, hH₀⟩ := hall
  refine ⟨max H₀ 4, le_max_right H₀ 4, ?_⟩
  intro H hH
  obtain ⟨_, ha, hb, hc, hd, he, ⟨hf1, hf2⟩, hg⟩ := hH₀ H ((le_max_left H₀ 4).trans hH)
  refine ⟨ha, hb, ?_, hd, he, hf1, hf2, hg⟩
  have hB_ge : 6 * k + 11 ≤ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ :=
    Nat.le_floor (by exact_mod_cast hc)
  omega

private lemma error_term_bound (ε : ℝ) (hε0 : 0 < ε) (H r cardPS : ℕ)
    (hH_pos : (0 : ℝ) < (H : ℝ))
    (hL100 : 100 ≤ Real.log (H : ℝ))
    (hcard_le : (cardPS : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8)))
    (h2r_le : (2 * r : ℝ) ≤ 10 * Real.log (Real.log (H : ℝ)) + 2)
    (hpow_err : 2 * ((10 * Real.log (Real.log (H : ℝ)) + 2) *
      (Real.log 2 + (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) ≤ Real.log (H : ℝ) / 2)
    (hlin_err : 2 * (10 * Real.log (Real.log (H : ℝ)) + 3) ≤ Real.exp (Real.log (H : ℝ) / 4))
    (hL2_exp : (Real.log (H : ℝ)) ^ 2 ≤ Real.exp (Real.log (H : ℝ) / 4)) :
    2 * (∑ m ∈ Finset.range (2 * r + 1), (2 * (cardPS : ℝ)) ^ m) ≤
      (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε / 2) := by
  set L := Real.log (H : ℝ)
  have hL_pos : 0 < L := by linarith only [hL100]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL100])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set z := Real.exp (L ^ (1 / 2 - ε / 8))
  have hz_ge1 : 1 ≤ z := Real.one_le_exp (Real.rpow_nonneg hL_pos.le _)
  have h2z_ge1 : 1 ≤ 2 * z := by linarith only [hz_ge1]
  have hsum_le : (∑ m ∈ Finset.range (2 * r + 1), (2 * (cardPS : ℝ)) ^ m) ≤
      ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by
    calc
      (∑ m ∈ Finset.range (2 * r + 1), (2 * (cardPS : ℝ)) ^ m)
          ≤ ∑ _m ∈ Finset.range (2 * r + 1), (2 * z) ^ (2 * r) := by
            apply Finset.sum_le_sum
            intro m hm
            have hmlt : m ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            calc
              (2 * (cardPS : ℝ)) ^ m
                  ≤ (2 * z) ^ m := pow_le_pow_left₀ (by positivity) (by linarith only [hcard_le]) m
              _ ≤ (2 * z) ^ (2 * r) := pow_le_pow_right₀ h2z_ge1 hmlt
      _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2z_pow : (2 * z) ^ (2 * r) ≤ Real.exp (L / 2) := by
    have hlog2z : Real.log (2 * z) = Real.log 2 + L ^ (1 / 2 - ε / 8) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h1 : (2 * z) ^ (2 * r) = Real.exp ((2 * r : ℝ) * Real.log (2 * z)) := by
      rw [show (2 * r : ℝ) * Real.log (2 * z) = Real.log (2 * z) * ((2 * r : ℕ) : ℝ) by
        push_cast; ring]
      rw [Real.exp_mul, Real.exp_log (show (0 : ℝ) < 2 * z by linarith only [hz_ge1]),
        Real.rpow_natCast]
    rw [h1, hlog2z]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ Real.log 2 + L ^ (1 / 2 - ε / 8) := by
      have hrp : 0 ≤ L ^ (1 / 2 - ε / 8) := Real.rpow_nonneg hL_pos.le _
      linarith only [hlog2_pos, hrp]
    have hmul := mul_le_mul_of_nonneg_right h2r_le hnn
    have hprod_nn : 0 ≤ (10 * Real.log L + 2) * (Real.log 2 + L ^ (1 / 2 - ε / 8)) :=
      mul_nonneg (by linarith only [hlogL_pos]) hnn
    linarith only [hmul, hpow_err, hprod_nn]
  have hpre : 2 * ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (L / 4) := by
    push_cast
    linarith only [h2r_le, hlin_err]
  have hL_pow_le : L ^ (1 - ε / 2) ≤ L ^ 2 := by
    have h1 : L ^ (1 - ε / 2) ≤ L ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hε0])
    rw [Real.rpow_two] at h1
    exact h1
  have hH_div : Real.exp (3 * L / 4) ≤ (H : ℝ) / L ^ (1 - ε / 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have h1 : Real.exp (3 * L / 4) * L ^ (1 - ε / 2) ≤
        Real.exp (3 * L / 4) * Real.exp (L / 4) :=
      mul_le_mul_of_nonneg_left (hL_pow_le.trans hL2_exp) (Real.exp_pos _).le
    have h2 : Real.exp (3 * L / 4) * Real.exp (L / 4) = (H : ℝ) := by
      rw [← Real.exp_add, show 3 * L / 4 + L / 4 = L by ring, Real.exp_log hH_pos]
    linarith only [h1, h2]
  calc
    2 * (∑ m ∈ Finset.range (2 * r + 1), (2 * (cardPS : ℝ)) ^ m)
        ≤ 2 * (((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = (2 * ((2 * r + 1 : ℕ) : ℝ)) * (2 * z) ^ (2 * r) := by ring
    _ ≤ Real.exp (L / 4) * Real.exp (L / 2) :=
          mul_le_mul hpre h2z_pow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (3 * L / 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ (H : ℝ) / L ^ (1 - ε / 2) := hH_div

private lemma bound_fixed_subset (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k H : ℕ)
    (hH_ge4 : 4 ≤ H)
    (hL100 : 100 ≤ Real.log (H : ℝ))
    (hu100 : 100 ≤ (Real.log (H : ℝ)) ^ (ε / 8))
    (hB_ge : 6 * k + 10 ≤ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hexc : 2 * (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε / 8)) *
      Real.exp (-((Real.log (H : ℝ)) ^ (ε / 8))) ≤ 1)
    (hpow_err : 2 * ((10 * Real.log (Real.log (H : ℝ)) + 2) *
      (Real.log 2 + (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) ≤ Real.log (H : ℝ) / 2)
    (hlin_err : 2 * (10 * Real.log (Real.log (H : ℝ)) + 3) ≤ Real.exp (Real.log (H : ℝ) / 4))
    (hL2_exp : (Real.log (H : ℝ)) ^ 2 ≤ Real.exp (Real.log (H : ℝ) / 4))
    (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_lt : S.card < 6 * k) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let Pj := fun j : ℕ =>
      (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8))⌋₊
        ⌊Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))⌋₊).filter
        (fun p => Nat.Prime p ∧ ¬ p ∣ H)
    let PS := ((Finset.range B) \ S).biUnion Pj
    (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) ≤
      (Real.exp (12 * (k : ℝ) * Real.log 2 + 20) + 4) * (H : ℝ) / L ^ (1 - ε / 2) := by
  classical
  intro L B Pj PS
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_arg_nn : 0 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg (by linarith) hlogL_pos.le) hlog2_pos.le
  have hB_le : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := Nat.floor_le hB_arg_nn
  have hB_gt : (1 / 2 - ε / 4) * Real.log L / Real.log 2 - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
  let lam : ℕ → ℝ := fun j => (2 : ℝ) ^ j * L ^ (ε / 8)
  let PjFull : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊Real.exp (lam j)⌋₊ ⌊Real.exp (2 * lam j)⌋₊).filter Nat.Prime
  have hlam_ge : ∀ j : ℕ, 100 ≤ lam j := by
    intro j
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have : 1 * L ^ (ε / 8) ≤ (2 : ℝ) ^ j * L ^ (ε / 8) :=
      mul_le_mul_of_nonneg_right h2j (by linarith)
    linarith
  have h2lam_le : ∀ j ∈ Finset.range B, 2 * lam j ≤ L ^ (1 / 2 - ε / 8) := by
    intro j hj
    have hjlt : j + 1 ≤ B := Finset.mem_range.mp hj
    have h2pow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjlt
    have h2B_le : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have h1 : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := by
        rwa [le_div_iff₀ hlog2_pos] at hB_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [mul_comm (B : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at h2
      rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos] at h2
      exact h2
    have hmul : (2 : ℝ) ^ (j + 1) * L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) :=
      mul_le_mul_of_nonneg_right (h2pow.trans h2B_le) (Real.rpow_nonneg hL_pos.le _)
    have hadd : L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) = L ^ (1 / 2 - ε / 8) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have heq : 2 * lam j = (2 : ℝ) ^ (j + 1) * L ^ (ε / 8) := by
      simp only [lam, pow_succ']; ring
    linarith
  have hPj_disj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) PjFull := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have hpi_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
    have hpj_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
    have hcmp : ∀ a b : ℕ, a < b → ⌊Real.exp (2 * lam a)⌋₊ ≤ ⌊Real.exp (lam b)⌋₊ := by
      intro a b hab
      refine Nat.floor_mono (Real.exp_le_exp.mpr ?_)
      have h1 : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      have h2 : 2 * lam a = (2 : ℝ) ^ (a + 1) * L ^ (ε / 8) := by simp only [lam, pow_succ']; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hcmp i j hlt; omega
    · have := hcmp j i hgt; omega
  have hPS_cond : ∀ p ∈ PS, Nat.Prime p ∧ ¬ p ∣ H := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact (Finset.mem_filter.mp hpj).2
  set r : ℕ := ⌈5 * Real.log L⌉₊
  have hr_ge : 5 * Real.log L ≤ (r : ℝ) := Nat.le_ceil (5 * Real.log L)
  have hr_le : (r : ℝ) ≤ 5 * Real.log L + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 5 * Real.log L by positivity)
    linarith
  have h2r_le : (2 * r : ℝ) ≤ 10 * Real.log L + 2 := by linarith
  have hbrun := brun_pure_sieve H r PS hPS_cond
  dsimp only at hbrun
  set Λ := ∑ p ∈ PS, (2 : ℝ) / (p : ℝ)
  have hrem_card : ((Finset.range B) \ S).card = B - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, Finset.card_range]
  have hPj_disj_sdiff : Set.PairwiseDisjoint ((((Finset.range B) \ S) : Finset ℕ) : Set ℕ) Pj := by
    intro i hi j hj hij
    have hiB : i ∈ Finset.range B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi)).1
    have hjB : j ∈ Finset.range B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj)).1
    refine Disjoint.mono ?_ ?_ (hPj_disj hiB hjB hij)
    · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hPj_sum_eq : (∑ p ∈ PS, (1 : ℝ) / (p : ℝ)) =
      ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_biUnion hPj_disj_sdiff
  have hΛ_eq : Λ = 2 * ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ) := by
    calc
      Λ = ∑ p ∈ PS, 2 * ((1 : ℝ) / (p : ℝ)) := by
            apply Finset.sum_congr rfl; intro p _; ring
      _ = 2 * ∑ p ∈ PS, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ) := by rw [hPj_sum_eq]
  have hfull_bounds : ∀ j ∈ Finset.range B,
      Real.log 2 - 55 / lam j ≤ (∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) ≤ Real.log 2 + 55 / lam j :=
    fun j _ => interval_reciprocal_prime_bounds (lam j) (hlam_ge j)
  have hrem_err_le : (∑ j ∈ (Finset.range B) \ S, 55 / lam j) ≤ 2 := by
    have herr_geom : (∑ j ∈ Finset.range B, 55 / lam j) ≤ 2 := by
      have h1 : (∑ j ∈ Finset.range B, 55 / lam j) =
          (55 / L ^ (ε / 8)) * ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [lam]
        rw [one_div_pow]
        field_simp [(show L ^ (ε / 8) ≠ 0 by positivity), (show ((2 : ℝ) ^ j) ≠ 0 by positivity)]
      rw [h1, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have h2 : (((1 : ℝ) / 2) ^ B - 1) / ((1 : ℝ) / 2 - 1) = 2 * (1 - ((1 : ℝ) / 2) ^ B) := by ring
      rw [h2]
      have h3 : 55 / L ^ (ε / 8) ≤ 55 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu100
      have h4 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ B := by positivity
      have h5 : ((1 : ℝ) / 2) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j _ _ => by have := hlam_ge j; positivity)).trans herr_geom
  have hΛ_upper : Λ ≤ 2 * Real.log L := by
    have hsub_full : ∀ j, (∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ)) ≤ ∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ) := by
      intro j
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hsum_le : (∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ)) ≤
        (B : ℝ) * Real.log 2 + 2 := by
      calc
        (∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ))
            ≤ ∑ j ∈ (Finset.range B) \ S, (Real.log 2 + 55 / lam j) := by
              apply Finset.sum_le_sum
              intro j hj
              exact (hsub_full j).trans (hfull_bounds j (Finset.mem_sdiff.mp hj).1).2
        _ = (((Finset.range B) \ S).card : ℝ) * Real.log 2 +
              ∑ j ∈ (Finset.range B) \ S, 55 / lam j := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * Real.log 2 + 2 := by
              have hc : (((Finset.range B) \ S).card : ℝ) ≤ (B : ℝ) := by
                rw [hrem_card]; exact_mod_cast Nat.sub_le B S.card
              nlinarith
    have hBlog2 : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := by
      rwa [le_div_iff₀ hlog2_pos] at hB_le
    have hlogL_ge4 : 4 ≤ Real.log L := by
      have he4 : Real.exp 4 ≤ 100 := by
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc
          (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
          _ ≤ 100 := by norm_num
      calc
        (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 4) (he4.trans hL100)
    rw [hΛ_eq]
    nlinarith only [hsum_le, hBlog2, hlogL_ge4, hε0]
  have hexcised_mass :
      (∑ j ∈ (Finset.range B) \ S,
        ((∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ)))) ≤ 1 / 2 := by
    let E := (Finset.Icc 1 H).filter
      (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ))
    let PjExc : ℕ → Finset ℕ := fun j =>
      (Finset.Ioc ⌊Real.exp (lam j)⌋₊ ⌊Real.exp (2 * lam j)⌋₊).filter
        (fun p => Nat.Prime p ∧ p ∣ H)
    have hdiff_eq : ∀ j,
        (∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ PjExc j, (1 : ℝ) / (p : ℝ) := by
      intro j
      have hpart : PjFull j = Pj j ∪ PjExc j := by
        ext p; simp only [PjFull, Pj, PjExc, Finset.mem_union, Finset.mem_filter]; tauto
      have hdj : Disjoint (Pj j) (PjExc j) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2
      rw [hpart, Finset.sum_union hdj]; ring
    have hdisj_exc : Set.PairwiseDisjoint ((((Finset.range B) \ S) : Finset ℕ) : Set ℕ) PjExc := by
      intro i hi j hj hij
      have hiB : i ∈ Finset.range B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi)).1
      have hjB : j ∈ Finset.range B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj)).1
      refine Disjoint.mono ?_ ?_ (hPj_disj hiB hjB hij)
      · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hsub_E : ((Finset.range B) \ S).biUnion PjExc ⊆ E := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      rcases Finset.mem_filter.mp hpj with ⟨hIoc, hpPrime, hpdvd⟩
      have hlo : Real.exp (lam j) < (p : ℝ) :=
        (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
      have hge_u : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlo
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have : 1 * L ^ (ε / 8) ≤ (2 : ℝ) ^ j * L ^ (ε / 8) :=
          mul_le_mul_of_nonneg_right h2j (by linarith)
        linarith
      have hp_le_H : p ≤ H := Nat.le_of_dvd (by omega : 0 < H) hpdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.one_lt.le, hp_le_H⟩,
        hpPrime, hpdvd, hge_u⟩
    calc
      (∑ j ∈ (Finset.range B) \ S,
          ((∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ))))
          = ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ PjExc j, (1 : ℝ) / (p : ℝ) := by
            apply Finset.sum_congr rfl; intro j _; exact hdiff_eq j
      _ = ∑ p ∈ ((Finset.range B) \ S).biUnion PjExc, (1 : ℝ) / (p : ℝ) :=
            (Finset.sum_biUnion hdisj_exc).symm
      _ ≤ ∑ p ∈ E, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_E (fun _ _ _ => by positivity)
      _ ≤ (L / L ^ (ε / 8)) * Real.exp (-(L ^ (ε / 8))) :=
            excised_primes_sum_le H hH_ge4 (L ^ (ε / 8)) (by linarith)
      _ ≤ 1 / 2 := by linarith only [hexc]
  have hΛ_lower : (1 - ε / 2) * Real.log L - (12 * (k : ℝ) * Real.log 2 + 20) ≤ Λ := by
    have hfull_sum :
        (((Finset.range B) \ S).card : ℝ) * Real.log 2 - 2 ≤
        ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ) := by
      calc
        (((Finset.range B) \ S).card : ℝ) * Real.log 2 - 2
            ≤ (((Finset.range B) \ S).card : ℝ) * Real.log 2 -
                ∑ j ∈ (Finset.range B) \ S, 55 / lam j := by linarith only [hrem_err_le]
        _ = ∑ j ∈ (Finset.range B) \ S, (Real.log 2 - 55 / lam j) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (Finset.range B) \ S, ∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              exact (hfull_bounds j (Finset.mem_sdiff.mp hj).1).1
    have hcard_ge : (B : ℝ) - (6 * k : ℝ) ≤ (((Finset.range B) \ S).card : ℝ) := by
      rw [hrem_card]
      have hB_ge' : 6 * k + 10 ≤ B := hB_ge
      have hSB : S.card ≤ B := by omega
      rw [Nat.cast_sub hSB]
      have hS_le : (S.card : ℝ) ≤ (6 * k : ℝ) := by exact_mod_cast hS_lt.le
      linarith only [hS_le]
    have hBlog2_gt : (1 / 2 - ε / 4) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
      have h1 := mul_lt_mul_of_pos_right hB_gt hlog2_pos
      have h2 : ((1 / 2 - ε / 4) * Real.log L / Real.log 2 - 1) * Real.log 2 =
          (1 / 2 - ε / 4) * Real.log L - Real.log 2 := by
        field_simp [hlog2_pos.ne']
      linarith only [h1, h2]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hsum_diff :
        (∑ j ∈ (Finset.range B) \ S, ∑ p ∈ PjFull j, (1 : ℝ) / (p : ℝ)) -
        (∑ j ∈ (Finset.range B) \ S, ∑ p ∈ Pj j, (1 : ℝ) / (p : ℝ)) ≤ 1 / 2 := by
      rwa [← Finset.sum_sub_distrib]
    have hmul_card := mul_le_mul_of_nonneg_right hcard_ge hlog2_pos.le
    rw [hΛ_eq]
    linarith only [hfull_sum, hmul_card, hBlog2_gt, hlog2_le1, hsum_diff]
  have hterm1 : Real.exp (-Λ) ≤ Real.exp (12 * (k : ℝ) * Real.log 2 + 20) / L ^ (1 - ε / 2) := by
    have h1 : -Λ ≤ (12 * (k : ℝ) * Real.log 2 + 20) - (1 - ε / 2) * Real.log L := by linarith only [hΛ_lower]
    calc
      Real.exp (-Λ)
          ≤ Real.exp ((12 * (k : ℝ) * Real.log 2 + 20) - (1 - ε / 2) * Real.log L) :=
            Real.exp_le_exp.mpr h1
      _ = Real.exp (12 * (k : ℝ) * Real.log 2 + 20) / Real.exp ((1 - ε / 2) * Real.log L) :=
            Real.exp_sub _ _
      _ = Real.exp (12 * (k : ℝ) * Real.log 2 + 20) / L ^ (1 - ε / 2) := by
            congr 1; rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]
  have hterm2 : (∑ m ∈ Finset.Ioc (2 * r) PS.card, Λ ^ m / (m.factorial : ℝ)) ≤
      3 / L ^ (1 - ε / 2) := by
    have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg (fun _ _ => by positivity)
    have h5Λ : 5 * Λ ≤ (2 * r : ℝ) := by linarith only [hΛ_upper, hr_ge]
    have ht := tail_series_bound Λ r PS.card hΛ_nn h5Λ
    have hlog35 : Real.log ((3 : ℝ) / 5) ≤ -2 / 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 5 by norm_num)
      linarith
    have hpow_le : ((3 : ℝ) / 5) ^ (2 * r) ≤ 1 / L ^ (1 - ε / 2) := by
      have h1 : ((3 : ℝ) / 5) ^ (2 * r) = Real.exp ((2 * r : ℝ) * Real.log ((3 : ℝ) / 5)) := by
        rw [show (2 * r : ℝ) * Real.log ((3 : ℝ) / 5) = Real.log ((3 : ℝ) / 5) * ((2 * r : ℕ) : ℝ) by
          push_cast; ring]
        rw [Real.exp_mul, Real.exp_log (show (0 : ℝ) < (3 : ℝ) / 5 by norm_num), Real.rpow_natCast]
      rw [h1]
      have h2 : (2 * r : ℝ) * Real.log ((3 : ℝ) / 5) ≤ -(1 - ε / 2) * Real.log L := by
        have h2r_ge : 10 * Real.log L ≤ (2 * r : ℝ) := by linarith only [hr_ge]
        nlinarith only [h2r_ge, hlog35, hlogL_pos, hε0]
      calc
        Real.exp ((2 * r : ℝ) * Real.log ((3 : ℝ) / 5))
            ≤ Real.exp (-(1 - ε / 2) * Real.log L) := Real.exp_le_exp.mpr h2
        _ = 1 / Real.exp ((1 - ε / 2) * Real.log L) := by
              rw [neg_mul, Real.exp_neg, one_div]
        _ = 1 / L ^ (1 - ε / 2) := by
              congr 1; rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]
    calc
      (∑ m ∈ Finset.Ioc (2 * r) PS.card, Λ ^ m / (m.factorial : ℝ))
          ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := ht
      _ ≤ 3 * (1 / L ^ (1 - ε / 2)) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ = 3 / L ^ (1 - ε / 2) := by ring
  have hterm3 : 2 * (∑ m ∈ Finset.range (2 * r + 1), (2 * (PS.card : ℝ)) ^ m) ≤
      (H : ℝ) / L ^ (1 - ε / 2) := by
    set z := Real.exp (L ^ (1 / 2 - ε / 8))
    have hz_ge1 : 1 ≤ z := Real.one_le_exp (Real.rpow_nonneg hL_pos.le _)
    have hPS_le_z : (PS.card : ℝ) ≤ z := by
      have hsub_Icc : PS ⊆ Finset.Icc 1 ⌊z⌋₊ := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
        rcases Finset.mem_filter.mp hpj with ⟨hIoc, hpPrime, _⟩
        have hhi : (p : ℝ) ≤ Real.exp (2 * lam j) :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
        have hle_z : (p : ℝ) ≤ z := hhi.trans (Real.exp_le_exp.mpr (h2lam_le j (Finset.mem_sdiff.mp hj).1))
        exact Finset.mem_Icc.mpr ⟨hpPrime.one_lt.le, (Nat.le_floor_iff (by linarith only [hz_ge1])).mpr hle_z⟩
      have hc : PS.card ≤ ⌊z⌋₊ := by
        calc
          PS.card ≤ (Finset.Icc 1 ⌊z⌋₊).card := Finset.card_le_card hsub_Icc
          _ = ⌊z⌋₊ := by rw [Nat.card_Icc]; omega
      calc
        (PS.card : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hc
        _ ≤ z := Nat.floor_le (by linarith only [hz_ge1])
    exact error_term_bound ε hε0 H r PS.card hH_pos hL100 hPS_le_z h2r_le hpow_err hlin_err hL2_exp
  have hmul1 := mul_le_mul_of_nonneg_left hterm1 hH_pos.le
  have hmul2 := mul_le_mul_of_nonneg_left hterm2 hH_pos.le
  calc
    (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ)
        ≤ (H : ℝ) * (Real.exp (12 * (k : ℝ) * Real.log 2 + 20) / L ^ (1 - ε / 2)) +
            (H : ℝ) * (3 / L ^ (1 - ε / 2)) + (H : ℝ) / L ^ (1 - ε / 2) := by
          linarith only [hbrun, hmul1, hmul2, hterm3]
    _ = (Real.exp (12 * (k : ℝ) * Real.log 2 + 20) + 4) * (H : ℝ) / L ^ (1 - ε / 2) := by ring

end MainAssembly

end ChowlaReflectedExceptionalPairsProof

theorem Conjectures.Goldbach.ChowlaReflectedExceptionalPairs : (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let hit := fun j n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
          p ∣ n
      let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
      (((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card : ℝ) ≤
        C * (H : ℝ) / L ^ (1 - ε)) := by
  classical
  intro ε hε0 hε1 k _hk
  set C : ℝ := Real.exp (12 * (k : ℝ) * Real.log 2 + 20) + 4
  refine ⟨C, by positivity, ?_⟩
  obtain ⟨H₀, hH₀_ge4, hH₀⟩ :=
    ChowlaReflectedExceptionalPairsProof.eventually_asymptotic_bounds ε hε0 hε1 k
  refine ⟨H₀, hH₀_ge4, ?_⟩
  intro H hH _hEven
  dsimp only
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let hit := fun j n : ℕ =>
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
      p ∣ n
  let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
  obtain ⟨hL100, hu100, hB_ge, hexc, hpow_err, hlin_err, hL2_exp, hsub_cnt⟩ := hH₀ H hH
  have hH_ge4 : 4 ≤ H := hH₀_ge4.trans hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_le : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogL_pos.le) hlog2_pos.le)
  let Pj : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8))⌋₊
      ⌊Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))⌋₊).filter
      (fun p => Nat.Prime p ∧ ¬ p ∣ H)
  let goodSubsets := (Finset.range B).powerset.filter (fun S => S.card < 6 * k)
  let PS : Finset ℕ → Finset ℕ := fun S => ((Finset.range B) \ S).biUnion Pj
  have hcover : (Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n)) ⊆
      goodSubsets.biUnion (fun S =>
        (Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS S, ¬ (p ∣ n ∨ p ∣ (H - n)))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoo, hnt1, hnt2⟩
    let S₁ := (Finset.range B).filter (fun j => hit j n)
    let S₂ := (Finset.range B).filter (fun j => hit j (H - n))
    let S := S₁ ∪ S₂
    have hS1_lt : S₁.card < 3 * k := Nat.lt_of_not_ge hnt1
    have hS2_lt : S₂.card < 3 * k := Nat.lt_of_not_ge hnt2
    have hS_lt : S.card < 6 * k := by
      have h1 : S.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      omega
    have hS_sub : S ⊆ Finset.range B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_lt⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hnIoo, ?_⟩
    intro p hp hdiv
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjnotS⟩
    rcases Finset.mem_filter.mp hpj with ⟨hIoc, hpPrime, hndvd⟩
    have hlo : Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) :=
      (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
    have hhi : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    rcases hdiv with hpn | hpHn
    · have : j ∈ S₁ := Finset.mem_filter.mpr ⟨hjB, ⟨p, hpPrime, hndvd, hlo, hhi, hpn⟩⟩
      exact hjnotS (Finset.mem_union_left S₂ this)
    · have : j ∈ S₂ := Finset.mem_filter.mpr ⟨hjB, ⟨p, hpPrime, hndvd, hlo, hhi, hpHn⟩⟩
      exact hjnotS (Finset.mem_union_right S₁ this)
  have hbound_S : ∀ S ∈ goodSubsets,
      (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS S, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) ≤
      C * (H : ℝ) / L ^ (1 - ε / 2) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hS_lt⟩
    exact ChowlaReflectedExceptionalPairsProof.bound_fixed_subset
      ε hε0 hε1 k H hH_ge4 hL100 hu100 hB_ge hexc hpow_err hlin_err hL2_exp
      S (Finset.mem_powerset.mp hSpow) hS_lt
  have hcard_good : (goodSubsets.card : ℝ) ≤ L ^ (ε / 2) := by
    have hc := ChowlaReflectedExceptionalPairsProof.card_subsets_lt B (6 * k)
    have hcR : (goodSubsets.card : ℝ) ≤ (6 * k : ℝ) * ((B : ℝ) + 1) ^ (6 * k) := by
      exact_mod_cast hc
    have hB1 : (B : ℝ) + 1 ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2 := by linarith
    have hpow : ((B : ℝ) + 1) ^ (6 * k) ≤ ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k) :=
      pow_le_pow_left₀ (by positivity) hB1 (6 * k)
    calc
      (goodSubsets.card : ℝ)
          ≤ (6 * k : ℝ) * ((B : ℝ) + 1) ^ (6 * k) := hcR
      _ ≤ (6 * k : ℝ) * ((1 / 2 - ε / 4) * Real.log L / Real.log 2 + 2) ^ (6 * k) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ L ^ (ε / 2) := hsub_cnt
  have hunion_nat : ((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card ≤
      ∑ S ∈ goodSubsets,
        ((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS S, ¬ (p ∣ n ∨ p ∣ (H - n)))).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hunion : (((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card : ℝ) ≤
      ∑ S ∈ goodSubsets,
        (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS S, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) := by
    exact_mod_cast hunion_nat
  have hL_split : L ^ (ε / 2) * (C * (H : ℝ) / L ^ (1 - ε / 2)) = C * (H : ℝ) / L ^ (1 - ε) := by
    have hmul : L ^ (ε / 2) * L ^ (1 - ε) = L ^ (1 - ε / 2) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hp2 : L ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    rw [← hmul]
    field_simp [hp2, (Real.rpow_pos_of_pos hL_pos (ε / 2)).ne']
  calc
    (((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card : ℝ)
        ≤ ∑ S ∈ goodSubsets,
            (((Finset.Ioo 0 H).filter (fun n => ∀ p ∈ PS S, ¬ (p ∣ n ∨ p ∣ (H - n)))).card : ℝ) := hunion
    _ ≤ ∑ _S ∈ goodSubsets, (C * (H : ℝ) / L ^ (1 - ε / 2)) := Finset.sum_le_sum hbound_S
    _ = (goodSubsets.card : ℝ) * (C * (H : ℝ) / L ^ (1 - ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L ^ (ε / 2) * (C * (H : ℝ) / L ^ (1 - ε / 2)) :=
          mul_le_mul_of_nonneg_right hcard_good (by positivity)
    _ = C * (H : ℝ) / L ^ (1 - ε) := hL_split
