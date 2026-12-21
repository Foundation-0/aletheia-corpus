import Mathlib
import New.Main
import Conjectures.Goldbach.MoebiusGoldbachComplement

-- ==================== chowla_core.lean ====================
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators

namespace ChowlaCore

/-! ### Section 1: Elementary harmonic, divisor, and gcd-split bounds -/

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']; ring
      push_cast; linarith
    linarith

lemma sum_inv_sqrt_le (T : ℕ) :
    ∑ m ∈ Icc 1 T, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, sum_insert hnot]
    have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        nlinarith
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

lemma card_primeFactors_le_two_log (H : ℕ) (hH : 4 ≤ H) :
    (H.primeFactors.card : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have h2pow : 2 ^ H.primeFactors.card ≤ H := by
    calc 2 ^ H.primeFactors.card
        = ∏ _p ∈ H.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ H.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ H := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd H)
  have hR : ((2 : ℝ) ^ H.primeFactors.card) ≤ (H : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
  nlinarith

lemma sum_primeFactors_inv_sqrt_le (H : ℕ) (hH : 4 ≤ H) :
    ∑ p ∈ H.primeFactors, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 5 * Real.sqrt (Real.log (H : ℝ)) := by
  set L : ℝ := Real.log (H : ℝ)
  have hL1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (H : ℝ) := by
      have hH4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h4
  have hLpos : 0 < L := by linarith
  set T : ℕ := ⌈L⌉₊
  have hLT : L ≤ (T : ℝ) := Nat.le_ceil L
  have hT_le : (T : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one hLpos.le
    linarith
  rw [← sum_filter_add_sum_filter_not H.primeFactors (fun p => p ≤ T)]
  have hsmall : ∑ p ∈ H.primeFactors.filter (fun p => p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ) ≤
      3 * Real.sqrt L := by
    have hsub : H.primeFactors.filter (fun p => p ≤ T) ⊆ Icc 1 T := fun p hp => by
      rw [mem_filter] at hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
    calc ∑ p ∈ H.primeFactors.filter (fun p => p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ m ∈ Icc 1 T, (1 : ℝ) / Real.sqrt (m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 * Real.sqrt (T : ℝ) := sum_inv_sqrt_le T
      _ ≤ 2 * Real.sqrt (2 * L) := by gcongr
      _ = (2 * Real.sqrt 2) * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 3 * Real.sqrt L := by
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg L]
  have hbig : ∑ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt L := by
    have hpt : ∀ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T),
        (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt L := fun p hp => by
      have hpT : T < p := by have := (mem_filter.mp hp).2; omega
      have hLp : L ≤ (p : ℝ) := hLT.trans (by exact_mod_cast hpT.le)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hLpos) (Real.sqrt_le_sqrt hLp)
    calc ∑ p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ H.primeFactors.filter (fun p => ¬ p ≤ T), ((1 : ℝ) / Real.sqrt L) :=
          sum_le_sum hpt
      _ = ((H.primeFactors.filter (fun p => ¬ p ≤ T)).card : ℝ) * (1 / Real.sqrt L) := by
          simp
      _ ≤ (H.primeFactors.card : ℝ) * (1 / Real.sqrt L) := by
          gcongr; exact filter_subset _ _
      _ ≤ (2 * L) * (1 / Real.sqrt L) := by
          gcongr; exact card_primeFactors_le_two_log H hH
      _ = 2 * Real.sqrt L := by
          have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
          have hspos : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
          field_simp [hspos]; linarith
  linarith

private lemma nat_prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma real_finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hfac := Nat.factorization_prod_pow_eq_self (f := n.factorization)
    (fun p hp => Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hne : (∏ p ∈ n.primeFactors, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Nat.eq_of_factorization_eq hne hn (fun p => by rw [hfac])

lemma squarefree_divisors_eq_image_powerset (H : ℕ) (hH : H ≠ 0) :
    H.divisors.filter Squarefree = H.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
  ext g
  simp only [mem_filter, Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨⟨hgH, _⟩, hsq⟩
    refine ⟨g.primeFactors, fun p hp => ?_, ?_⟩
    · rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, hp.2.1.trans hgH, hH⟩
    · have hg0 : g ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hgH; exact hH hgH
      exact Nat.prod_primeFactors_of_squarefree hsq
  · rintro ⟨s, hs, rfl⟩
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
    have hsq : Squarefree (∏ p ∈ s, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hps : p ∈ s := by
        have hp1 : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_mul_left p p) hdvd
        obtain ⟨q, hqs, hpq⟩ := nat_prime_dvd_finset_prod hp hp1
        rwa [← ((hpr q hqs).dvd_iff_eq hp.ne_one).mp hpq]
      rw [← mul_prod_erase s (fun q => q) hps] at hdvd
      have hdiv2 : p ∣ ∏ q ∈ s.erase p, q :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
      obtain ⟨q, hqe, hpq⟩ := nat_prime_dvd_finset_prod hp hdiv2
      have hqne : q ≠ p := (mem_erase.mp hqe).1
      exact hqne (((hpr q (mem_of_mem_erase hqe)).dvd_iff_eq hp.ne_one).mp hpq)
    have hdvdH : (∏ p ∈ s, p) ∣ H :=
      dvd_trans (Finset.prod_dvd_prod_of_subset s H.primeFactors (fun p => p) hs)
        (Nat.prod_primeFactors_dvd H)
    exact ⟨⟨hdvdH, hH⟩, hsq⟩

lemma injOn_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have h1 : s₁ ⊆ P := mem_powerset.mp (Finset.mem_coe.mp hs₁)
  have h2 : s₂ ⊆ P := mem_powerset.mp (Finset.mem_coe.mp hs₂)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hpr : p.Prime := hP p (h1 hp)
    have hdvd : p ∣ ∏ q ∈ s₂, q := by
      have hdv1 : p ∣ ∏ q ∈ s₁, q := Finset.dvd_prod_of_mem (fun q => q) hp
      rwa [heq] at hdv1
    obtain ⟨q, hqs₂, hpq⟩ := nat_prime_dvd_finset_prod hpr hdvd
    rwa [← ((hP q (h2 hqs₂)).dvd_iff_eq hpr.ne_one).mp hpq]
  · intro hp
    have hpr : p.Prime := hP p (h2 hp)
    have hdvd : p ∣ ∏ q ∈ s₁, q := by
      have hdv2 : p ∣ ∏ q ∈ s₂, q := Finset.dvd_prod_of_mem (fun q => q) hp
      rwa [← heq] at hdv2
    obtain ⟨q, hqs₁, hpq⟩ := nat_prime_dvd_finset_prod hpr hdvd
    rwa [← ((hP q (h1 hqs₁)).dvd_iff_eq hpr.ne_one).mp hpq]

lemma sum_squarefree_divisors_inv_sqrt_le (H : ℕ) (hH : 4 ≤ H) :
    ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / Real.sqrt (g : ℝ) ≤
      Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) := by
  rw [squarefree_divisors_eq_image_powerset H (by omega),
    sum_image (injOn_prod_primes H.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hprod : ∑ s ∈ H.primeFactors.powerset, (1 : ℝ) / Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) =
      ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / Real.sqrt (p : ℝ)) := by
    rw [Finset.prod_one_add]
    refine sum_congr rfl fun s _ => ?_
    rw [Nat.cast_prod, Real.sqrt_prod _ fun p _ => Nat.cast_nonneg p, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ => (one_div _).symm
  rw [hprod]
  calc ∏ p ∈ H.primeFactors, (1 + (1 : ℝ) / Real.sqrt (p : ℝ))
      ≤ ∏ p ∈ H.primeFactors, Real.exp ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        real_prod_le_prod (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp ((1 : ℝ) / Real.sqrt (p : ℝ))]
    _ = Real.exp (∑ p ∈ H.primeFactors, (1 : ℝ) / Real.sqrt (p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) :=
        Real.exp_le_exp.mpr (sum_primeFactors_inv_sqrt_le H hH)

lemma sum_gcd_tail_bound (H G₀ : ℕ) (hH : 4 ≤ H) (hG₀ : 1 ≤ G₀) :
    ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), ((H / g : ℕ) : ℝ) ≤
      ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) := by
  have hGpos : (0 : ℝ) < Real.sqrt (G₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG₀)
  calc ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), ((H / g : ℕ) : ℝ)
      ≤ ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g),
          ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)) := by
        refine sum_le_sum fun g hg => ?_
        have hgt : G₀ < g := (mem_filter.mp hg).2.2
        have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv : ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ hgpos]
          exact_mod_cast Nat.div_mul_le_self H g
        have hsq : Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
          calc Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ)
              ≤ Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hgt.le))
                  (Real.sqrt_nonneg _)
            _ = (g : ℝ) := Real.mul_self_sqrt hgpos.le
        calc ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) := hdiv
          _ ≤ (H : ℝ) / (Real.sqrt (G₀ : ℝ) * Real.sqrt (g : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg H)
                (mul_pos hGpos (Real.sqrt_pos.mpr hgpos)) hsq
          _ = ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)) := by ring
    _ = ((H : ℝ) / Real.sqrt (G₀ : ℝ)) *
          ∑ g ∈ H.divisors.filter (fun g => Squarefree g ∧ G₀ < g), (1 : ℝ) / Real.sqrt (g : ℝ) := by
        rw [← mul_sum]
    _ ≤ ((H : ℝ) / Real.sqrt (G₀ : ℝ)) *
          ∑ g ∈ H.divisors.filter Squarefree, (1 : ℝ) / Real.sqrt (g : ℝ) := by
        gcongr
        exact fun h => h.1
    _ ≤ ((H : ℝ) / Real.sqrt (G₀ : ℝ)) * Real.exp (5 * Real.sqrt (Real.log (H : ℝ))) := by
        gcongr; exact sum_squarefree_divisors_inv_sqrt_le H hH

lemma gcd_split_moebius_sum (H : ℕ) (hH : 1 ≤ H)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP_inv : ∀ g, g ∣ H → ∀ v, P (g * v) ↔ P v)
    (hQ_inv : ∀ g, g ∣ H → ∀ v, Q (g * v) ↔ Q v) :
    ∑ n ∈ (Ioo 0 H).filter (fun n => P (H - n) ∧ Q n),
        (moebius n : ℝ) * (moebius (H - n) : ℝ) =
      ∑ g ∈ H.divisors.filter Squarefree,
        ∑ n' ∈ (Ioo 0 (H / g)).filter (fun n' =>
            n'.Coprime H ∧ (H / g - n').Coprime g ∧ P (H / g - n') ∧ Q n'),
          (moebius n' : ℝ) * (moebius (H / g - n') : ℝ) := by
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Ioo 0 H).filter (fun n => P (H - n) ∧ Q n))
    (t := H.divisors) (g := fun n => Nat.gcd n H)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n H, by omega⟩)
    (fun n => (moebius n : ℝ) * (moebius (H - n) : ℝ))).symm
  rw [hfib]
  have hdrop : ∑ g ∈ H.divisors,
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) =
      ∑ g ∈ H.divisors.filter Squarefree,
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not H.divisors Squarefree]
    have hzero : ∑ g ∈ H.divisors.filter (fun g => ¬ Squarefree g),
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) = 0 := by
      refine sum_eq_zero fun g hg => sum_eq_zero fun n hn => ?_
      have hnsq : ¬ Squarefree g := (mem_filter.mp hg).2
      have hgdvd : g ∣ n := (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n H
      have hnsqn : ¬ Squarefree n := fun hsqn => hnsq (hsqn.squarefree_of_dvd hgdvd)
      rw [moebius_eq_zero_of_not_squarefree hnsqn]; simp
    rw [hzero, add_zero]
  rw [hdrop]
  refine sum_congr rfl fun g hg => ?_
  have hgH : g ∣ H := (Nat.mem_divisors.mp (mem_filter.mp hg).1).1
  have hsqg : Squarefree g := (mem_filter.mp hg).2
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgH hH
  have hHg : g * (H / g) = H := Nat.mul_div_cancel' hgH
  have hμg_sq : (moebius g : ℝ) * (moebius g : ℝ) = 1 := by
    have habs : |(moebius g : ℤ)| = 1 := by
      rw [moebius_apply_of_squarefree hsqg]
      simp [abs_pow]
    have hsq : (moebius g : ℤ) * (moebius g : ℤ) = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h | h <;> simp [h]
    exact_mod_cast hsq
  have hfilter_zero :
      ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) =
      ∑ n ∈ (((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g)).filter
          (fun n => (n / g).Coprime g ∧ ((H - n) / g).Coprime g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not _ (fun n => (n / g).Coprime g ∧ ((H - n) / g).Coprime g)]
    have hz : ∑ n ∈ (((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g)).filter
        (fun n => ¬ ((n / g).Coprime g ∧ ((H - n) / g).Coprime g)),
        (moebius n : ℝ) * (moebius (H - n) : ℝ) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hgcd : Nat.gcd n H = g := (mem_filter.mp (mem_filter.mp hn).1).2
      have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
      have hgn' : g ∣ H - n := Nat.dvd_sub hgH hgn
      have hnot := (mem_filter.mp hn).2
      rw [not_and_or] at hnot
      rcases hnot with hnc | hnc
      · have hnsq : ¬ Squarefree n := fun hsq => by
          rw [← Nat.mul_div_cancel' hgn] at hsq
          exact hnc (Nat.coprime_comm.mp (Nat.coprime_of_squarefree_mul hsq))
        rw [moebius_eq_zero_of_not_squarefree hnsq]; simp
      · have hnsq : ¬ Squarefree (H - n) := fun hsq => by
          rw [← Nat.mul_div_cancel' hgn'] at hsq
          exact hnc (Nat.coprime_comm.mp (Nat.coprime_of_squarefree_mul hsq))
        rw [moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hz, add_zero]
  rw [hfilter_zero]
  refine Finset.sum_nbij' (fun n => n / g) (fun n' => g * n') ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn1, hnc1, hnc2⟩
    rcases mem_filter.mp hn1 with ⟨hn2, hgcd⟩
    rcases mem_filter.mp hn2 with ⟨hnI, hP, hQ⟩
    rw [mem_Ioo] at hnI
    have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
    have hgn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub_eq : g * (H / g - n / g) = H - n := by rw [Nat.mul_sub, hHg, hgn_eq]
    have hsub_div : (H - n) / g = H / g - n / g := by
      rw [← hsub_eq, Nat.mul_div_cancel_left _ hgpos]
    have hcopH' : (n / g).Coprime (H / g) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : g * Nat.gcd (n / g) (H / g) = g := by
        rw [← Nat.gcd_mul_left, hgn_eq, hHg, hgcd]
      exact Nat.eq_of_mul_eq_mul_left hgpos (by simpa using h1)
    have hcopH : (n / g).Coprime H := by
      rw [← hHg]; exact hnc1.mul_right hcopH'
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, hcopH, hsub_div ▸ hnc2,
      (hP_inv g hgH _).mp (hsub_eq.symm ▸ hP), (hQ_inv g hgH _).mp (hgn_eq.symm ▸ hQ)⟩
    · exact Nat.div_pos (Nat.le_of_dvd hnI.1 hgn) hgpos
    · by_contra hge; push Not at hge
      have := Nat.mul_le_mul_left g hge
      rw [hHg, hgn_eq] at this; omega
  · intro n' hn'
    rcases mem_filter.mp hn' with ⟨hn'I, hcopH, hcopsub, hP, hQ⟩
    rw [mem_Ioo] at hn'I
    have hcop_g : n'.Coprime g := hcopH.coprime_dvd_right hgH
    have hcop_H' : n'.Coprime (H / g) := hcopH.coprime_dvd_right (Nat.div_dvd_of_dvd hgH)
    have hsub_eq : H - g * n' = g * (H / g - n') := by rw [Nat.mul_sub, hHg]
    have hgcd : Nat.gcd (g * n') H = g := by
      rw [← hHg, Nat.gcd_mul_left, hcop_H'.gcd_eq_one, mul_one]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, ?_, ?_⟩, hgcd⟩, ?_, ?_⟩
    · exact Nat.mul_pos hgpos hn'I.1
    · calc g * n' < g * (H / g) := Nat.mul_lt_mul_of_pos_left hn'I.2 hgpos
        _ = H := hHg
    · rw [hsub_eq]; exact (hP_inv g hgH _).mpr hP
    · exact (hQ_inv g hgH _).mpr hQ
    · rwa [Nat.mul_div_cancel_left _ hgpos]
    · rw [hsub_eq, Nat.mul_div_cancel_left _ hgpos]; exact hcopsub
  · intro n hn
    have hgcd : Nat.gcd n H = g := (mem_filter.mp (mem_filter.mp hn).1).2
    exact Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left n H)
  · intro n' _; exact Nat.mul_div_cancel_left _ hgpos
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn1, hnc1, hnc2⟩
    have hgcd : Nat.gcd n H = g := (mem_filter.mp hn1).2
    have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
    have hgn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub_eq : g * (H / g - n / g) = H - n := by rw [Nat.mul_sub, hHg, hgn_eq]
    have hsub_div : (H - n) / g = H / g - n / g := by
      rw [← hsub_eq, Nat.mul_div_cancel_left _ hgpos]
    have hcop2 : (H / g - n / g).Coprime g := hsub_div ▸ hnc2
    have hμn : moebius n = moebius g * moebius (n / g) := by
      conv_lhs => rw [← hgn_eq]
      exact isMultiplicative_moebius.map_mul_of_coprime hnc1.symm
    have hμsub : moebius (H - n) = moebius g * moebius (H / g - n / g) := by
      conv_lhs => rw [← hsub_eq]
      exact isMultiplicative_moebius.map_mul_of_coprime hcop2.symm
    rw [hμn, hμsub]
    push_cast
    calc ((moebius g : ℝ) * (moebius (n / g) : ℝ)) *
          ((moebius g : ℝ) * (moebius (H / g - n / g) : ℝ))
        = ((moebius g : ℝ) * (moebius g : ℝ)) *
          ((moebius (n / g) : ℝ) * (moebius (H / g - n / g) : ℝ)) := by ring
      _ = (moebius (n / g) : ℝ) * (moebius (H / g - n / g) : ℝ) := by rw [hμg_sq, one_mul]

/-! ### Section 2: Smooth-rough factorization and Rankin smooth tail -/

def isSmooth (z n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ≤ z

def isRough (z n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, z < p

instance (z : ℕ) : DecidablePred (isSmooth z) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (z : ℕ) : DecidablePred (isRough z) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def smoothPart (z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ z), p ^ (n.factorization p)

def roughPart (z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ z), p ^ (n.factorization p)

lemma smoothPart_mul_roughPart (z n : ℕ) (hn : 1 ≤ n) :
    smoothPart z n * roughPart z n = n := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact prod_primeFactors_pow_eq_self (by omega)

lemma smoothPart_isSmooth (z n : ℕ) : isSmooth z (smoothPart z n) := by
  refine ⟨?_, ?_⟩
  · unfold smoothPart
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod hpr hdvd
    have hqpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hqp : p ∣ q := hpr.dvd_of_dvd_pow hpq
    rw [← ((hqpr.dvd_iff_eq hpr.ne_one).mp hqp)]
    exact (mem_filter.mp hq).2

lemma roughPart_isRough (z n : ℕ) : isRough z (roughPart z n) := by
  refine ⟨?_, ?_⟩
  · unfold roughPart
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod hpr hdvd
    have hqpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hqp : p ∣ q := hpr.dvd_of_dvd_pow hpq
    rw [← ((hqpr.dvd_iff_eq hpr.ne_one).mp hqp)]
    have := (mem_filter.mp hq).2
    omega

lemma coprime_of_isSmooth_isRough {z s r : ℕ} (hs : isSmooth z s) (hr : isRough z r) :
    s.Coprime r := by
  refine Nat.coprime_of_dvd fun p hp hps hpr => ?_
  have hs0 : s ≠ 0 := by have := hs.1; omega
  have hr0 : r ≠ 0 := by have := hr.1; omega
  have h1 := hs.2 p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs0⟩)
  have h2 := hr.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0⟩)
  omega

lemma smoothPart_roughPart_unique {z s r : ℕ} (hs : isSmooth z s) (hr : isRough z r) :
    smoothPart z (s * r) = s ∧ roughPart z (s * r) = r := by
  have hcop := coprime_of_isSmooth_isRough hs hr
  have hs0 : s ≠ 0 := by have := hs.1; omega
  have hr0 : r ≠ 0 := by have := hr.1; omega
  have hpf : (s * r).primeFactors = s.primeFactors ∪ r.primeFactors :=
    Nat.primeFactors_mul hs0 hr0
  have hfac : (s * r).factorization = s.factorization + r.factorization :=
    Nat.factorization_mul hs0 hr0
  have h1 : smoothPart z (s * r) = s := by
    unfold smoothPart
    have hf : (s * r).primeFactors.filter (fun p => p ≤ z) = s.primeFactors := by
      ext p; simp only [mem_filter, hpf, mem_union]
      constructor
      · rintro ⟨hp | hp, hle⟩
        · exact hp
        · have := hr.2 p hp; omega
      · intro hp; exact ⟨Or.inl hp, hs.2 p hp⟩
    rw [hf]
    have hcongr : ∀ p ∈ s.primeFactors,
        p ^ (s * r).factorization p = p ^ s.factorization p := fun p hp => by
      rw [hfac, Finsupp.add_apply]
      have h0 : r.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h1' := hs.2 p hp
        have h2' := hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hr0⟩)
        omega
      rw [h0, add_zero]
    rw [prod_congr rfl hcongr]
    exact prod_primeFactors_pow_eq_self hs0
  have h2 : roughPart z (s * r) = r := by
    have hmul := smoothPart_mul_roughPart z (s * r) (Nat.mul_pos hs.1 hr.1)
    rw [h1] at hmul
    exact Nat.eq_of_mul_eq_mul_left hs.1 hmul
  exact ⟨h1, h2⟩

private lemma smooth_rpow_sum_le_euler (z X : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∑ s ∈ (Icc 1 X).filter (isSmooth z), ((s : ℝ) ^ (-σ)) ≤
      ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  let P : Finset ℕ := (Icc 1 z).filter Nat.Prime
  let K : ℕ := X + 1
  have hgeom : ∀ p ∈ P, ∑ e : Fin K, ((p : ℝ) ^ (-σ)) ^ (e : ℕ) ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    intro p hp
    rw [Fin.sum_univ_eq_sum_range (fun e => ((p : ℝ) ^ (-σ)) ^ e)]
    have hpr : p.Prime := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hr_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have hr_lt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    rw [geom_sum_eq hr_lt.ne]
    have h1 : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    have h2 : 1 - ((p : ℝ) ^ (-σ)) ^ K ≤ 1 := by linarith [pow_nonneg hr_nn K]
    rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1, inv_mul_cancel₀ h1.ne']
    exact h2
  have hprod_ge : ∑ f : P → Fin K,
        ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (f p : ℕ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [← Fintype.prod_sum (fun (p : P) (e : Fin K) => ((p.1 : ℝ) ^ (-σ)) ^ (e : ℕ)),
      ← Finset.prod_coe_sort P (fun p => (1 - (p : ℝ) ^ (-σ))⁻¹)]
    refine real_prod_le_prod (fun p _ => sum_nonneg fun _ _ => by positivity) fun p _ => hgeom p.1 p.2
  refine le_trans ?_ hprod_ge
  let φ : ℕ → (P → Fin K) := fun s p =>
    ⟨min (s.factorization p.1) X, by omega⟩
  have hlt_K : ∀ s ∈ (Icc 1 X).filter (isSmooth z), ∀ p : P, s.factorization p.1 ≤ X := by
    intro s hs p
    rcases mem_filter.mp hs with ⟨hsI, hsSm⟩
    have hsX : s ≤ X := (mem_Icc.mp hsI).2
    have hpow : p.1 ^ s.factorization p.1 ≤ s :=
      Nat.le_of_dvd hsSm.1 (Nat.ordProj_dvd s p.1)
    have hpr : p.1.Prime := (mem_filter.mp p.2).2
    have hlt : s.factorization p.1 < p.1 ^ s.factorization p.1 := Nat.lt_pow_self hpr.one_lt
    omega
  have hinj : Set.InjOn φ ((Icc 1 X).filter (isSmooth z) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs1' := Finset.mem_coe.mp hs₁
    have hs2' := Finset.mem_coe.mp hs₂
    have h1 := (mem_filter.mp hs1').2
    have h2 := (mem_filter.mp hs2').2
    have hfac : s₁.factorization = s₂.factorization := by
      ext q
      by_cases hq : q ∈ P
      · have hqeq := congrArg Fin.val (congrFun heq ⟨q, hq⟩)
        dsimp [φ] at hqeq
        rw [min_eq_left (hlt_K s₁ hs1' ⟨q, hq⟩), min_eq_left (hlt_K s₂ hs2' ⟨q, hq⟩)] at hqeq
        exact hqeq
      · have hz1 : s₁.factorization q = 0 := by
          by_contra hne
          have hmem : q ∈ s₁.primeFactors := Nat.support_factorization s₁ ▸ Finsupp.mem_support_iff.mpr hne
          exact hq (mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le, h1.2 q hmem⟩,
            Nat.prime_of_mem_primeFactors hmem⟩)
        have hz2 : s₂.factorization q = 0 := by
          by_contra hne
          have hmem : q ∈ s₂.primeFactors := Nat.support_factorization s₂ ▸ Finsupp.mem_support_iff.mpr hne
          exact hq (mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_le, h2.2 q hmem⟩,
            Nat.prime_of_mem_primeFactors hmem⟩)
        rw [hz1, hz2]
    exact Nat.eq_of_factorization_eq (by have := h1.1; omega) (by have := h2.1; omega) (fun q => by rw [hfac])
  have hval : ∀ s ∈ (Icc 1 X).filter (isSmooth z),
      (s : ℝ) ^ (-σ) = ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (φ s p : ℕ) := by
    intro s hs
    have hsSm := (mem_filter.mp hs).2
    have hs0 : s ≠ 0 := by have := hsSm.1; omega
    have hsub : s.primeFactors ⊆ P := fun q hq =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_le, hsSm.2 q hq⟩,
        Nat.prime_of_mem_primeFactors hq⟩
    have hprod_s : s = ∏ p : P, p.1 ^ s.factorization p.1 := by
      rw [Finset.prod_coe_sort P (fun p => p ^ s.factorization p)]
      have hfac_eq := prod_primeFactors_pow_eq_self hs0
      conv_lhs => rw [← hfac_eq]
      refine Finset.prod_subset hsub fun q _ hqnot => ?_
      have h0 : s.factorization q = 0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization s ▸ hqnot)
      simp [h0]
    conv_lhs => rw [hprod_s]
    rw [Nat.cast_prod, real_finset_prod_rpow _ _ _ fun p _ => by positivity]
    refine prod_congr rfl fun p _ => ?_
    have hφp : (φ s p : ℕ) = s.factorization p.1 := min_eq_left (hlt_K s hs p)
    rw [hφp, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  rw [sum_congr rfl hval]
  let g : (P → Fin K) → ℝ := fun f => ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (f p : ℕ)
  change ∑ s ∈ (Icc 1 X).filter (isSmooth z), g (φ s) ≤ ∑ f : P → Fin K, g f
  rw [← Finset.sum_image (f := g) hinj]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    prod_nonneg fun _ _ => by positivity

lemma smooth_tail_rankin (z S₀ X : ℕ) (hz : 8 ≤ z) (hS₀ : 1 ≤ S₀) :
    ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s), (1 : ℝ) / (s : ℝ) ≤
      (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogz_ge2 : 2 ≤ Real.log (z : ℝ) := by
    have h8 : Real.exp 2 ≤ (z : ℝ) := by
      have hz8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 : ℝ)]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 2) h8
  set δ : ℝ := 1 / (2 * Real.log (z : ℝ))
  set σ : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hSpos : (0 : ℝ) < (S₀ : ℝ) := Nat.cast_pos.mpr hS₀
  have hrankin :
      ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s), (1 : ℝ) / (s : ℝ) ≤
        (S₀ : ℝ) ^ (-δ) * ∑ s ∈ (Icc 1 X).filter (isSmooth z), (s : ℝ) ^ (-σ) := by
    rw [mul_sum]
    calc ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s), (1 : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s),
            (S₀ : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
          refine sum_le_sum fun s hs => ?_
          have hSs : (S₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (mem_filter.mp hs).2.1
          have hspos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hSpos hSs
          have h1 : (s : ℝ) ^ (-δ) ≤ (S₀ : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos hSpos hSs (by linarith)
          have h2 : (1 : ℝ) / (s : ℝ) = (s : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
            rw [← Real.rpow_add hspos, show -δ + -σ = (-1 : ℝ) by dsimp [σ]; ring,
              Real.rpow_neg_one, one_div]
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hspos.le _)
      _ ≤ ∑ s ∈ (Icc 1 X).filter (isSmooth z), (S₀ : ℝ) ^ (-δ) * (s : ℝ) ^ (-σ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro s hs; rw [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.2⟩
  refine hrankin.trans ?_
  gcongr
  refine (smooth_rpow_sum_le_euler z X σ hσ_pos).trans ?_
  have heuler : ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (6 * ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine real_prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)))
    · have hpr : p.Prime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpz : (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hx_le : (p : ℝ) ^ (-σ) ≤ 2 / 3 := by
        have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
          calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
          have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
          nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 2 / 3),
            sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) ^ 2 - (2 / 3 : ℝ) ^ 2)]
        exact h1.trans h2
      have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (3 * (p : ℝ) ^ (-σ)) := by
        set x : ℝ := (p : ℝ) ^ (-σ)
        have hx_nn : 0 ≤ x := by positivity
        have h1mx : 0 < 1 - x := by linarith
        rw [inv_le_iff_one_le_mul₀' h1mx]
        have hexp : 1 + 3 * x ≤ Real.exp (3 * x) := by linarith [Real.add_one_le_exp (3 * x)]
        nlinarith [hx_nn, hx_le]
      have hpδ : (p : ℝ) ^ δ ≤ 2 := by
        calc (p : ℝ) ^ δ ≤ (z : ℝ) ^ δ := Real.rpow_le_rpow hp_pos.le hpz hδ_pos.le
          _ = Real.exp (Real.log (z : ℝ) * δ) := by rw [Real.rpow_def_of_pos hz_pos]
          _ = Real.exp (1 / 2 : ℝ) := by
              congr 1; dsimp [δ]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
          _ ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
                rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
                linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3x : 3 * (p : ℝ) ^ (-σ) ≤ 6 * (1 / (p : ℝ)) := by
        have hrew : (p : ℝ) ^ (-σ) = (p : ℝ) ^ δ * (1 / (p : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          congr 1; dsimp [σ]; ring
        rw [hrew]; nlinarith [one_div_nonneg.mpr hp_pos.le]
      exact hinv_le.trans (Real.exp_le_exp.mpr h3x)
  refine heuler.trans (Real.exp_le_exp.mpr ?_)
  have hsub : (Icc 1 z).filter Nat.Prime ⊆ Icc 1 z := filter_subset _ _
  have hharm := harmonic_sum_le z (by omega)
  have hsum_le : ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  linarith

lemma card_large_smoothPart_le (z S₀ X : ℕ) (hz : 8 ≤ z) (hS₀ : 1 ≤ S₀) :
    (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).card : ℝ) ≤
      (X : ℝ) * (S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) * Real.exp (6 + 6 * Real.log (z : ℝ)) := by
  let Sset := (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s)
  have hfib : (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).card : ℝ) =
      ∑ s ∈ Sset, ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
        (fun n => smoothPart z n = s)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (s := (Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n))
      (t := Sset) (g := smoothPart z)]
    · refine sum_congr rfl fun s _ => by simp
    · intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hS⟩
      have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
      have hsm := smoothPart_isSmooth z n
      have hle : smoothPart z n ≤ n := by
        have hmul := smoothPart_mul_roughPart z n hn1
        have hr1 := (roughPart_isRough z n).1
        nlinarith
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hsm.1, hle.trans (mem_Icc.mp hnI).2⟩, hS, hsm⟩
  rw [hfib]
  calc ∑ s ∈ Sset, ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
          (fun n => smoothPart z n = s)).card : ℝ)
      ≤ ∑ s ∈ Sset, ((X : ℝ) / (s : ℝ)) := by
        refine sum_le_sum fun s hs => ?_
        have hs1 : 1 ≤ s := (mem_Icc.mp (mem_filter.mp hs).1).1
        have hcard : (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
            (fun n => smoothPart z n = s)).card ≤ X / s := by
          have hinj : Set.InjOn (fun n => n / s)
              ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
                (fun n => smoothPart z n = s)) : Set ℕ) := by
            intro n₁ h₁ n₂ h₂ heq
            have h1 := mem_filter.mp (Finset.mem_coe.mp h₁)
            have h2 := mem_filter.mp (Finset.mem_coe.mp h₂)
            have hd1 : s ∣ n₁ := ⟨roughPart z n₁,
              by rw [← h1.2, smoothPart_mul_roughPart z n₁ (mem_Icc.mp (mem_filter.mp h1.1).1).1]⟩
            have hd2 : s ∣ n₂ := ⟨roughPart z n₂,
              by rw [← h2.2, smoothPart_mul_roughPart z n₂ (mem_Icc.mp (mem_filter.mp h2.1).1).1]⟩
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          have hmaps : Set.MapsTo (fun n => n / s)
              ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
                (fun n => smoothPart z n = s)) : Set ℕ) (Icc 1 (X / s) : Set ℕ) := by
            intro n hn
            have h1 := mem_filter.mp (Finset.mem_coe.mp hn)
            have hnI := mem_Icc.mp (mem_filter.mp h1.1).1
            have hd : s ∣ n := ⟨roughPart z n,
              by rw [← h1.2, smoothPart_mul_roughPart z n hnI.1]⟩
            exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hd) hs1,
              Nat.div_le_div_right hnI.2⟩)
          simpa using Finset.card_le_card_of_injOn _ hmaps hinj
        have hdiv : ((X / s : ℕ) : ℝ) ≤ (X : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hs1)]
          exact_mod_cast Nat.div_mul_le_self X s
        exact (Nat.cast_le.mpr hcard).trans hdiv
    _ = (X : ℝ) * ∑ s ∈ Sset, (1 : ℝ) / (s : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
    _ ≤ (X : ℝ) * ((S₀ : ℝ) ^ (-(1 / (2 * Real.log (z : ℝ)))) *
          Real.exp (6 + 6 * Real.log (z : ℝ))) :=
        mul_le_mul_of_nonneg_left (smooth_tail_rankin z S₀ X hz hS₀) (Nat.cast_nonneg X)
    _ = _ := by ring

/-! ### Section 3: Exact 3-line Vaughan identity on rough integers -/

lemma vaughan_exact_on_gt (W r : ℕ) (hr : W < r) :
    (moebius r : ℝ) =
      -(∑ d₁ ∈ r.divisors, ∑ d₂ ∈ (r / d₁).divisors,
          if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) +
      ∑ c ∈ r.divisors,
        if W < c ∧ W < r / c then
          ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0) *
            (moebius (r / c) : ℝ)
        else 0 := by
  have hr1 : 1 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  let f : ℕ → ℝ := fun n => if n ≤ W then (moebius n : ℝ) else 0
  let g : ℕ → ℝ := fun n => if W < n then (moebius n : ℝ) else 0
  have hfg : ∀ n, f n + g n = (moebius n : ℝ) := fun n => by
    dsimp [f, g]
    by_cases h : n ≤ W
    · simp [h, show ¬ W < n by omega]
    · simp [h, show W < n by omega]
  have hμ_inv : ∀ k : ℕ, 1 ≤ k → ∑ d ∈ k.divisors, (moebius d : ℝ) = if k = 1 then 1 else 0 := by
    intro k hk
    have hZ : ∑ d ∈ k.divisors, (moebius d : ℤ) = if k = 1 then 1 else 0 := by
      have := @ArithmeticFunction.coe_mul_zeta_apply ℤ _ moebius k
      rw [ArithmeticFunction.moebius_mul_coe_zeta] at this
      simpa [ArithmeticFunction.one_apply, ArithmeticFunction.zeta_apply, show k ≠ 0 by omega] using this.symm
    exact_mod_cast hZ
  have hstep1 : ∀ c ∈ r.divisors,
      (if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d =
        ∑ d ∈ c.divisors, g d := by
    intro c hc
    have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc).1 hr1
    have hsum : ∑ d ∈ c.divisors, f d + ∑ d ∈ c.divisors, g d =
        if c = 1 then (1 : ℝ) else 0 := by
      rw [← sum_add_distrib, sum_congr rfl (fun d _ => hfg d), hμ_inv c hc1]
    linarith
  have hzero_le : ∀ c ∈ r.divisors, c ≤ W →
      (if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d = 0 := by
    intro c hc hcW
    rw [hstep1 c hc]
    refine sum_eq_zero fun d hd => ?_
    have hdc : d ≤ c := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc).1 hr1)
      (Nat.mem_divisors.mp hd).1
    dsimp [g]; rw [ite_eq_right_iff.mpr (fun h => by omega)]
  have hS2 : ∑ c ∈ r.divisors,
        (if W < c ∧ W < r / c then
          ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d) * (moebius (r / c) : ℝ)
        else 0) =
      ∑ c ∈ r.divisors,
        ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d) * g (r / c) := by
    refine sum_congr rfl fun c hc => ?_
    by_cases h1 : W < c
    · by_cases h2 : W < r / c
      · simp [g, h1, h2]
      · simp [g, h1, h2]
    · simp only [h1, false_and, ↓reduceIte, hzero_le c hc (by omega), zero_mul]
  rw [hS2]
  have hfg_sum : ∑ c ∈ r.divisors,
        ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d) * g (r / c) =
      g r - ∑ d₁ ∈ r.divisors, f d₁ * ∑ m ∈ (r / d₁).divisors, g m := by
    have hsplit : ∑ c ∈ r.divisors,
          ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, f d) * g (r / c) =
        (∑ c ∈ r.divisors, (if c = 1 then (1 : ℝ) else 0) * g (r / c)) -
        (∑ c ∈ r.divisors, (∑ d ∈ c.divisors, f d) * g (r / c)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun c _ => by ring
    rw [hsplit]
    have hfirst : ∑ c ∈ r.divisors, (if c = 1 then (1 : ℝ) else 0) * g (r / c) = g r := by
      rw [sum_eq_single 1]
      · simp
      · intro c _ hc; simp [hc]
      · intro hnot; exact absurd (Nat.one_mem_divisors.mpr hr0) hnot
    have hsec : ∑ c ∈ r.divisors, (∑ d ∈ c.divisors, f d) * g (r / c) =
        ∑ d₁ ∈ r.divisors, f d₁ * ∑ m ∈ (r / d₁).divisors, g m := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_sigma', sum_sigma']
      refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, r / p.1⟩)
        (fun q : Σ _ : ℕ, ℕ => ⟨r / q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨c, d⟩ hcd
        rw [mem_sigma] at hcd ⊢
        rcases Nat.mem_divisors.mp hcd.1 with ⟨hcr, _⟩
        rcases Nat.mem_divisors.mp hcd.2 with ⟨hdc, hc0⟩
        have hdr : d ∣ r := hdc.trans hcr
        have hrc_dvd : r / c ∣ r / d := by
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdr hr1
          have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcr hr1
          obtain ⟨a, ha⟩ := hcr
          obtain ⟨b, hb⟩ := hdc
          refine ⟨b, ?_⟩
          have h1 : r / c = a := by rw [ha, Nat.mul_div_cancel_left _ hcpos]
          have h2 : r / d = b * a := by
            have : r = d * (b * a) := by rw [ha, hb]; ring
            rw [this, Nat.mul_div_cancel_left _ hdpos]
          rw [h1, h2]; ring
        exact ⟨Nat.mem_divisors.mpr ⟨hdr, hr0⟩,
          Nat.mem_divisors.mpr ⟨hrc_dvd, (Nat.div_pos (Nat.le_of_dvd hr1 hdr)
            (Nat.pos_of_dvd_of_pos hdr hr1)).ne'⟩⟩
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm ⊢
        rcases Nat.mem_divisors.mp hdm.1 with ⟨hdr, _⟩
        rcases Nat.mem_divisors.mp hdm.2 with ⟨hm, _⟩
        have hmr : m ∣ r := hm.trans (Nat.div_dvd_of_dvd hdr)
        have hrm_dvd : d ∣ r / m := by
          have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmr hr1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdr hr1
          obtain ⟨a, ha⟩ := hdr
          obtain ⟨b, hb⟩ := hm
          refine ⟨b, ?_⟩
          have h1 : r / d = a := by rw [ha, Nat.mul_div_cancel_left _ hdpos]
          rw [h1] at hb
          have h2 : r = m * (d * b) := by rw [ha, hb]; ring
          rw [h2, Nat.mul_div_cancel_left _ hmpos]
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmr, hr0⟩,
          Nat.mem_divisors.mpr ⟨hrm_dvd, (Nat.div_pos (Nat.le_of_dvd hr1 hmr)
            (Nat.pos_of_dvd_of_pos hmr hr1)).ne'⟩⟩
      · rintro ⟨c, d⟩ hcd
        rw [mem_sigma] at hcd
        have hcr := (Nat.mem_divisors.mp hcd.1).1
        have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcr hr1
        have hdiv : r / (r / c) = c := Nat.div_div_self hcr hr0
        exact Sigma.ext hdiv (heq_of_eq rfl)
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm
        have hdr := (Nat.mem_divisors.mp hdm.1).1
        have hm := (Nat.mem_divisors.mp hdm.2).1
        have hmr : m ∣ r := hm.trans (Nat.div_dvd_of_dvd hdr)
        have hdiv : r / (r / m) = m := Nat.div_div_self hmr hr0
        exact Sigma.ext rfl (heq_of_eq hdiv)
      · rintro ⟨c, d⟩ _; rfl
    rw [hfirst, hsec]
  rw [hfg_sum]
  have hinner : ∀ d₁ ∈ r.divisors,
      ∑ m ∈ (r / d₁).divisors, g m =
        (if r / d₁ = 1 then (1 : ℝ) else 0) - ∑ d₂ ∈ (r / d₁).divisors, f d₂ := by
    intro d₁ hd₁
    have hd1r := (Nat.mem_divisors.mp hd₁).1
    have hq1 : 1 ≤ r / d₁ := Nat.div_pos (Nat.le_of_dvd hr1 hd1r) (Nat.pos_of_dvd_of_pos hd1r hr1)
    have hsum : ∑ m ∈ (r / d₁).divisors, f m + ∑ m ∈ (r / d₁).divisors, g m =
        if r / d₁ = 1 then (1 : ℝ) else 0 := by
      rw [← sum_add_distrib, sum_congr rfl (fun m _ => hfg m), hμ_inv (r / d₁) hq1]
    linarith
  have hsub2 : ∑ d₁ ∈ r.divisors, f d₁ * ∑ m ∈ (r / d₁).divisors, g m =
      f r - ∑ d₁ ∈ r.divisors, ∑ d₂ ∈ (r / d₁).divisors, f d₁ * f d₂ := by
    rw [sum_congr rfl fun d₁ hd₁ => by rw [hinner d₁ hd₁, mul_sub]]
    rw [sum_sub_distrib]
    congr 1
    · rw [sum_eq_single r]
      · simp [Nat.div_self hr1]
      · intro d₁ hd₁ hne
        have hd1r := (Nat.mem_divisors.mp hd₁).1
        have hne1 : r / d₁ ≠ 1 := fun h1 => hne (by
          have := Nat.mul_div_cancel' hd1r; rw [h1, mul_one] at this; exact this)
        simp [hne1]
      · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl r, hr0⟩) hnot
    · refine sum_congr rfl fun d₁ _ => by rw [mul_sum]
  rw [hsub2]
  have hfr : f r = 0 := by dsimp [f]; rw [ite_eq_right_iff.mpr (fun h => by omega)]
  have hgr : g r = (moebius r : ℝ) := by dsimp [g]; rw [ite_eq_left_iff.mpr (fun h => absurd hr h)]
  have hff : ∑ d₁ ∈ r.divisors, ∑ d₂ ∈ (r / d₁).divisors, f d₁ * f d₂ =
      ∑ d₁ ∈ r.divisors, ∑ d₂ ∈ (r / d₁).divisors,
        if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0 := by
    refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
    dsimp [f]; by_cases h1 : d₁ ≤ W <;> by_cases h2 : d₂ ≤ W <;> simp [h1, h2]
  rw [hfr, hgr, hff]; ring

/-! ### Section 4: Exact Bonferroni inclusion-exclusion -/

lemma bonferroni_even {α : Type*} [DecidableEq α] (S : Finset α) (R : ℕ) :
    |(if S = ∅ then (1 : ℝ) else 0) -
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card| ≤
      ((S.powersetCard (2 * R + 1)).card : ℝ) := by
  have hcard_sum : ∀ m : ℕ,
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ m), (-1 : ℝ) ^ t.card =
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by
    intro m
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := S.powerset.filter (fun t => t.card ≤ m))
      (t := range (m + 1)) (g := Finset.card)
      (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2))
      (fun t => (-1 : ℝ) ^ t.card)).symm
    rw [hfib]
    refine sum_congr rfl fun j hj => ?_
    have hfilt : (S.powerset.filter (fun t => t.card ≤ m)).filter (fun t => t.card = j) =
        S.powersetCard j := by
      ext t; simp only [mem_filter, mem_powerset, mem_powersetCard]
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      constructor
      · rintro ⟨⟨ht, _⟩, hc⟩; exact ⟨ht, hc⟩
      · rintro ⟨ht, hc⟩; exact ⟨⟨ht, hc ▸ hj'⟩, hc⟩
    rw [hfilt]
    trans ∑ _t ∈ S.powersetCard j, (-1 : ℝ) ^ j
    · refine sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]
    · simp [Finset.card_powersetCard, mul_comm]
  have halt : ∀ n m : ℕ, 1 ≤ n →
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
        (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
    intro n m hn
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      have hpascal : (n.choose (k + 1) : ℝ) =
          ((n - 1).choose k : ℝ) + ((n - 1).choose (k + 1) : ℝ) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.choose_succ_succ]
        push_cast; ring
      rw [hpascal, pow_succ]
      ring
  by_cases hS : S = ∅
  · subst hS
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * R) = {∅} := by
      ext t; simp only [mem_filter, mem_powerset, subset_empty, mem_singleton, and_iff_left_iff_imp]
      rintro rfl; simp
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h1, sum_singleton, card_empty, pow_zero, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hS), zero_sub, abs_neg, hcard_sum (2 * R)]
    have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [halt S.card (2 * R) hcard1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), Finset.card_powersetCard]
    have hchoose : (S.card - 1).choose (2 * R) ≤ S.card.choose (2 * R + 1) := by
      by_cases hlt : S.card < 2 * R + 1
      · have hle : S.card - 1 < 2 * R := by omega
        rw [Nat.choose_eq_zero_of_lt hle]; exact Nat.zero_le _
      · have h1 : S.card = (S.card - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.choose_succ_succ]
        omega
    exact_mod_cast hchoose

lemma sum_powersetCard_prod_inv_le (P : Finset ℕ) (m : ℕ) :
    ∑ t ∈ P.powersetCard m, (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  induction m generalizing P with
  | zero => simp
  | succ k ih =>
    have hpow_step : (∑ t ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) *
          ((k + 1 : ℕ) : ℝ) =
        ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
          ∑ u ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ u, q : ℕ) : ℝ) := by
      have h1 : ∑ t ∈ P.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) =
          ∑ t ∈ P.powersetCard (k + 1), ∑ p ∈ t, (1 : ℝ) / ((∏ q ∈ t, q : ℕ) : ℝ) := by
        refine sum_congr rfl fun t ht => by
          rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
      rw [mul_comm, mul_sum, h1, sum_sigma']
      have h2 : ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
            ∑ u ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ u, q : ℕ) : ℝ) =
          ∑ x ∈ P.sigma (fun p => (P.erase p).powersetCard k),
            ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / ((∏ q ∈ x.2, q : ℕ) : ℝ)) := by
        simp_rw [mul_sum]; rw [sum_sigma']
      rw [h2]
      refine Finset.sum_nbij' (fun x : Σ _ : Finset ℕ, ℕ => ⟨x.2, x.1.erase x.2⟩)
        (fun y : Σ _ : ℕ, Finset ℕ => ⟨insert y.1 y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, p⟩ htp
        rw [mem_sigma] at htp ⊢
        rcases mem_powersetCard.mp htp.1 with ⟨htP, htc⟩
        refine ⟨htP htp.2, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro q hq; exact mem_erase.mpr ⟨(mem_erase.mp hq).1, htP (mem_of_mem_erase hq)⟩
        · rw [card_erase_of_mem htp.2, htc]; omega
      · rintro ⟨p, u⟩ hpu
        rw [mem_sigma] at hpu ⊢
        rcases mem_powersetCard.mp hpu.2 with ⟨huP, huc⟩
        have hnot : p ∉ u := fun hm => (mem_erase.mp (huP hm)).1 rfl
        refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self p u⟩
        · intro q hq; rcases mem_insert.mp hq with rfl | hqu
          · exact hpu.1
          · exact mem_of_mem_erase (huP hqu)
        · rw [card_insert_of_notMem hnot, huc]
      · rintro ⟨t, p⟩ htp
        rw [mem_sigma] at htp
        exact Sigma.ext (insert_erase htp.2) (heq_of_eq rfl)
      · rintro ⟨p, u⟩ hpu
        rw [mem_sigma] at hpu
        have hnot : p ∉ u := fun hm => (mem_erase.mp ((mem_powersetCard.mp hpu.2).1 hm)).1 rfl
        exact Sigma.ext rfl (heq_of_eq (erase_insert hnot))
      · rintro ⟨t, p⟩ htp
        rw [mem_sigma] at htp
        dsimp only
        rw [← mul_prod_erase t (fun q => q) htp.2, Nat.cast_mul, one_div_mul_one_div]
    calc (∑ t ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) *
            (((k + 1).factorial : ℕ) : ℝ)
        = ((∑ t ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) *
            ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ = (∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
            ∑ u ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ u, q : ℕ) : ℝ)) *
            (k.factorial : ℝ) := by rw [hpow_step]
      _ = ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) *
            ((∑ u ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ u, q : ℕ) : ℝ)) *
              (k.factorial : ℝ)) := by
          rw [sum_mul]; refine sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) * (∑ q ∈ P.erase p, (1 : ℝ) / (q : ℝ)) ^ k := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ih (P.erase p)) (by positivity)
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) * (∑ q ∈ P, (1 : ℝ) / (q : ℝ)) ^ k := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
            (sum_le_sum_of_subset_of_nonneg (erase_subset p P) fun _ _ _ => by positivity) k
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (k + 1) := by
          rw [← sum_mul, pow_succ']

/-! ### Section 5: Disjoint minimal 3k-pattern partition -/

def hitSet (B : ℕ) (hit : ℕ → ℕ → Prop) [∀ j, DecidablePred (hit j)] (v : ℕ) : Finset ℕ :=
  (range B).filter (fun j => hit j v)

def phiJ (hit : ℕ → ℕ → Prop) (J : Finset ℕ) (v : ℕ) : Prop :=
  (∀ j ∈ J, hit j v) ∧ ∀ j, (∃ m ∈ J, j < m) → j ∉ J → ¬ hit j v

lemma exists_unique_phiJ (B m : ℕ) (_hm : 1 ≤ m)
    (hit : ℕ → ℕ → Prop) [∀ j, DecidablePred (hit j)] (v : ℕ) :
    (m ≤ (hitSet B hit v).card ↔
      ∃ J ∈ (range B).powersetCard m, phiJ hit J v) ∧
    (∀ J₁ ∈ (range B).powersetCard m, ∀ J₂ ∈ (range B).powersetCard m,
      phiJ hit J₁ v → phiJ hit J₂ v → J₁ = J₂) := by
  constructor
  · constructor
    · intro hcard
      let L := (hitSet B hit v).sort (· ≤ ·)
      let L₀ := L.take m
      have hLlen : L.length = (hitSet B hit v).card := Finset.length_sort _
      have hLnd : L.Nodup := Finset.sort_nodup _ _
      have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hL₀len : L₀.length = m := by dsimp [L₀]; rw [List.length_take, hLlen]; omega
      have hL₀nd : L₀.Nodup := hLnd.take
      let J : Finset ℕ := L₀.toFinset
      have hJcard : J.card = m := by rw [List.toFinset_card_of_nodup hL₀nd, hL₀len]
      have hJsub : J ⊆ hitSet B hit v := fun j hj => by
        have hmem : j ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hj)
        exact (Finset.mem_sort (· ≤ ·)).mp hmem
      refine ⟨J, mem_powersetCard.mpr ⟨hJsub.trans (filter_subset _ _), hJcard⟩, ?_, ?_⟩
      · intro j hj; exact (mem_filter.mp (hJsub hj)).2
      · rintro j ⟨m₀, hm₀, hjm⟩ hjnot hhit
        have hm₀B : m₀ < B := mem_range.mp ((filter_subset _ _) (hJsub hm₀))
        have hjmem : j ∈ hitSet B hit v := mem_filter.mpr ⟨mem_range.mpr (by omega), hhit⟩
        have hjL : j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hjmem
        obtain ⟨idx_j, hidx_j_lt, hidx_j_eq⟩ := List.getElem_of_mem hjL
        have hm₀L₀ : m₀ ∈ L₀ := List.mem_toFinset.mp hm₀
        obtain ⟨idx_m, hidx_m_lt, hidx_m_eq⟩ := List.getElem_of_mem hm₀L₀
        have hidx_m_lt_m : idx_m < m := by omega
        have hidx_m_L : L[idx_m]'(by omega) = m₀ := by
          rw [← hidx_m_eq]; exact (List.getElem_take ..).symm
        have hidx_j_ge : m ≤ idx_j := by
          by_contra hlt; push Not at hlt
          apply hjnot
          rw [List.mem_toFinset]
          have hmem_take : L[idx_j] ∈ L₀ := by
            have : idx_j < L₀.length := by omega
            have := List.getElem_mem (l := L₀) this
            rwa [List.getElem_take] at this
          rwa [hidx_j_eq] at hmem_take
        have hle := List.pairwise_iff_getElem.mp hLsorted idx_m idx_j (by omega) (by omega) (by omega)
        rw [hidx_m_L, hidx_j_eq] at hle
        omega
    · rintro ⟨J, hJ, hphi⟩
      rcases mem_powersetCard.mp hJ with ⟨hJB, hJc⟩
      have hsub : J ⊆ hitSet B hit v := fun j hj => mem_filter.mpr ⟨hJB hj, hphi.1 j hj⟩
      exact hJc ▸ card_le_card hsub
  · intro J₁ hJ₁ J₂ hJ₂ h1 h2
    rcases mem_powersetCard.mp hJ₁ with ⟨_, hc1⟩
    rcases mem_powersetCard.mp hJ₂ with ⟨_, hc2⟩
    by_contra hne
    have hdiff : (J₁ \ J₂).Nonempty ∨ (J₂ \ J₁).Nonempty := by
      by_contra hall; push Not at hall
      exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hall.1)
        (sdiff_eq_empty_iff_subset.mp hall.2))
    have hboth : (J₁ \ J₂).Nonempty ∧ (J₂ \ J₁).Nonempty := by
      constructor
      · by_contra he
        have hsub : J₁ ⊆ J₂ := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
        exact hne (eq_of_subset_of_card_le hsub (by omega))
      · by_contra he
        have hsub : J₂ ⊆ J₁ := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
        exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
    let a := (J₁ \ J₂).min' hboth.1
    let b := (J₂ \ J₁).min' hboth.2
    have ha := mem_sdiff.mp (min'_mem _ hboth.1)
    have hb := mem_sdiff.mp (min'_mem _ hboth.2)
    rcases lt_trichotomy a b with hab | hab | hba
    · exact h2.2 a ⟨b, hb.1, hab⟩ ha.2 (h1.1 a ha.1)
    · have ha' : a ∉ J₂ := ha.2
      have hb' : b ∈ J₂ := hb.1
      rw [← hab] at hb'; exact ha' hb'
    · exact h1.2 b ⟨a, ha.1, hba⟩ hb.2 (h2.1 b hb.1)

lemma typ_eq_sum_phiJ (B m : ℕ) (hm : 1 ≤ m)
    (hit : ℕ → ℕ → Prop) [∀ j, DecidablePred (hit j)] (v : ℕ) :
    (if m ≤ (hitSet B hit v).card then (1 : ℝ) else 0) =
      ∑ J ∈ (range B).powersetCard m, by classical exact if phiJ hit J v then (1 : ℝ) else 0 := by
  classical
  have hu := exists_unique_phiJ B m hm hit v
  by_cases htyp : m ≤ (hitSet B hit v).card
  · rw [ite_eq_left_iff.mpr (fun h => absurd htyp h)]
    obtain ⟨J₀, hJ₀, hphi₀⟩ := hu.1.mp htyp
    rw [sum_eq_single J₀]
    · simp [hphi₀]
    · intro J hJ hne
      rw [ite_eq_right_iff]; intro hphi; exact absurd (hu.2 J hJ J₀ hJ₀ hphi hphi₀) hne
    · intro hnot; exact absurd hJ₀ hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h htyp)]
    symm
    refine sum_eq_zero fun J hJ => ?_
    rw [ite_eq_right_iff]; intro hphi; exact absurd (hu.1.mpr ⟨J, hJ, hphi⟩) htyp

/-! ### Section 6: Elementary divisor-moment bounds `τ(n)^2`, `τ(n)^3` -/

lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image f := by
    intro d hd
    have hda : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hda
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
      Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
  calc (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image f).card := card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := card_image_le
    _ = a.divisors.card * b.divisors.card := card_product _ _

lemma sum_divisors_card_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
  have heq : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 X, (((Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ Icc 1 X, (n.divisors.card : ℝ) =
        ∑ d ∈ Icc 1 X, if d ∣ n then (1 : ℝ) else 0 := fun n hn => by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hnX : n ≤ X := (mem_Icc.mp hn).2
      rw [← sum_filter]
      have hf : (Icc 1 X).filter (fun d => d ∣ n) = n.divisors := by
        ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnX⟩, hd⟩
      rw [hf]; simp
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun d _ => by rw [← sum_filter]; simp
  rw [heq]
  calc ∑ d ∈ Icc 1 X, (((Icc 1 X).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ∑ d ∈ Icc 1 X, (X : ℝ) / (d : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        have hcard : ((Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
          have hinj : Set.InjOn (fun n => n / d) (((Icc 1 X).filter (fun n => d ∣ n)) : Set ℕ) := by
            intro a ha b hb h; dsimp only at h
            rw [← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2,
              ← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2, h]
          have hmaps : Set.MapsTo (fun n => n / d) (((Icc 1 X).filter (fun n => d ∣ n)) : Set ℕ)
              (Icc 1 (X / d) : Set ℕ) := by
            intro n hn
            rcases mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnI, hdn⟩
            exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hnI).1 hdn) hd1,
              Nat.div_le_div_right (mem_Icc.mp hnI).2⟩)
          simpa using card_le_card_of_injOn _ hmaps hinj
        exact (Nat.cast_le.mpr hcard).trans (by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]; exact_mod_cast Nat.div_mul_le_self X d)
    _ = (X : ℝ) * ∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le X hX) (Nat.cast_nonneg X)

lemma sum_divisors_card_div_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) / (n : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
  have heq : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) / (n : ℝ) =
      ∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ) * ∑ m ∈ Icc 1 (X / d), (1 : ℝ) / (m : ℝ) := by
    have h1 : ∀ n ∈ Icc 1 X, (n.divisors.card : ℝ) / (n : ℝ) =
        ∑ d ∈ n.divisors, (1 : ℝ) / (n : ℝ) := fun n _ => by simp [div_eq_mul_inv]
    rw [sum_congr rfl h1, sum_sigma']
    have h2 : ∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ) * ∑ m ∈ Icc 1 (X / d), (1 : ℝ) / (m : ℝ) =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)), (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      simp_rw [mul_sum]; rw [sum_sigma']
      refine sum_congr rfl fun p _ => by push_cast; ring
    rw [h2]
    refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 / p.2⟩)
      (fun q : Σ _ : ℕ, ℕ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hnd
      rw [mem_sigma] at hnd ⊢
      have hnI := mem_Icc.mp hnd.1
      have hdn := (Nat.mem_divisors.mp hnd.2).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hnI.1
      exact ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hnI.1 hdn).trans hnI.2⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hdn) hd1, Nat.div_le_div_right hnI.2⟩⟩
    · rintro ⟨d, m⟩ hdm
      rw [mem_sigma] at hdm ⊢
      have hdI := mem_Icc.mp hdm.1
      have hmI := mem_Icc.mp hdm.2
      have hle : d * m ≤ X := (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le X d)
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hmI.1, hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (Nat.mul_pos hdI.1 hmI.1).ne'⟩⟩
    · rintro ⟨n, d⟩ hnd
      rw [mem_sigma] at hnd
      exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1) (heq_of_eq rfl)
    · rintro ⟨d, m⟩ hdm
      rw [mem_sigma] at hdm
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (mem_Icc.mp hdm.1).1))
    · rintro ⟨n, d⟩ hnd
      rw [mem_sigma] at hnd
      dsimp only
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1]
  rw [heq]
  have hLnn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX); linarith
  calc ∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ) * ∑ m ∈ Icc 1 (X / d), (1 : ℝ) / (m : ℝ)
      ≤ ∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ) * (1 + Real.log (X : ℝ)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : Icc 1 (X / d) ⊆ Icc 1 X := fun m hm =>
          mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.div_le_self X d)⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (harmonic_sum_le X hX)
    _ = (∑ d ∈ Icc 1 X, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) := by rw [← sum_mul]
    _ ≤ (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (harmonic_sum_le X hX) hLnn
    _ = (1 + Real.log (X : ℝ)) ^ 2 := (sq _).symm

lemma sum_divisors_card_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  have h1 : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 ≤
      ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) := by
    have hsplit : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 =
        ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (n.divisors.card : ℝ) :=
      sum_congr rfl fun n _ => by simp [sq]
    rw [hsplit, sum_sigma']
    have h2 : ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)),
          ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ)) := by
      simp_rw [mul_sum]; rw [sum_sigma']
    rw [h2]
    have hbij : ∑ p ∈ (Icc 1 X).sigma Nat.divisors, (p.1.divisors.card : ℝ) =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)), ((p.1 * p.2).divisors.card : ℝ) := by
      refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 / p.2⟩)
        (fun q : Σ _ : ℕ, ℕ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd ⊢
        have hnI := mem_Icc.mp hnd.1
        have hdn := (Nat.mem_divisors.mp hnd.2).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hnI.1
        exact ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hnI.1 hdn).trans hnI.2⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hdn) hd1, Nat.div_le_div_right hnI.2⟩⟩
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm ⊢
        have hdI := mem_Icc.mp hdm.1
        have hmI := mem_Icc.mp hdm.2
        have hle : d * m ≤ X := (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le X d)
        exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hmI.1, hle⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (Nat.mul_pos hdI.1 hmI.1).ne'⟩⟩
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1) (heq_of_eq rfl)
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (mem_Icc.mp hdm.1).1))
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1]
    rw [hbij]
    exact sum_le_sum fun p _ => by exact_mod_cast divisors_card_mul_le p.1 p.2
  refine h1.trans ?_
  have hLnn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX); linarith
  calc ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ)
      ≤ ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) * (((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ))) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hXd : X / d = 0
        · rw [hXd]; simp; positivity
        · have hXd1 : 1 ≤ X / d := Nat.pos_of_ne_zero hXd
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hlog : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hXd1) (by exact_mod_cast Nat.div_le_self X d)
          have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]; exact_mod_cast Nat.div_mul_le_self X d
          exact (sum_divisors_card_le (X / d) hXd1).trans
            (mul_le_mul hdiv (by linarith) (by
              have := Real.log_nonneg (show (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast hXd1)
              linarith) (by positivity))
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) * ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divisors_card_div_le X hX) (by positivity)
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by ring

lemma sum_divisors_card_sq_div_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 4 := by
  have h1 : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤
      ∑ d ∈ Icc 1 X, ((d.divisors.card : ℝ) / (d : ℝ)) *
        ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) / (m : ℝ) := by
    have hsplit : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) =
        ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (n.divisors.card : ℝ) / (n : ℝ) :=
      sum_congr rfl fun n _ => by simp [sq, div_eq_mul_inv]; ring
    rw [hsplit, sum_sigma']
    have h2 : ∑ d ∈ Icc 1 X, ((d.divisors.card : ℝ) / (d : ℝ)) *
          ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) / (m : ℝ) =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)),
          ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ)) / ((p.1 * p.2 : ℕ) : ℝ) := by
      simp_rw [mul_sum]; rw [sum_sigma']
      refine sum_congr rfl fun p _ => by push_cast; ring
    rw [h2]
    have hbij : ∑ p ∈ (Icc 1 X).sigma Nat.divisors, (p.1.divisors.card : ℝ) / (p.1 : ℝ) =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)),
          ((p.1 * p.2).divisors.card : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 / p.2⟩)
        (fun q : Σ _ : ℕ, ℕ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd ⊢
        have hnI := mem_Icc.mp hnd.1
        have hdn := (Nat.mem_divisors.mp hnd.2).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hnI.1
        exact ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hnI.1 hdn).trans hnI.2⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hdn) hd1, Nat.div_le_div_right hnI.2⟩⟩
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm ⊢
        have hdI := mem_Icc.mp hdm.1
        have hmI := mem_Icc.mp hdm.2
        have hle : d * m ≤ X := (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le X d)
        exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hmI.1, hle⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (Nat.mul_pos hdI.1 hmI.1).ne'⟩⟩
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1) (heq_of_eq rfl)
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (mem_Icc.mp hdm.1).1))
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1]
    rw [hbij]
    exact sum_le_sum fun p _ => div_le_div_of_nonneg_right
      (by exact_mod_cast divisors_card_mul_le p.1 p.2) (Nat.cast_nonneg _)
  refine h1.trans ?_
  have hLnn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX); linarith
  calc ∑ d ∈ Icc 1 X, ((d.divisors.card : ℝ) / (d : ℝ)) *
        ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) / (m : ℝ)
      ≤ ∑ d ∈ Icc 1 X, ((d.divisors.card : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : Icc 1 (X / d) ⊆ Icc 1 X := fun m hm =>
          mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.div_le_self X d)⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_divisors_card_div_le X hX)
    _ = (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        rw [← sum_mul]
    _ ≤ (1 + Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_divisors_card_div_le X hX) (by positivity)
    _ = (1 + Real.log (X : ℝ)) ^ 4 := by ring

lemma sum_divisors_card_cube_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 3 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 7 := by
  have h1 : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 3 ≤
      ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) ^ 2 * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) ^ 2 := by
    have hsplit : ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 3 =
        ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ 2 :=
      sum_congr rfl fun n _ => by simp [pow_succ, mul_comm]
    rw [hsplit, sum_sigma']
    have h2 : ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) ^ 2 *
          ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) ^ 2 =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)),
          ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ)) ^ 2 := by
      simp_rw [mul_sum]; rw [sum_sigma']
      refine sum_congr rfl fun p _ => by ring
    rw [h2]
    have hbij : ∑ p ∈ (Icc 1 X).sigma Nat.divisors, (p.1.divisors.card : ℝ) ^ 2 =
        ∑ p ∈ (Icc 1 X).sigma (fun d => Icc 1 (X / d)), ((p.1 * p.2).divisors.card : ℝ) ^ 2 := by
      refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => ⟨p.2, p.1 / p.2⟩)
        (fun q : Σ _ : ℕ, ℕ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd ⊢
        have hnI := mem_Icc.mp hnd.1
        have hdn := (Nat.mem_divisors.mp hnd.2).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hnI.1
        exact ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hnI.1 hdn).trans hnI.2⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hdn) hd1, Nat.div_le_div_right hnI.2⟩⟩
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm ⊢
        have hdI := mem_Icc.mp hdm.1
        have hmI := mem_Icc.mp hdm.2
        have hle : d * m ≤ X := (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le X d)
        exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hmI.1, hle⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right d m, (Nat.mul_pos hdI.1 hmI.1).ne'⟩⟩
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1) (heq_of_eq rfl)
      · rintro ⟨d, m⟩ hdm
        rw [mem_sigma] at hdm
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (mem_Icc.mp hdm.1).1))
      · rintro ⟨n, d⟩ hnd
        rw [mem_sigma] at hnd
        dsimp only; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hnd.2).1]
    rw [hbij]
    exact sum_le_sum fun p _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast divisors_card_mul_le p.1 p.2) 2
  refine h1.trans ?_
  have hLnn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX); linarith
  calc ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) ^ 2 * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) ^ 2
      ≤ ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) ^ 2 * (((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) ^ 3) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hXd : X / d = 0
        · rw [hXd]; simp; positivity
        · have hXd1 : 1 ≤ X / d := Nat.pos_of_ne_zero hXd
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hlog : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hXd1) (by exact_mod_cast Nat.div_le_self X d)
          have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]; exact_mod_cast Nat.div_mul_le_self X d
          have hLxd_nn : 0 ≤ 1 + Real.log ((X / d : ℕ) : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast hXd1)
            linarith
          exact (sum_divisors_card_sq_le (X / d) hXd1).trans
            (mul_le_mul hdiv (pow_le_pow_left₀ hLxd_nn (by linarith) 3)
              (pow_nonneg hLxd_nn 3) (by positivity))
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 *
          ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 * (1 + Real.log (X : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_divisors_card_sq_div_le X hX) (by positivity)
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 7 := by ring

end ChowlaCore
end

-- ==================== chowla_box_ramare.lean ====================
section
open Finset ArithmeticFunction
open scoped BigOperators

namespace ChowlaBoxRamare

/-! ### Section 1: `(1 + κ)`-box decomposition without Mellin integrals -/

/-- Disjoint covering of `(W, H']` by `(1 + κ)`-geometric intervals `Ioc (b a) (b (a + 1))`. -/
noncomputable def geomPt (W : ℕ) (κ : ℝ) (a : ℕ) : ℕ :=
  ⌊(W : ℝ) * (1 + κ) ^ a⌋₊

lemma geomPt_zero (W : ℕ) (κ : ℝ) : geomPt W κ 0 = W := by
  simp [geomPt]

lemma geomPt_mono {W : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {a b : ℕ} (hab : a ≤ b) :
    geomPt W κ a ≤ geomPt W κ b := by
  unfold geomPt
  refine Nat.floor_mono ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) (Nat.cast_nonneg W)

lemma geomPt_succ_le_two_mul {W : ℕ} {κ : ℝ} (hW : 4 ≤ W) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (a : ℕ) : geomPt W κ (a + 1) ≤ 2 * geomPt W κ a := by
  unfold geomPt
  have h1 : (1 : ℝ) ≤ (1 + κ) ^ a := one_le_pow₀ (by linarith)
  have hW4 : (4 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hge4 : (4 : ℝ) ≤ (W : ℝ) * (1 + κ) ^ a := by nlinarith
  have hfl : (W : ℝ) * (1 + κ) ^ a - 1 < (⌊(W : ℝ) * (1 + κ) ^ a⌋₊ : ℝ) :=
    by linarith [Nat.lt_floor_add_one ((W : ℝ) * (1 + κ) ^ a)]
  have hnext : (W : ℝ) * (1 + κ) ^ (a + 1) ≤ 2 * (⌊(W : ℝ) * (1 + κ) ^ a⌋₊ : ℝ) := by
    rw [pow_succ]
    nlinarith
  exact Nat.floor_le_of_le (by exact_mod_cast hnext)

lemma geomPt_succ_le_three_mul {W : ℕ} {κ : ℝ} (hW : 4 ≤ W) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hκW : 2 / (W : ℝ) ≤ κ) (a : ℕ) :
    (geomPt W κ (a + 1) : ℝ) ≤ (1 + 3 * κ) * (geomPt W κ a : ℝ) := by
  unfold geomPt
  have h1 : (1 : ℝ) ≤ (1 + κ) ^ a := one_le_pow₀ (by linarith)
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : (W : ℝ) ≤ (W : ℝ) * (1 + κ) ^ a := by nlinarith
  have hfl_lt : (W : ℝ) * (1 + κ) ^ a - 1 < (⌊(W : ℝ) * (1 + κ) ^ a⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((W : ℝ) * (1 + κ) ^ a)]
  have hfl_le : (⌊(W : ℝ) * (1 + κ) ^ (a + 1)⌋₊ : ℝ) ≤ (W : ℝ) * (1 + κ) ^ (a + 1) :=
    Nat.floor_le (by positivity)
  have hWκ : (2 : ℝ) ≤ κ * (W : ℝ) := by rw [div_le_iff₀ hWpos] at hκW; linarith
  have hAκ : 2 ≤ κ * ((W : ℝ) * (1 + κ) ^ a) := by nlinarith
  have h2 : (W : ℝ) * (1 + κ) ^ (a + 1) ≤ (1 + 3 * κ) * ((W : ℝ) * (1 + κ) ^ a - 1) := by
    rw [pow_succ]
    set X := (W : ℝ) * (1 + κ) ^ a
    have hdiff : (1 + 3 * κ) * (X - 1) - X * (1 + κ) = 2 * (κ * X) - 1 - 3 * κ := by ring
    nlinarith [hAκ, hκ1]
  exact hfl_le.trans (h2.trans (mul_le_mul_of_nonneg_left hfl_lt.le (by positivity)))

lemma Ioc_partition_geomPt {W H' K : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hHK : H' ≤ geomPt W κ K)
    (f : ℕ → ℂ) :
    ∑ m ∈ Ioc W H', f m =
      ∑ a ∈ range K, ∑ m ∈ (Ioc (geomPt W κ a) (geomPt W κ (a + 1))).filter (fun m => m ≤ H'), f m := by
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun a => (Ioc (geomPt W κ a) (geomPt W κ (a + 1))).filter (fun m => m ≤ H')) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := mem_Ioc.mp (mem_filter.mp hm₁).1
    have h2 := mem_Ioc.mp (mem_filter.mp hm₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := geomPt_mono hκ (show a₁ + 1 ≤ a₂ by omega) (W := W)
      omega
    · have := geomPt_mono hκ (show a₂ + 1 ≤ a₁ by omega) (W := W)
      omega
  rw [← sum_biUnion hdisj]
  congr 1
  ext m
  simp only [mem_Ioc, mem_biUnion, mem_range, mem_filter]
  constructor
  · rintro ⟨hmW, hmH⟩
    have hmK : m ≤ geomPt W κ K := hmH.trans hHK
    have hex : ∃ a ≤ K, m ≤ geomPt W κ a := ⟨K, le_refl K, hmK⟩
    let a₁ := Nat.find hex
    have ha₁ : a₁ ≤ K ∧ m ≤ geomPt W κ a₁ := Nat.find_spec hex
    have ha₁_pos : 0 < a₁ := by
      by_contra h0
      have hza : a₁ = 0 := by omega
      have := ha₁.2
      rw [hza, geomPt_zero] at this
      omega
    have hprev : ¬ m ≤ geomPt W κ (a₁ - 1) := by
      have hmin := Nat.find_min hex (show a₁ - 1 < a₁ by omega)
      intro hle; exact hmin ⟨by omega, hle⟩
    refine ⟨a₁ - 1, by omega, ⟨?_, ?_⟩, hmH⟩
    · omega
    · have : a₁ - 1 + 1 = a₁ := by omega
      rw [this]; exact ha₁.2
  · rintro ⟨a, _, ⟨h1, _⟩, hmH⟩
    have hWa : W ≤ geomPt W κ a :=
      calc W = geomPt W κ 0 := (geomPt_zero W κ).symm
        _ ≤ geomPt W κ a := geomPt_mono hκ (Nat.zero_le a)
    exact ⟨by omega, hmH⟩

/-- Every `(1 + κ)`-box split: separates interior boxes (where `u₁ < m*k ≤ u₂` identically)
    from boundary boxes (where `m*k` lies within a `(1 + 3*κ)^2` neighborhood of `u₁` or `u₂`). -/
lemma box_decomp_interior_boundary {W H' K u₁ u₂ : ℕ} {κ : ℝ}
    (hW : 4 ≤ W) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκW : 2 / (W : ℝ) ≤ κ)
    (hHK : H' ≤ geomPt W κ K) (_hu : u₁ ≤ u₂) (hu2 : u₂ ≤ H')
    (α β : ℕ → ℂ) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hα : ∀ m, ‖α m‖ ≤ 1) {Cβ : ℝ} (hCβ : 0 ≤ Cβ) (hβ : ∀ k, ‖β k‖ ≤ Cβ) :
    let pt := geomPt W κ
    let isInt : ℕ × ℕ → Prop := fun ab =>
      u₁ < (pt ab.1 + 1) * (pt ab.2 + 1) ∧ pt (ab.1 + 1) * pt (ab.2 + 1) ≤ u₂
    let Ibox := fun a => (Ioc (pt a) (pt (a + 1))).filter (fun m => m ≤ H')
    let BndN : Finset ℕ :=
      (Icc 1 H').filter (fun n =>
        ((u₁ : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * (u₁ : ℝ)) ∨
        ((u₂ : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * (u₂ : ℝ)))
    ‖(∑ m ∈ Ioc W H', ∑ k ∈ Ioc W H',
        if u₁ < m * k ∧ m * k ≤ u₂ then α m * β k * F (m * k) else 0) -
      ∑ ab ∈ (range K ×ˢ range K).filter isInt,
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2, α m * β k * F (m * k)‖ ≤
      Cβ * ∑ n ∈ BndN, (n.divisors.card : ℝ) := by
  classical
  intro pt isInt Ibox BndN
  have hpart :
      (∑ m ∈ Ioc W H', ∑ k ∈ Ioc W H',
        if u₁ < m * k ∧ m * k ≤ u₂ then α m * β k * F (m * k) else 0) =
      ∑ ab ∈ range K ×ˢ range K,
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2,
          if u₁ < m * k ∧ m * k ≤ u₂ then α m * β k * F (m * k) else 0 := by
    rw [Ioc_partition_geomPt hκ0.le hHK]
    simp_rw [Ioc_partition_geomPt hκ0.le hHK]
    rw [Finset.sum_product]
    refine sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  rw [hpart]
  rw [← sum_filter_add_sum_filter_not (range K ×ˢ range K) isInt]
  have hint_eq :
      ∑ ab ∈ (range K ×ˢ range K).filter isInt,
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2,
          (if u₁ < m * k ∧ m * k ≤ u₂ then α m * β k * F (m * k) else 0) =
      ∑ ab ∈ (range K ×ˢ range K).filter isInt,
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2, α m * β k * F (m * k) := by
    refine sum_congr rfl fun ab hab => sum_congr rfl fun m hm => sum_congr rfl fun k hk => ?_
    have hi := (mem_filter.mp hab).2
    have hm' := mem_Ioc.mp (mem_filter.mp hm).1
    have hk' := mem_Ioc.mp (mem_filter.mp hk).1
    have hlo : u₁ < m * k := lt_of_lt_of_le hi.1 (Nat.mul_le_mul hm'.1 hk'.1)
    have hhi : m * k ≤ u₂ := (Nat.mul_le_mul hm'.2 hk'.2).trans hi.2
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hlo, hhi⟩ h)]
  rw [hint_eq, add_sub_cancel_left]
  have hsub_bnd :
      ‖∑ ab ∈ (range K ×ˢ range K).filter (fun ab => ¬ isInt ab),
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2,
          if u₁ < m * k ∧ m * k ≤ u₂ then α m * β k * F (m * k) else 0‖ ≤
      ∑ ab ∈ (range K ×ˢ range K).filter (fun ab => ¬ isInt ab),
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2,
          if m * k ∈ BndN then Cβ else 0 := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ab hab => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    by_cases hmk : u₁ < m * k ∧ m * k ≤ u₂
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmk h)]
      have hmemB : m * k ∈ BndN := by
        have hnotInt := (mem_filter.mp hab).2
        have hm' := mem_Ioc.mp (mem_filter.mp hm).1
        have hk' := mem_Ioc.mp (mem_filter.mp hk).1
        have h13 : (1 : ℝ) ≤ 1 + 3 * κ := by linarith
        have hratio_m : (pt (ab.1 + 1) : ℝ) ≤ (1 + 3 * κ) * (pt ab.1 : ℝ) :=
          geomPt_succ_le_three_mul hW hκ0 hκ1 hκW ab.1
        have hratio_k : (pt (ab.2 + 1) : ℝ) ≤ (1 + 3 * κ) * (pt ab.2 : ℝ) :=
          geomPt_succ_le_three_mul hW hκ0 hκ1 hκW ab.2
        have hm_lo : (pt ab.1 : ℝ) < (m : ℝ) := by exact_mod_cast hm'.1
        have hk_lo : (pt ab.2 : ℝ) < (k : ℝ) := by exact_mod_cast hk'.1
        have hm_hi : (m : ℝ) ≤ (pt (ab.1 + 1) : ℝ) := by exact_mod_cast hm'.2
        have hk_hi : (k : ℝ) ≤ (pt (ab.2 + 1) : ℝ) := by exact_mod_cast hk'.2
        have hm1 : 1 ≤ m := by
          have : W ≤ pt ab.1 := by rw [← geomPt_zero W κ]; exact geomPt_mono hκ0.le (Nat.zero_le _)
          omega
        have hk1 : 1 ≤ k := by
          have : W ≤ pt ab.2 := by rw [← geomPt_zero W κ]; exact geomPt_mono hκ0.le (Nat.zero_le _)
          omega
        have hmkI : m * k ∈ Icc 1 H' := mem_Icc.mpr ⟨Nat.mul_pos hm1 hk1, hmk.2.trans hu2⟩
        refine mem_filter.mpr ⟨hmkI, ?_⟩
        rw [not_and_or] at hnotInt
        rcases hnotInt with hlow | hhigh
        · left
          have hle1 : (pt ab.1 + 1) * (pt ab.2 + 1) ≤ u₁ := by omega
          have hloR : (pt ab.1 : ℝ) * (pt ab.2 : ℝ) ≤ (u₁ : ℝ) := by
            have : pt ab.1 * pt ab.2 ≤ u₁ := le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hle1
            exact_mod_cast this
          have hmk_le : ((m * k : ℕ) : ℝ) ≤ (1 + 3 * κ) ^ 2 * (u₁ : ℝ) := by
            push_cast
            calc (m : ℝ) * (k : ℝ)
                ≤ (pt (ab.1 + 1) : ℝ) * (pt (ab.2 + 1) : ℝ) :=
                  mul_le_mul hm_hi hk_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              _ ≤ ((1 + 3 * κ) * (pt ab.1 : ℝ)) * ((1 + 3 * κ) * (pt ab.2 : ℝ)) :=
                  mul_le_mul hratio_m hratio_k (Nat.cast_nonneg _) (by positivity)
              _ = (1 + 3 * κ) ^ 2 * ((pt ab.1 : ℝ) * (pt ab.2 : ℝ)) := by ring
              _ ≤ (1 + 3 * κ) ^ 2 * (u₁ : ℝ) :=
                  mul_le_mul_of_nonneg_left hloR (by positivity)
          have hmk_gt : (u₁ : ℝ) < (1 + 3 * κ) ^ 2 * ((m * k : ℕ) : ℝ) := by
            have hlt : (u₁ : ℝ) < ((m * k : ℕ) : ℝ) := by exact_mod_cast hmk.1
            have hsq1 : (1 : ℝ) ≤ (1 + 3 * κ) ^ 2 := one_le_pow₀ h13
            nlinarith
          exact ⟨hmk_gt, hmk_le⟩
        · right
          have hgt2 : u₂ < pt (ab.1 + 1) * pt (ab.2 + 1) := by omega
          have hgt2R : (u₂ : ℝ) < (pt (ab.1 + 1) : ℝ) * (pt (ab.2 + 1) : ℝ) := by exact_mod_cast hgt2
          have hmk_gt : (u₂ : ℝ) < (1 + 3 * κ) ^ 2 * ((m * k : ℕ) : ℝ) := by
            push_cast
            calc (u₂ : ℝ) < (pt (ab.1 + 1) : ℝ) * (pt (ab.2 + 1) : ℝ) := hgt2R
              _ ≤ ((1 + 3 * κ) * (pt ab.1 : ℝ)) * ((1 + 3 * κ) * (pt ab.2 : ℝ)) :=
                  mul_le_mul hratio_m hratio_k (Nat.cast_nonneg _) (by positivity)
              _ = (1 + 3 * κ) ^ 2 * ((pt ab.1 : ℝ) * (pt ab.2 : ℝ)) := by ring
              _ ≤ (1 + 3 * κ) ^ 2 * ((m : ℝ) * (k : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul hm_lo.le hk_lo.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hmk_le : ((m * k : ℕ) : ℝ) ≤ (1 + 3 * κ) ^ 2 * (u₂ : ℝ) := by
            have hle : ((m * k : ℕ) : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast hmk.2
            have hsq1 : (1 : ℝ) ≤ (1 + 3 * κ) ^ 2 := one_le_pow₀ h13
            nlinarith
          exact ⟨hmk_gt, hmk_le⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hmemB h), norm_mul, norm_mul]
      calc ‖α m‖ * ‖β k‖ * ‖F (m * k)‖
          ≤ 1 * Cβ * 1 := mul_le_mul (mul_le_mul (hα m) (hβ k) (norm_nonneg _) zero_le_one)
            (hF _) (norm_nonneg _) (by positivity)
        _ = Cβ := by ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmk), norm_zero]; split_ifs <;> linarith
  refine hsub_bnd.trans ?_
  have hfull :
      ∑ ab ∈ (range K ×ˢ range K).filter (fun ab => ¬ isInt ab),
        ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2, (if m * k ∈ BndN then Cβ else 0) ≤
      ∑ m ∈ Ioc W H', ∑ k ∈ Ioc W H', (if m * k ∈ BndN then Cβ else 0) := by
    have hrew :
        ∑ m ∈ Ioc W H', ∑ k ∈ Ioc W H', (if m * k ∈ BndN then Cβ else 0) =
        ∑ ab ∈ range K ×ˢ range K,
          ∑ m ∈ Ibox ab.1, ∑ k ∈ Ibox ab.2, (if m * k ∈ BndN then Cβ else 0) := by
      have hC := Ioc_partition_geomPt hκ0.le hHK
        (fun m => ∑ k ∈ Ioc W H', if m * k ∈ BndN then (Cβ : ℂ) else 0)
      have hreal : ∀ (f : ℕ → ℝ),
          ∑ m ∈ Ioc W H', f m = ∑ a ∈ range K, ∑ m ∈ Ibox a, f m := fun f => by
        have hc := Ioc_partition_geomPt hκ0.le hHK (fun m => (f m : ℂ))
        exact_mod_cast congrArg Complex.re hc
      rw [hreal]; simp_rw [hreal]; rw [Finset.sum_product]
      refine sum_congr rfl fun a _ => Finset.sum_comm
    rw [hrew]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> linarith)
  refine hfull.trans ?_
  have hfib :
      ∑ m ∈ Ioc W H', ∑ k ∈ Ioc W H', (if m * k ∈ BndN then Cβ else 0) =
      Cβ * (((Ioc W H' ×ˢ Ioc W H').filter (fun mk => mk.1 * mk.2 ∈ BndN)).card : ℝ) := by
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hfib]
  refine mul_le_mul_of_nonneg_left ?_ hCβ
  rw [← Nat.cast_sum]
  exact_mod_cast (by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (s := (Ioc W H' ×ˢ Ioc W H').filter (fun mk => mk.1 * mk.2 ∈ BndN))
      (t := BndN) (g := fun mk => mk.1 * mk.2) (fun mk hmk => (mem_filter.mp hmk).2)]
    refine sum_le_sum fun n hn => ?_
    rw [sum_const, smul_eq_mul, mul_one]
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    refine card_le_card_of_injOn (fun mk : ℕ × ℕ => mk.1) ?_ ?_
    · intro mk hmk
      rcases mem_filter.mp (Finset.mem_coe.mp hmk) with ⟨_, hprod⟩
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨mk.2, hprod.symm⟩, by omega⟩)
    · intro p₁ h₁ p₂ h₂ heq
      have hp1 := mem_filter.mp (Finset.mem_coe.mp h₁)
      have hp2 := mem_filter.mp (Finset.mem_coe.mp h₂)
      have hm1 : 0 < p₁.1 := by
        have := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hp1.1).1).1).1; omega
      have hprod : p₁.1 * p₁.2 = p₂.1 * p₂.2 := hp1.2.trans hp2.2.symm
      dsimp only at heq
      rw [heq] at hprod
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left (heq ▸ hm1) hprod))

/-! ### Section 2: Option-2 Parseval mod H, Cauchy-Schwarz mod qH, and orthogonal g-split -/

private noncomputable def eH (H : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t / (H : ℂ))

private lemma geom_sum_mul_sub_one (w : ℂ) (n : ℕ) :
    (w - 1) * ∑ u ∈ range n, w ^ u = w ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma eH_mod_eq {H : ℕ} (hH : 1 ≤ H) (u k : ℕ) :
    eH H ((u * k : ℕ) : ℂ) = eH H ((u * (k % H) : ℕ) : ℂ) := by
  unfold eH
  have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : u * k = u * (k / H) * H + u * (k % H) := by
    have hk := (Nat.div_add_mod k H).symm
    calc u * k = u * (H * (k / H) + k % H) := by rw [← hk]
      _ = u * (k / H) * H + u * (k % H) := by ring
  have hmul : ((u * k : ℕ) : ℂ) =
      ((u * (k / H) : ℕ) : ℂ) * (H : ℂ) + ((u * (k % H) : ℕ) : ℂ) := by exact_mod_cast hnat
  have hexp :
      2 * Real.pi * Complex.I * ((u * k : ℕ) : ℂ) / (H : ℂ) =
        ((u * (k / H) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((u * (k % H) : ℕ) : ℂ) / (H : ℂ) := by
    rw [hmul]; field_simp [hHne]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma eH_orthogonality {H : ℕ} (hH : 1 ≤ H) {r₁ r₂ : ℕ} (hr₁ : r₁ < H) (hr₂ : r₂ < H) :
    ∑ u ∈ range H, eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) =
      if r₁ = r₂ then (H : ℂ) else 0 := by
  have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℂ := eH H (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ)
  have hterm : ∀ u : ℕ,
      eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) = w ^ u := fun u => by
    dsimp only [w]; unfold eH
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * Complex.I * ((u * r₂ : ℕ) : ℂ) / (H : ℂ)) =
          -(2 * Real.pi * Complex.I * ((u * r₂ : ℕ) : ℂ) / (H : ℂ)) := by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hconj, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  split_ifs with heq
  · subst heq; have hw1 : w = 1 := by simp [w, eH]
    simp [hw1]
  · have hwH : w ^ H = 1 := by
      dsimp only [w]; unfold eH; rw [← Complex.exp_nat_mul]
      have harg : (H : ℂ) * (2 * Real.pi * Complex.I * (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) / (H : ℂ)) =
          (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hHne]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I ((r₁ : ℤ) - (r₂ : ℤ))
    have hw_ne : w ≠ 1 := by
      intro hw1; dsimp only [w] at hw1; unfold eH at hw1
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨m, hm⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmul : 2 * Real.pi * Complex.I * (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) * (H : ℂ) := by
        have h' := congrArg (· * (H : ℂ)) hm; rwa [div_mul_cancel₀ _ hHne] at h'
      have hcancel : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℂ) = ((m * (H : ℤ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2piI; push_cast at hmul ⊢; linear_combination hmul
      have hint : (r₁ : ℤ) - (r₂ : ℤ) = m * (H : ℤ) := Int.cast_injective hcancel
      have hr₁' : (r₁ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₁
      have hr₂' : (r₂ : ℤ) < (H : ℤ) := Int.ofNat_lt.mpr hr₂
      have hHpos : (0 : ℤ) < (H : ℤ) := Int.natCast_pos.mpr (by omega)
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
      · have hle : m ≤ -1 := by omega
        nlinarith only [hint, hle, hHpos, hr₁', hr₂']
      · exact heq (by omega)
      · have hge : 1 ≤ m := by omega
        nlinarith only [hint, hge, hHpos, hr₁', hr₂']
    have hgeom := geom_sum_mul_sub_one w H
    rw [hwH, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)

lemma option2_mod_H_parseval {H : ℕ} (hH : 1 ≤ H) (S : Finset ℕ) (f : ℕ → ℂ) :
    ∑ u ∈ range H, ‖∑ k ∈ S, f k * eH H ((u * k : ℕ) : ℂ)‖ ^ 2 =
      (H : ℝ) * ∑ r ∈ range H, ‖∑ k ∈ S.filter (fun k => k % H = r), f k‖ ^ 2 := by
  let c : ℕ → ℂ := fun r => ∑ k ∈ S.filter (fun k => k % H = r), f k
  have hgroup : ∀ u : ℕ,
      ∑ k ∈ S, f k * eH H ((u * k : ℕ) : ℂ) =
        ∑ r ∈ range H, c r * eH H ((u * r : ℕ) : ℂ) := fun u => by
    rw [(sum_fiberwise_of_maps_to (s := S) (t := range H) (g := fun k => k % H)
      (fun k _ => mem_range.mpr (Nat.mod_lt k (by omega)))
      (fun k => f k * eH H ((u * k : ℕ) : ℂ))).symm]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [c]; rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [eH_mod_eq hH u k, (mem_filter.mp hk).2]
  have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hparseval : ∑ u ∈ range H, ‖∑ r ∈ range H, c r * eH H ((u * r : ℕ) : ℂ)‖ ^ 2 =
      (H : ℝ) * ∑ r ∈ range H, ‖c r‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
      hnormSq]
    calc
      ∑ u ∈ range H,
          (∑ r₁ ∈ range H, c r₁ * eH H ((u * r₁ : ℕ) : ℂ)) *
            starRingEnd ℂ (∑ r₂ ∈ range H, c r₂ * eH H ((u * r₂ : ℕ) : ℂ))
        = ∑ u ∈ range H, ∑ r₁ ∈ range H, ∑ r₂ ∈ range H,
            c r₁ * starRingEnd ℂ (c r₂) *
              (eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ))) := by
            refine sum_congr rfl fun u _ => ?_
            rw [map_sum, sum_mul]
            refine sum_congr rfl fun r₁ _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun r₂ _ => by rw [map_mul]; ring
      _ = ∑ r₁ ∈ range H, ∑ r₂ ∈ range H, c r₁ * starRingEnd ℂ (c r₂) *
            ∑ u ∈ range H, eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) := by
            rw [sum_comm]; refine sum_congr rfl fun r₁ _ => ?_
            rw [sum_comm]; refine sum_congr rfl fun r₂ _ => by rw [← mul_sum]
      _ = ∑ r₁ ∈ range H, (H : ℂ) * (c r₁ * starRingEnd ℂ (c r₁)) := by
            refine sum_congr rfl fun r₁ hr₁ => ?_
            have hcol : ∑ r₂ ∈ range H, c r₁ * starRingEnd ℂ (c r₂) *
                ∑ u ∈ range H, eH H ((u * r₁ : ℕ) : ℂ) * starRingEnd ℂ (eH H ((u * r₂ : ℕ) : ℂ)) =
                ∑ r₂ ∈ range H, if r₁ = r₂ then c r₁ * starRingEnd ℂ (c r₂) * (H : ℂ) else 0 := by
              refine sum_congr rfl fun r₂ hr₂ => ?_
              rw [eH_orthogonality hH (mem_range.mp hr₁) (mem_range.mp hr₂)]
              split_ifs <;> ring
            rw [hcol, sum_ite_eq]; simp only [hr₁, ↓reduceIte]; ring
      _ = (H : ℂ) * ∑ r ∈ range H, c r * starRingEnd ℂ (c r) := by rw [← mul_sum]
  calc ∑ u ∈ range H, ‖∑ k ∈ S, f k * eH H ((u * k : ℕ) : ℂ)‖ ^ 2
      = ∑ u ∈ range H, ‖∑ r ∈ range H, c r * eH H ((u * r : ℕ) : ℂ)‖ ^ 2 :=
        sum_congr rfl fun u _ => by rw [hgroup u]
    _ = (H : ℝ) * ∑ r ∈ range H, ‖c r‖ ^ 2 := hparseval

lemma option2_mod_qH_cauchy_schwarz {q H : ℕ} (hH : 1 ≤ H)
    (ζ G : ℕ → ℂ) (hζ : ∀ c, ‖ζ c‖ ≤ 1) :
    ∑ r ∈ range H, ‖∑ c ∈ range q, ζ c * G (r + c * H)‖ ^ 2 ≤
      (q : ℝ) * ∑ r' ∈ range (q * H), ‖G r'‖ ^ 2 := by
  have hdouble : ∑ r ∈ range H, ∑ c ∈ range q, ‖G (r + c * H)‖ ^ 2 =
      ∑ r' ∈ range (q * H), ‖G r'‖ ^ 2 := by
    rw [← sum_product']
    refine sum_nbij' (fun p : ℕ × ℕ => p.1 + p.2 * H) (fun r' => (r' % H, r' / H))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rcases mem_product.mp hp with ⟨hr, hc⟩
      rw [mem_range] at hr hc ⊢
      have hmul : (p.2 + 1) * H ≤ q * H := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hc)
      linarith
    · intro r' hr'
      rw [mem_range] at hr'
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt r' (by omega)), ?_⟩
      rw [mem_range]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mpr (by simpa [mul_comm] using hr')
    · intro p hp
      rcases mem_product.mp hp with ⟨hr, _⟩
      rw [mem_range] at hr
      exact Prod.ext
        (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])
        (by simp [Nat.add_mul_div_right _ _ (by omega : 0 < H), Nat.div_eq_of_lt hr])
    · intro r' _; exact Nat.mod_add_div' r' H
  calc ∑ r ∈ range H, ‖∑ c ∈ range q, ζ c * G (r + c * H)‖ ^ 2
      ≤ ∑ r ∈ range H, (q : ℝ) * ∑ c ∈ range q, ‖G (r + c * H)‖ ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        have htri : ‖∑ c ∈ range q, ζ c * G (r + c * H)‖ ≤
            ∑ c ∈ range q, ‖G (r + c * H)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun c _ => by
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_right (hζ c) (norm_nonneg (G (r + c * H))))
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
          simpa using sq_sum_le_card_mul_sum_sq (s := range q) (f := fun c => ‖G (r + c * H)‖))
    _ = (q : ℝ) * ∑ r ∈ range H, ∑ c ∈ range q, ‖G (r + c * H)‖ ^ 2 := by rw [← mul_sum]
    _ = (q : ℝ) * ∑ r' ∈ range (q * H), ‖G r'‖ ^ 2 := by rw [hdouble]

lemma orthogonal_gcd_split {M : ℕ} (hM : 1 ≤ M) (F : ℕ → ℝ) :
    ∑ r ∈ range M, F r =
      ∑ g ∈ M.divisors, ∑ r ∈ (range M).filter (fun r => Nat.gcd r M = g), F r := by
  symm
  exact sum_fiberwise_of_maps_to
    (fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r M, by omega⟩) F

/-! ### Section 3: Ramare identity and shared-prime coprimality -/

lemma shared_det_coprime {H a b m n r s : ℕ}
    (hab : a.Coprime b) (haH : a.Coprime H) (hbH : b.Coprime H)
    (hdet : (b * m * n : ℤ) - (a * r * s : ℤ) = (H : ℤ) * ((b : ℤ) - (a : ℤ))) :
    b.Coprime s ∧ a.Coprime n := by
  constructor
  · refine Nat.coprime_of_dvd fun p hp hpb hps => ?_
    have hpZ : (p : ℤ) ∣ (H : ℤ) * (a : ℤ) := by
      have heq : (H : ℤ) * (a : ℤ) = (H : ℤ) * (b : ℤ) - ((b * m * n : ℤ) - (a * r * s : ℤ)) := by
        linarith
      rw [heq]
      refine dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpb) _) ?_
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hps) _)
    have hpHa : p ∣ H * a := Int.natCast_dvd_natCast.mp (by simpa using hpZ)
    rcases hp.dvd_mul.mp hpHa with hpH | hpa
    · exact hp.not_dvd_one (hbH.gcd_eq_one ▸ Nat.dvd_gcd hpb hpH)
    · exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  · refine Nat.coprime_of_dvd fun p hp hpa hpn => ?_
    have hpZ : (p : ℤ) ∣ (H : ℤ) * (b : ℤ) := by
      have heq : (H : ℤ) * (b : ℤ) = (H : ℤ) * (a : ℤ) + ((b * m * n : ℤ) - (a * r * s : ℤ)) := by
        linarith
      rw [heq]
      refine dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpa) _) ?_
      exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpa) _) _)
    have hpHb : p ∣ H * b := Int.natCast_dvd_natCast.mp (by simpa using hpZ)
    rcases hp.dvd_mul.mp hpHb with hpH | hpb
    · exact hp.not_dvd_one (haH.gcd_eq_one ▸ Nat.dvd_gcd hpa hpH)
    · exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

private lemma nat_prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (v : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ v) :
    (∏ i ∈ s, f i) ∣ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop a (mem_insert_self a s) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    refine hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) ?_
    exact ih (fun i hi j hj hne => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
      (fun i hi => hdvd i (mem_insert_of_mem hi))

lemma ramare_active_indicator {k : ℕ} (pool : Fin k → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ pool i, p.Prime)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (pool i₁) (pool i₂))
    (v : ℕ) (_hv : 1 ≤ v) (hsqfree_pool : ∀ i, ∀ p ∈ pool i, ¬ p ^ 2 ∣ v) :
    let ω : Fin k → ℕ → ℕ := fun i n => ((pool i).filter (fun p => p ∣ n)).card
    let A_set : Finset ℕ := (Fintype.piFinset pool).image (fun tup => ∏ i : Fin k, tup i)
    (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℝ) else 0) =
      ∑ a ∈ A_set.filter (fun a => a ∣ v),
        (1 : ℝ) / ((∏ i : Fin k, (1 + ω i (v / a)) : ℕ) : ℝ) := by
  classical
  intro ω A_set
  have hinj : Set.InjOn (fun tup : Fin k → ℕ => ∏ i : Fin k, tup i)
      (Fintype.piFinset pool : Set (Fin k → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₁)
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp ht₂)
    funext i
    have hpr := hprime i (t₁ i) (h1 i)
    have hdvd : t₁ i ∣ ∏ j : Fin k, t₂ j := by
      have hdv1 : t₁ i ∣ ∏ j : Fin k, t₁ j := Finset.dvd_prod_of_mem t₁ (mem_univ i)
      dsimp only at heq
      rwa [heq] at hdv1
    obtain ⟨j, _, hj⟩ := nat_prime_dvd_finset_prod hpr hdvd
    have heq_p : t₁ i = t₂ j := (((hprime j (t₂ j) (h2 j)).dvd_iff_eq hpr.ne_one).mp hj).symm
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (h1 i) (heq_p ▸ h2 j)
    subst hij; exact heq_p
  have hω_shift : ∀ tup ∈ Fintype.piFinset pool, (∏ i, tup i) ∣ v →
      ∀ i : Fin k, 1 + ω i (v / ∏ j, tup j) = ω i v := by
    intro tup htup hdvd i
    have hmem := Fintype.mem_piFinset.mp htup
    set a := ∏ j : Fin k, tup j
    have ha_pos : 0 < a := Finset.prod_pos fun j _ => (hprime j _ (hmem j)).pos
    have hfilt : (pool i).filter (fun p => p ∣ v / a) =
        ((pool i).filter (fun p => p ∣ v)).erase (tup i) := by
      ext p
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hp, hpq⟩
        have hpv : p ∣ v := dvd_trans hpq (Nat.div_dvd_of_dvd hdvd)
        refine ⟨?_, hp, hpv⟩
        rintro rfl
        have hpa : tup i ∣ a := Finset.dvd_prod_of_mem tup (mem_univ i)
        have hsq : tup i ^ 2 ∣ v := by
          rw [sq, ← Nat.mul_div_cancel' hdvd]
          exact Nat.mul_dvd_mul hpa hpq
        exact hsqfree_pool i (tup i) (hmem i) hsq
      · rintro ⟨hne, hp, hpv⟩
        refine ⟨hp, ?_⟩
        have hpr := hprime i p hp
        have hcop : p.Coprime a := by
          refine Nat.Coprime.prod_right fun j _ => ?_
          have hprj := hprime j (tup j) (hmem j)
          refine (Nat.coprime_primes hpr hprj).mpr ?_
          intro heqp
          by_cases hij : i = j
          · subst hij; exact hne heqp
          · exact Finset.disjoint_left.mp (hdisj i j hij) hp (heqp ▸ hmem j)
        rw [← Nat.mul_div_cancel' hdvd] at hpv
        exact hcop.dvd_of_dvd_mul_left hpv
    dsimp only [ω]
    rw [hfilt, card_erase_of_mem]
    · have hti : tup i ∈ (pool i).filter (fun p => p ∣ v) :=
        mem_filter.mpr ⟨hmem i, dvd_trans (Finset.dvd_prod_of_mem tup (mem_univ i)) hdvd⟩
      have hpos : 1 ≤ ((pool i).filter (fun p => p ∣ v)).card := card_pos.mpr ⟨tup i, hti⟩
      omega
    · exact mem_filter.mpr ⟨hmem i, dvd_trans (Finset.dvd_prod_of_mem tup (mem_univ i)) hdvd⟩
  have hA_filt : A_set.filter (fun a => a ∣ v) =
      (Fintype.piFinset (fun i => (pool i).filter (fun p => p ∣ v))).image (fun tup => ∏ i, tup i) := by
    ext a
    simp only [A_set, mem_filter, mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨tup, htup, rfl⟩, hdvd⟩
      exact ⟨tup, fun i => ⟨htup i, dvd_trans (Finset.dvd_prod_of_mem tup (mem_univ i)) hdvd⟩, rfl⟩
    · rintro ⟨tup, htup, rfl⟩
      refine ⟨⟨tup, fun i => (htup i).1, rfl⟩, ?_⟩
      refine nat_prod_dvd_of_coprime univ tup v ?_ fun i _ => (htup i).2
      intro i₁ _ i₂ _ hne
      have hp1 := (htup i₁).1
      have hp2 := (htup i₂).1
      refine (Nat.coprime_primes (hprime i₁ _ hp1) (hprime i₂ _ hp2)).mpr ?_
      intro heq; exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne) hp1 (heq ▸ hp2)
  have hsub : Fintype.piFinset (fun i => (pool i).filter (fun p => p ∣ v)) ⊆ Fintype.piFinset pool := by
    intro tup htup
    rw [Fintype.mem_piFinset] at htup ⊢
    exact fun i => (mem_filter.mp (htup i)).1
  rw [hA_filt, sum_image (hinj.mono hsub)]
  have hconst : ∀ tup ∈ Fintype.piFinset (fun i => (pool i).filter (fun p => p ∣ v)),
      (1 : ℝ) / ((∏ i : Fin k, (1 + ω i (v / ∏ j, tup j)) : ℕ) : ℝ) =
      (1 : ℝ) / ((∏ i : Fin k, ω i v : ℕ) : ℝ) := by
    intro tup htup
    have hdvd : (∏ j : Fin k, tup j) ∣ v := by
      have ha : (∏ j, tup j) ∈ A_set.filter (fun a => a ∣ v) := by
        rw [hA_filt]; exact mem_image.mpr ⟨tup, htup, rfl⟩
      exact (mem_filter.mp ha).2
    congr 2; exact prod_congr rfl fun i _ => hω_shift tup (hsub htup) hdvd i
  rw [sum_congr rfl hconst, sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  by_cases hall : ∀ i : Fin k, 1 ≤ ω i v
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    have hpos : (0 : ℝ) < ((∏ i : Fin k, ω i v : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ => hall i)
    field_simp [hpos.ne']
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : ω i₀ v = 0 := by omega
    have hprod0 : ∏ i : Fin k, ω i v = 0 := Finset.prod_eq_zero (mem_univ i₀) hzero
    simp [hprod0]

end ChowlaBoxRamare
end

-- ==================== chowla_pool_typeI.lean ====================
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

namespace ChowlaPoolTypeI

/-! ### Part 1: Prime pools `poolH`, Mertens bounds via `qeg`, and `PrimePoolData` -/

noncomputable def poolBound (ε : ℝ) (H j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)

noncomputable def poolB (ε : ℝ) (H : ℕ) : ℕ :=
  ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊

noncomputable def poolH (ε : ℝ) (H j : ℕ) : Finset ℕ :=
  (Ioc ⌊Real.exp (poolBound ε H j)⌋₊ ⌊Real.exp (2 * poolBound ε H j)⌋₊).filter
    (fun p => p.Prime ∧ ¬ p ∣ H)

def hitH (ε : ℝ) (H j n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
    Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8))) ∧
    p ∣ n

lemma hitH_iff_exists_poolH (ε : ℝ) (H j n : ℕ) :
    hitH ε H j n ↔ ∃ p ∈ poolH ε H j, p ∣ n := by
  unfold hitH poolH poolBound
  constructor
  · rintro ⟨p, hp, hnd, hlt, hle, hdvd⟩
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hp, hnd⟩, hdvd⟩
    · exact Nat.floor_lt (Real.exp_nonneg _) |>.mpr hlt
    · exact Nat.le_floor hle
  · rintro ⟨p, hp, hdvd⟩
    rcases mem_filter.mp hp with ⟨hI, hpr, hnd⟩
    rcases mem_Ioc.mp hI with ⟨hlo, hhi⟩
    refine ⟨p, hpr, hnd, ?_, ?_, hdvd⟩
    · exact (Nat.floor_lt (Real.exp_nonneg _)).mp hlo
    · exact (Nat.le_floor_iff (Real.exp_nonneg _)).mp hhi

lemma poolBound_ge_lo {ε : ℝ} (_hε0 : 0 < ε) {H : ℕ} (hH : 4 ≤ H) (j : ℕ) :
    (Real.log (H : ℝ)) ^ (ε / 8) ≤ poolBound ε H j := by
  unfold poolBound
  have hL : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hnn : 0 ≤ (Real.log (H : ℝ)) ^ (ε / 8) := Real.rpow_nonneg hL _
  nlinarith

lemma poolBound_le_hi {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℕ} (hH : 16 ≤ H)
    {j : ℕ} (hj : j < poolB ε H) :
    2 * poolBound ε H j ≤ (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8) := by
  set L : ℝ := Real.log (H : ℝ)
  have hL_gt1 : 1 < L := by
    have he : Real.exp 1 < (H : ℝ) := by
      have hH16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < L := Real.log_lt_log (Real.exp_pos 1) he
  have hL_pos : 0 < L := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj1 : (j + 1 : ℕ) ≤ poolB ε H := Nat.succ_le_of_lt hj
  have hfl : ((j + 1 : ℕ) : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
    (Nat.cast_le.mpr hj1).trans (Nat.floor_le (by
      have := Real.log_nonneg hL_gt1.le
      have : 0 ≤ 1 / 2 - ε / 4 := by linarith
      positivity))
  have h2pow : (2 : ℝ) ^ (j + 1) ≤ L ^ (1 / 2 - ε / 4) := by
    have hmul : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L :=
      (le_div_iff₀ hlog2_pos).mp hfl
    have hlhs : Real.log ((2 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (j + 1)
    have hrhs : Real.log (L ^ (1 / 2 - ε / 4)) = (1 / 2 - ε / 4) * Real.log L :=
      Real.log_rpow hL_pos _
    have hexp := Real.exp_le_exp.mpr (by linarith : Real.log ((2 : ℝ) ^ (j + 1)) ≤ Real.log (L ^ (1 / 2 - ε / 4)))
    rwa [Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos hL_pos _)] at hexp
  unfold poolBound
  calc 2 * ((2 : ℝ) ^ j * L ^ (ε / 8))
      = (2 : ℝ) ^ (j + 1) * L ^ (ε / 8) := by rw [pow_succ']; ring
    _ ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) :=
        mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hL_pos.le _)
    _ = L ^ (1 / 2 - ε / 8) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring

lemma poolH_mem_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℕ} (hH : 16 ≤ H)
    {j : ℕ} (hj : j < poolB ε H) {p : ℕ} (hp : p ∈ poolH ε H j) :
    p.Prime ∧ p.Coprime H ∧
      Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8)) := by
  rcases mem_filter.mp hp with ⟨hI, hpr, hnd⟩
  rcases mem_Ioc.mp hI with ⟨hlo, hhi⟩
  have hlt : Real.exp (poolBound ε H j) < (p : ℝ) := (Nat.floor_lt (Real.exp_nonneg _)).mp hlo
  have hle : (p : ℝ) ≤ Real.exp (2 * poolBound ε H j) := (Nat.le_floor_iff (Real.exp_nonneg _)).mp hhi
  refine ⟨hpr, hpr.coprime_iff_not_dvd.mpr hnd, ?_, ?_⟩
  · exact lt_of_le_of_lt (Real.exp_le_exp.mpr (poolBound_ge_lo hε0 (by omega) j)) hlt
  · exact hle.trans (Real.exp_le_exp.mpr (poolBound_le_hi hε0 hε1 hH hj))

lemma poolH_disjoint {ε : ℝ} {H : ℕ} (hH : 4 ≤ H) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (poolH ε H j₁) (poolH ε H j₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have hI₁ := mem_Ioc.mp (mem_filter.mp hp₁).1
  have hI₂ := mem_Ioc.mp (mem_filter.mp hp₂).1
  have hL_nn : 0 ≤ (Real.log (H : ℝ)) ^ (ε / 8) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))) _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : 2 * poolBound ε H j₁ ≤ poolBound ε H j₂ := by
      unfold poolBound
      have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      rw [pow_succ'] at hpow
      nlinarith
    have hfl := Nat.floor_mono (Real.exp_le_exp.mpr hstep)
    omega
  · have hstep : 2 * poolBound ε H j₂ ≤ poolBound ε H j₁ := by
      unfold poolBound
      have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      rw [pow_succ'] at hpow
      nlinarith
    have hfl := Nat.floor_mono (Real.exp_le_exp.mpr hstep)
    omega

private lemma card_primeFactors_le_two_log_local (H : ℕ) (hH : 4 ≤ H) :
    (H.primeFactors.card : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have h2pow : 2 ^ H.primeFactors.card ≤ H := by
    calc 2 ^ H.primeFactors.card
        = ∏ _p ∈ H.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ H.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ H := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd H)
  have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : ((2 : ℝ) ^ H.primeFactors.card) ≤ (H : ℝ))
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
  nlinarith

lemma exp_rpow_beats_poly {C α c β : ℝ} (_hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let N : ℕ := ⌈max α 0 / β⌉₊ + 1
  have hN_ge : max α 0 + β ≤ β * (N : ℝ) := by
    have h1 := Nat.le_ceil (max α 0 / β)
    have h2 : max α 0 ≤ β * (⌈max α 0 / β⌉₊ : ℝ) := (div_le_iff₀' hβ).mp h1
    dsimp only [N]; push_cast; nlinarith
  have hexp_ge : ∀ L : ℝ, 1 ≤ L → (c * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * L ^ β) := fun L hL => by
    have hu : 0 ≤ c * L ^ β := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    exact (Finset.single_le_sum (f := fun m => (c * L ^ β) ^ m / (m.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg hu (N + 1))
  let K : ℝ := max 1 (C * (N.factorial : ℝ) / c ^ N)
  let L₀ : ℝ := max 4 (K ^ (1 / β))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left 4 _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKL : K ≤ L ^ β := by
    have h1 : K ^ (1 / β) ≤ L := (le_max_right 4 _).trans hL
    have hKpos : 0 ≤ K := by positivity
    calc K = (K ^ (1 / β)) ^ β := by rw [← Real.rpow_mul hKpos, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hKpos _) h1 hβ.le
  have hCN : C * (N.factorial : ℝ) ≤ c ^ N * L ^ β := by
    have h1 : C * (N.factorial : ℝ) / c ^ N ≤ K := le_max_right _ _
    have h2 := (div_le_iff₀ (pow_pos hc N)).mp (h1.trans hKL)
    linarith
  have hpow : L ^ max α 0 * L ^ β ≤ (L ^ β) ^ N := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hα : L ^ α ≤ L ^ max α 0 := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hmain : C * L ^ α ≤ (c * L ^ β) ^ N / (N.factorial : ℝ) := by
    rw [le_div_iff₀ hNfac_pos, mul_pow]
    calc C * L ^ α * (N.factorial : ℝ)
        = (C * (N.factorial : ℝ)) * L ^ α := by ring
      _ ≤ (c ^ N * L ^ β) * L ^ max α 0 :=
          mul_le_mul hCN hα (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = c ^ N * (L ^ max α 0 * L ^ β) := by ring
      _ ≤ c ^ N * (L ^ β) ^ N := mul_le_mul_of_nonneg_left hpow (pow_nonneg hc.le N)
  exact hmain.trans (hexp_ge L hL1)

lemma poolH_mertens (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ H_m : ℕ, 16 ≤ H_m ∧ ∀ H : ℕ, H_m ≤ H → ∀ j : ℕ,
      (1 / 8 : ℝ) ≤ (∑ p ∈ poolH ε H j, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ poolH ε H j, (1 : ℝ) / (p : ℝ)) ≤ 3 := by
  obtain ⟨y₀, hy₀16, hqeg⟩ := GoldbachTypeI.qeg (Θ := 1 / 2) (by norm_num) (by norm_num) hGRH
  obtain ⟨L₁, _, hL₁⟩ := exp_rpow_beats_poly (C := max (64 : ℝ) (2 * (y₀ : ℝ) + 64))
    (α := 1) (c := 1) (β := ε / 8) (by positivity) (by norm_num) (by positivity)
  let H_m : ℕ := max 16 (⌈Real.exp L₁⌉₊ + 1)
  refine ⟨H_m, le_max_left _ _, fun H hH j => ?_⟩
  have hH16 : 16 ≤ H := (le_max_left _ _).trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : L₁ ≤ Real.log (H : ℝ) := by
    have h1 : Real.exp L₁ ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₁⌉₊ ≤ H by
        have := (le_max_right 16 _).trans hH; omega))
    calc L₁ = Real.log (Real.exp L₁) := (Real.log_exp L₁).symm
      _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos L₁) h1
  set L : ℝ := Real.log (H : ℝ)
  have hL4 : 4 ≤ L := by linarith [hL_ge, (show 4 ≤ L₁ by linarith [‹4 ≤ L₁›])]
  have hexp_big : max (64 : ℝ) (2 * (y₀ : ℝ) + 64) * L ≤ Real.exp (L ^ (ε / 8)) := by
    have := hL₁ L hL_ge
    simpa only [Real.rpow_one, one_mul] using this
  set u : ℝ := Real.exp (poolBound ε H j)
  have hu_ge : Real.exp (L ^ (ε / 8)) ≤ u :=
    Real.exp_le_exp.mpr (poolBound_ge_lo hε0 (by omega) j)
  set y : ℕ := ⌊u⌋₊
  have hy_ge : (y₀ : ℝ) ≤ (y : ℝ) ∧ (48 : ℝ) ≤ (y : ℝ) ∧ 16 * (2 * L) ≤ (y : ℝ) := by
    have hfl : u - 1 < (y : ℝ) := by linarith [Nat.lt_floor_add_one u]
    have h1 : 64 * L ≤ u := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans (hexp_big.trans hu_ge)
    have h2 : (2 * (y₀ : ℝ) + 64) * L ≤ u :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans (hexp_big.trans hu_ge)
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [show (0 : ℝ) ≤ (y₀ : ℝ) by positivity]
    · nlinarith
    · nlinarith
  have hy_y0 : y₀ ≤ y := by exact_mod_cast hy_ge.1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith [hy_ge.2.1]
  have hu2_eq : Real.exp (2 * poolBound ε H j) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hy2_le : y ^ 2 ≤ ⌊Real.exp (2 * poolBound ε H j)⌋₊ := by
    rw [hu2_eq]
    refine Nat.le_floor ?_
    have hyu : (y : ℝ) ≤ u := Nat.floor_le (Real.exp_nonneg _)
    exact_mod_cast pow_le_pow_left₀ (Nat.cast_nonneg y) hyu 2
  have hfl2_le : ⌊Real.exp (2 * poolBound ε H j)⌋₊ ≤ y ^ 2 + 2 * y + 1 := by
    rw [hu2_eq]
    have hu_lt : u < (y : ℝ) + 1 := Nat.lt_floor_add_one u
    have hu2_lt : u ^ 2 < ((y + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Real.exp_nonneg (poolBound ε H j)]
    have hlt_nat : ⌊u ^ 2⌋₊ < (y + 1) ^ 2 :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hu2_lt)
    nlinarith
  have hq := hqeg y hy_y0
  constructor
  · have hsub : (Ioc y (y ^ 2)).filter Nat.Prime ⊆
        poolH ε H j ∪ H.primeFactors := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hI, hpr⟩
      by_cases hd : p ∣ H
      · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hI).1, (mem_Ioc.mp hI).2.trans hy2_le⟩, hpr, hd⟩)
    have hsub_sum : ∑ p ∈ (Ioc y (y ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ poolH ε H j, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ ((Ioc y (y ^ 2)).filter Nat.Prime).filter (fun p => p ∣ H), (1 : ℝ) / (p : ℝ) := by
      rw [← sum_filter_add_sum_filter_not ((Ioc y (y ^ 2)).filter Nat.Prime) (fun p => ¬ p ∣ H)]
      refine add_le_add ?_ (le_of_eq (sum_congr (by ext p; simp) fun _ _ => rfl))
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      rcases mem_filter.mp hp with ⟨hp1, hnd⟩
      rcases mem_filter.mp hp1 with ⟨hI, hpr⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hI).1, (mem_Ioc.mp hI).2.trans hy2_le⟩, hpr, hnd⟩
    have hH_err : ∑ p ∈ ((Ioc y (y ^ 2)).filter Nat.Prime).filter (fun p => p ∣ H), (1 : ℝ) / (p : ℝ) ≤ 1 / 8 := by
      calc ∑ p ∈ ((Ioc y (y ^ 2)).filter Nat.Prime).filter (fun p => p ∣ H), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ ((Ioc y (y ^ 2)).filter Nat.Prime).filter (fun p => p ∣ H), (1 : ℝ) / (y : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp_gt : y < p := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
            exact one_div_le_one_div_of_le hy_pos (by exact_mod_cast hp_gt.le)
        _ = ((((Ioc y (y ^ 2)).filter Nat.Prime).filter (fun p => p ∣ H)).card : ℝ) * (1 / (y : ℝ)) := by simp
        _ ≤ (H.primeFactors.card : ℝ) * (1 / (y : ℝ)) := by
            gcongr
            intro p hp
            exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2, by omega⟩
        _ ≤ (2 * L) * (1 / (y : ℝ)) := by
            gcongr; exact card_primeFactors_le_two_log_local H (by omega)
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_iff₀ hy_pos]
            linarith [hy_ge.2.2]
    linarith [hq.1, hsub_sum, hH_err]
  · have hsub : poolH ε H j ⊆ (Ioc y (y ^ 2)).filter Nat.Prime ∪ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hI, hpr, _⟩
      rcases mem_Ioc.mp hI with ⟨hlo, hhi⟩
      by_cases hle : p ≤ y ^ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hle⟩, hpr⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hhi.trans hfl2_le⟩)
    have htail : ∑ p ∈ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have hy2pos : (0 : ℝ) < ((y ^ 2 : ℕ) : ℝ) := by
        have hy_nat : 0 < y ^ 2 := pow_pos (by omega) 2
        exact_mod_cast hy_nat
      calc ∑ p ∈ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / ((y ^ 2 : ℕ) : ℝ) :=
            sum_le_sum fun p hp => one_div_le_one_div_of_le hy2pos (by exact_mod_cast (mem_Ioc.mp hp).1.le)
        _ = ((Ioc (y ^ 2) (y ^ 2 + 2 * y + 1)).card : ℝ) * (1 / ((y ^ 2 : ℕ) : ℝ)) := by simp
        _ = ((2 * y + 1 : ℕ) : ℝ) / ((y ^ 2 : ℕ) : ℝ) := by
            rw [Nat.card_Ioc, show y ^ 2 + 2 * y + 1 - y ^ 2 = 2 * y + 1 by omega, mul_one_div]
        _ ≤ 1 := by
            rw [div_le_one hy2pos]; push_cast; nlinarith [hy_ge.2.1]
    calc ∑ p ∈ poolH ε H j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Ioc y (y ^ 2)).filter Nat.Prime ∪ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (∑ p ∈ (Ioc y (y ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / (p : ℝ) := by
          have h1 := Finset.sum_union_inter (s₁ := (Ioc y (y ^ 2)).filter Nat.Prime)
            (s₂ := Ioc (y ^ 2) (y ^ 2 + 2 * y + 1)) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
          have h2 : 0 ≤ ∑ p ∈ (Ioc y (y ^ 2)).filter Nat.Prime ∩ Ioc (y ^ 2) (y ^ 2 + 2 * y + 1), (1 : ℝ) / (p : ℝ) :=
            sum_nonneg fun _ _ => by positivity
          linarith
      _ ≤ 2 + 1 := add_le_add hq.2 htail
      _ = 3 := by norm_num

lemma mertens_sum_le (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C_m : ℝ, 4 ≤ C_m ∧ ∀ z : ℕ, 4 ≤ z →
      ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        4 * Real.log (Real.log (z : ℝ)) + C_m := by
  obtain ⟨y₀, hy₀16, hqeg⟩ := GoldbachTypeI.qeg (Θ := 1 / 2) (by norm_num) (by norm_num) hGRH
  let C_m : ℝ := (y₀ : ℝ) + 12
  have hCm4 : 4 ≤ C_m := by
    dsimp [C_m]
    have : (16 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀16
    linarith
  refine ⟨C_m, hCm4, fun z hz => ?_⟩
  let m : ℕ := Nat.log 2 (Nat.log 2 z + 1) + 2
  have hshell : ∀ r : ℕ,
      ∑ p ∈ (Ioc y₀ (y₀ ^ (2 ^ r))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * (r : ℝ) := by
    intro r
    induction r with
    | zero => simp [Finset.Ioc_eq_empty_of_le]
    | succ k ih =>
      set u : ℕ := y₀ ^ (2 ^ k)
      have hu_ge : y₀ ≤ u := by
        dsimp [u]; exact Nat.le_self_pow (by positivity) y₀
      have hu2 : y₀ ^ (2 ^ (k + 1)) = u ^ 2 := by
        dsimp [u]; rw [pow_succ, pow_mul]
      have hsplit : (Ioc y₀ (u ^ 2)).filter Nat.Prime =
          (Ioc y₀ u).filter Nat.Prime ∪ (Ioc u (u ^ 2)).filter Nat.Prime := by
        ext p; simp only [mem_filter, mem_Ioc, mem_union]
        have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num) u
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hpu : p ≤ u
          · exact Or.inl ⟨⟨h1, hpu⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
      have hdisj : Disjoint ((Ioc y₀ u).filter Nat.Prime) ((Ioc u (u ^ 2)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (mem_Ioc.mp (mem_filter.mp h1).1).2
        have := (mem_Ioc.mp (mem_filter.mp h2).1).1
        omega
      rw [hu2, hsplit, sum_union hdisj]
      have hstep := (hqeg u hu_ge).2
      push_cast
      linarith
  have hz_le : z ≤ y₀ ^ (2 ^ m) := by
    have h1 : Nat.log 2 z + 1 < 2 ^ m := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 z + 1)
      have hle : 2 ^ (Nat.log 2 (Nat.log 2 z + 1) + 1) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [m]; omega)
      omega
    have h2 : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
    have h3 : 2 ^ (Nat.log 2 z + 1) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) h1.le
    have h4 : 2 ^ (2 ^ m) ≤ y₀ ^ (2 ^ m) := Nat.pow_le_pow_left (by omega) _
    omega
  have hsub : (Icc 1 z).filter Nat.Prime ⊆ Icc 1 y₀ ∪ (Ioc y₀ (y₀ ^ (2 ^ m))).filter Nat.Prime := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hI, hpr⟩
    rcases mem_Icc.mp hI with ⟨h1, h2⟩
    by_cases hpy : p ≤ y₀
    · exact mem_union_left _ (mem_Icc.mpr ⟨h1, hpy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h2.trans hz_le⟩, hpr⟩)
  have hlow : ∑ p ∈ Icc 1 y₀, (1 : ℝ) / (p : ℝ) ≤ (y₀ : ℝ) := by
    calc ∑ p ∈ Icc 1 y₀, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ Icc 1 y₀, (1 : ℝ) :=
          sum_le_sum fun p hp => div_le_one_of_le₀ (by exact_mod_cast (mem_Icc.mp hp).1) (Nat.cast_nonneg p)
      _ = (y₀ : ℝ) := by simp
  have hm_le : (m : ℝ) ≤ 2 * Real.log (Real.log (z : ℝ)) + 6 := by
    have hzR : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hlogz : 1 ≤ Real.log (z : ℝ) := by
      have he : Real.exp 1 ≤ (z : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have h1 : (Nat.log 2 z : ℝ) ≤ Real.log (z : ℝ) / Real.log 2 := by
      have hpow : ((2 ^ Nat.log 2 z : ℕ) : ℝ) ≤ (z : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      exact (le_div_iff₀ (by linarith)).mpr hl
    have h1' : ((Nat.log 2 z + 1 : ℕ) : ℝ) ≤ 3 * Real.log (z : ℝ) := by
      push_cast
      have : Real.log (z : ℝ) / Real.log 2 ≤ 2 * Real.log (z : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h2 : (Nat.log 2 (Nat.log 2 z + 1) : ℝ) ≤ Real.log (3 * Real.log (z : ℝ)) / Real.log 2 := by
      have hpow : ((2 ^ Nat.log 2 (Nat.log 2 z + 1) : ℕ) : ℝ) ≤ ((Nat.log 2 z + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) (hpow.trans h1')
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      exact (le_div_iff₀ (by linarith)).mpr hl
    have h3 : Real.log (3 * Real.log (z : ℝ)) / Real.log 2 ≤ 2 * Real.log (Real.log (z : ℝ)) + 4 := by
      rw [Real.log_mul (by norm_num) (by linarith), div_le_iff₀ (by linarith)]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_gt_d9]
        calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3e
          _ = 2 := Real.log_exp 2
      have hll_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := Real.log_nonneg hlogz
      nlinarith
    dsimp [m]; push_cast; linarith
  calc ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ Icc 1 y₀ ∪ (Ioc y₀ (y₀ ^ (2 ^ m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (∑ p ∈ Icc 1 y₀, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Ioc y₀ (y₀ ^ (2 ^ m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        have h1 := Finset.sum_union_inter (s₁ := Icc 1 y₀)
          (s₂ := (Ioc y₀ (y₀ ^ (2 ^ m))).filter Nat.Prime) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have h2 : 0 ≤ ∑ p ∈ Icc 1 y₀ ∩ (Ioc y₀ (y₀ ^ (2 ^ m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        linarith
    _ ≤ (y₀ : ℝ) + 2 * (m : ℝ) := add_le_add hlow (hshell m)
    _ ≤ 4 * Real.log (Real.log (z : ℝ)) + C_m := by dsimp [C_m]; linarith

/-! ### Part 2: `PrimePoolData k` construction from `J ∈ (range B).powersetCard (3 * k)` -/

def pickActiveIdx (J : Finset ℕ) (k : ℕ) (hJ : J.card = 3 * k) (i : Fin k) : ℕ :=
  (J.sort (· ≤ ·))[3 * i.1]'(by rw [Finset.length_sort, hJ]; omega)

lemma pickActiveIdx_mem {J : Finset ℕ} {k : ℕ} (hJ : J.card = 3 * k) (i : Fin k) :
    pickActiveIdx J k hJ i ∈ J := by
  have hmem : pickActiveIdx J k hJ i ∈ J.sort (· ≤ ·) := List.getElem_mem _
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

lemma pickActiveIdx_gap {J : Finset ℕ} {k : ℕ} (hJ : J.card = 3 * k) {i₁ i₂ : Fin k}
    (hlt : i₁ < i₂) :
    pickActiveIdx J k hJ i₁ + 3 ≤ pickActiveIdx J k hJ i₂ := by
  let L := J.sort (· ≤ ·)
  have hlen : L.length = 3 * k := by dsimp [L]; rw [Finset.length_sort, hJ]
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hlt_step : ∀ a b : ℕ, (ha : a < L.length) → (hb : b < L.length) → a < b → L[a] < L[b] := by
    intro a b ha hb hab
    have hle := List.pairwise_iff_getElem.mp hpw a b ha hb hab
    have hne : L[a] ≠ L[b] := fun h => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h
      simp at this; omega
    omega
  have h1 := hlt_step (3 * i₁.1) (3 * i₁.1 + 1) (by omega) (by omega) (by omega)
  have h2 := hlt_step (3 * i₁.1 + 1) (3 * i₁.1 + 2) (by omega) (by omega) (by omega)
  have h3 := hlt_step (3 * i₁.1 + 2) (3 * i₂.1) (by omega) (by omega) (by have := hlt; omega)
  unfold pickActiveIdx
  change L[3 * i₁.1]'(by omega) + 3 ≤ L[3 * i₂.1]'(by omega)
  omega

noncomputable def mkPoolData (ε : ℝ) (H k : ℕ) (hH : 4 ≤ H)
    (J : Finset ℕ) (hJ : J.card = 3 * k)
    (hVpos : ∀ i : Fin k, 0 < ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (p : ℝ)) :
    GoldbachQuasiRh.PrimePoolData k where
  pool := fun i => poolH ε H (pickActiveIdx J k hJ i)
  prime_mem := fun i p hp => (mem_filter.mp hp).2.1
  disjoint_pools := fun i₁ i₂ hne => by
    apply poolH_disjoint hH
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pickActiveIdx_gap hJ hlt; omega
    · have := pickActiveIdx_gap hJ hgt; omega
  V := fun i => ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (p : ℝ)
  V_pos := hVpos
  V_mass_le_one := fun i => by
    have hpos := hVpos i
    have hle : ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / ((p : ℝ) + 1) ≤
        ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (p : ℝ) :=
      sum_le_sum fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos
        exact one_div_le_one_div_of_le hp_pos (by linarith)
    calc ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i),
          (1 : ℝ) / ((∑ q ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (q : ℝ)) * ((p : ℝ) + 1))
        = (∑ q ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (q : ℝ))⁻¹ *
          ∑ p ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / ((p : ℝ) + 1) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by rw [one_div, one_div, mul_inv]
      _ ≤ (∑ q ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (q : ℝ))⁻¹ *
          (∑ q ∈ poolH ε H (pickActiveIdx J k hJ i), (1 : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

lemma mkPoolData_lam_sep {ε : ℝ} {H k : ℕ} (hH : 4 ≤ H)
    {J : Finset ℕ} (hJ : J.card = 3 * k) {i₁ i₂ : Fin k} (hlt : i₁ < i₂) :
    8 * poolBound ε H (pickActiveIdx J k hJ i₁) ≤
      poolBound ε H (pickActiveIdx J k hJ i₂) := by
  unfold poolBound
  have hgap := pickActiveIdx_gap hJ hlt
  have hpow : (2 : ℝ) ^ (pickActiveIdx J k hJ i₁ + 3) ≤ (2 : ℝ) ^ pickActiveIdx J k hJ i₂ :=
    pow_le_pow_right₀ (by norm_num) hgap
  have hnn : 0 ≤ (Real.log (H : ℝ)) ^ (ε / 8) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))) _
  rw [pow_add] at hpow
  norm_num at hpow
  nlinarith

/-! ### Part 3: Type I cancellation via Bonferroni + `GoldbachTypeIComp.qkb_comp` -/

private lemma nat_prod_dvd_of_coprime_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (v : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ v) :
    (∏ i ∈ s, f i) ∣ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop a (mem_insert_self a s) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    refine hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) ?_
    exact ih (fun i hi j hj hne => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
      (fun i hi => hdvd i (mem_insert_of_mem hi))

private lemma prod_primes_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {t : Finset ℕ} (ht : t ⊆ P) (v : ℕ) :
    (∏ p ∈ t, p) ∣ v ↔ ∀ p ∈ t, p ∣ v := by
  constructor
  · intro hd p hp; exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hp) hd
  · intro hall
    refine nat_prod_dvd_of_coprime_local t (fun p => p) v ?_ hall
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p (ht hp)) (hP q (ht hq))).mpr hne

private lemma bonferroni_even_local {α : Type*} [DecidableEq α] (S : Finset α) (R : ℕ) :
    |(if S = ∅ then (1 : ℝ) else 0) -
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card| ≤
      ((S.powersetCard (2 * R + 1)).card : ℝ) := by
  have hcard_sum : ∀ m : ℕ,
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ m), (-1 : ℝ) ^ t.card =
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by
    intro m
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := S.powerset.filter (fun t => t.card ≤ m))
      (t := range (m + 1)) (g := Finset.card)
      (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2))
      (fun t => (-1 : ℝ) ^ t.card)).symm
    rw [hfib]
    refine sum_congr rfl fun j hj => ?_
    have hfilt : (S.powerset.filter (fun t => t.card ≤ m)).filter (fun t => t.card = j) =
        S.powersetCard j := by
      ext t; simp only [mem_filter, mem_powerset, mem_powersetCard]
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact ⟨fun ⟨⟨ht, _⟩, hc⟩ => ⟨ht, hc⟩, fun ⟨ht, hc⟩ => ⟨⟨ht, hc ▸ hj'⟩, hc⟩⟩
    rw [hfilt]
    trans ∑ _t ∈ S.powersetCard j, (-1 : ℝ) ^ j
    · refine sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]
    · simp [Finset.card_powersetCard, mul_comm]
  have halt : ∀ n m : ℕ, 1 ≤ n →
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
        (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
    intro n m hn
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      have hpascal : (n.choose (k + 1) : ℝ) =
          ((n - 1).choose k : ℝ) + ((n - 1).choose (k + 1) : ℝ) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.choose_succ_succ]
        push_cast; ring
      rw [hpascal, pow_succ]; ring
  by_cases hS : S = ∅
  · subst hS
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * R) = {∅} := by
      ext t; simp only [mem_filter, mem_powerset, subset_empty, mem_singleton, and_iff_left_iff_imp]
      rintro rfl; simp
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h1, sum_singleton, card_empty, pow_zero, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hS), zero_sub, abs_neg, hcard_sum (2 * R)]
    have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [halt S.card (2 * R) hcard1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), Finset.card_powersetCard]
    have hchoose : (S.card - 1).choose (2 * R) ≤ S.card.choose (2 * R + 1) := by
      by_cases hlt : S.card < 2 * R + 1
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      · have h1 : S.card = (S.card - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.choose_succ_succ]
        omega
    exact_mod_cast hchoose

private lemma card_double_cong_Ioc_le (q r e h N₁ N₂ : ℕ) (_hq : 1 ≤ q) (hr : 1 ≤ r) (he : 1 ≤ e)
    (heH : e.Coprime h) (hbound : q * N₂ < h) :
    (((Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ h - q * m)).card : ℝ) ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((r * e : ℕ) : ℝ) + 1 := by
  by_cases hN : N₁ ≤ N₂
  · by_cases hcop : e.Coprime (q * r)
    · let S := (Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ h - q * m)
      by_cases hne : S.Nonempty
      · obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image S id hne
        have hm₀r : r ∣ m₀ := (mem_filter.mp hm₀).2.1
        have hm₀e : e ∣ h - q * m₀ := (mem_filter.mp hm₀).2.2
        have hm₀I := mem_Ioc.mp (mem_filter.mp hm₀).1
        have hqm₀ : q * m₀ < h := lt_of_le_of_lt (Nat.mul_le_mul_left q hm₀I.2) hbound
        have hre_pos : 0 < r * e := Nat.mul_pos hr he
        have hinj : Set.InjOn (fun m => (m - m₀) / (r * e)) (S : Set ℕ) := by
          intro m₁ h₁ m₂ h₂ heq
          have h1 := mem_filter.mp (Finset.mem_coe.mp h₁)
          have h2 := mem_filter.mp (Finset.mem_coe.mp h₂)
          have hle1 : m₀ ≤ m₁ := hmin m₁ (Finset.mem_coe.mp h₁)
          have hle2 : m₀ ≤ m₂ := hmin m₂ (Finset.mem_coe.mp h₂)
          have hre_dvd : ∀ m, m ∈ S → r * e ∣ m - m₀ := fun m hm => by
            have hmf := mem_filter.mp hm
            have hle : m₀ ≤ m := hmin m hm
            have hqm : q * m < h := lt_of_le_of_lt (Nat.mul_le_mul_left q (mem_Ioc.mp hmf.1).2) hbound
            have hrsub : r ∣ m - m₀ := Nat.dvd_sub hmf.2.1 hm₀r
            obtain ⟨t, ht⟩ := hrsub
            have hsub : (h - q * m₀) - (h - q * m) = q * r * t := by
              have hmul : q * m - q * m₀ = q * (m - m₀) := (Nat.mul_sub q m m₀).symm
              have hqmle := Nat.mul_le_mul_left q hle
              rw [show (h - q * m₀) - (h - q * m) = q * m - q * m₀ by omega, hmul, ht]; ring
            have he_t : e ∣ t := hcop.dvd_of_dvd_mul_left (hsub ▸ Nat.dvd_sub hm₀e hmf.2.2)
            obtain ⟨u, hu⟩ := he_t
            exact ⟨u, by rw [ht, hu]; ring⟩
          have hd1 := hre_dvd m₁ (Finset.mem_coe.mp h₁)
          have hd2 := hre_dvd m₂ (Finset.mem_coe.mp h₂)
          dsimp only at heq
          have eqsub : m₁ - m₀ = m₂ - m₀ := by
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          omega
        have hmaps : Set.MapsTo (fun m => (m - m₀) / (r * e)) (S : Set ℕ)
            (range ((N₂ - N₁) / (r * e) + 1) : Set ℕ) := by
          intro m hm
          have hI := mem_Ioc.mp (mem_filter.mp (Finset.mem_coe.mp hm)).1
          exact Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
        have hcard : S.card ≤ (N₂ - N₁) / (r * e) + 1 := by
          simpa using Finset.card_le_card_of_injOn _ hmaps hinj
        have hdiv : (((N₂ - N₁) / (r * e) : ℕ) : ℝ) ≤ ((N₂ - N₁ : ℕ) : ℝ) / ((r * e : ℕ) : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hre_pos)]; exact_mod_cast Nat.div_mul_le_self (N₂ - N₁) (r * e)
        have hcardR : (S.card : ℝ) ≤ (((N₂ - N₁) / (r * e) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        linarith
      · change (S.card : ℝ) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    · have hempty : (Ioc N₁ N₂).filter (fun m => r ∣ m ∧ e ∣ h - q * m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm ⟨hrm, hedvd⟩
        apply hcop
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg1 : Nat.gcd e (q * r) ∣ e := Nat.gcd_dvd_left e (q * r)
        have hg2 : Nat.gcd e (q * r) ∣ q * r := Nat.gcd_dvd_right e (q * r)
        have hgqm : Nat.gcd e (q * r) ∣ q * m := hg2.trans (Nat.mul_dvd_mul_left q hrm)
        have hqm : q * m ≤ h := (Nat.mul_le_mul_left q (mem_Ioc.mp hm).2).trans hbound.le
        have hgH : Nat.gcd e (q * r) ∣ h := by
          rw [← Nat.sub_add_cancel hqm]
          exact dvd_add (hg1.trans hedvd) hgqm
        have hg_gcd : Nat.gcd e (q * r) ∣ Nat.gcd e h := Nat.dvd_gcd hg1 hgH
        rw [heH.gcd_eq_one] at hg_gcd
        exact Nat.dvd_one.mp hg_gcd
      rw [hempty]; simp; positivity
  · have : Ioc N₁ N₂ = ∅ := Ioc_eq_empty (by omega)
    rw [this]; simp; positivity

private lemma sum_powersetCard_prod_inv_val_le {α : Type*} [DecidableEq α]
    (U : Finset α) (val : α → ℕ) (m : ℕ) :
    ∑ t ∈ U.powersetCard m, (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ) ≤
      (∑ x ∈ U, (1 : ℝ) / (val x : ℝ)) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  induction m generalizing U with
  | zero => simp
  | succ k ih =>
    have hpow_step : (∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) *
          ((k + 1 : ℕ) : ℝ) =
        ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
          ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ) := by
      have h1 : ∑ t ∈ U.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) *
            ((1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) =
          ∑ t ∈ U.powersetCard (k + 1), ∑ a ∈ t, (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ) :=
        sum_congr rfl fun t ht => by rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
      rw [mul_comm, mul_sum, h1, sum_sigma']
      have h2 : ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ) =
          ∑ y ∈ U.sigma (fun a => (U.erase a).powersetCard k),
            ((1 : ℝ) / (val y.1 : ℝ)) * ((1 : ℝ) / ((∏ x ∈ y.2, val x : ℕ) : ℝ)) := by
        simp_rw [mul_sum]; rw [sum_sigma']
      rw [h2]
      refine Finset.sum_nbij' (fun x : Σ _ : Finset α, α => ⟨x.2, x.1.erase x.2⟩)
        (fun y : Σ _ : α, Finset α => ⟨insert y.1 y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, a⟩ hta
        rw [mem_sigma] at hta ⊢
        rcases mem_powersetCard.mp hta.1 with ⟨htU, htc⟩
        refine ⟨htU hta.2, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, htU (mem_of_mem_erase hx)⟩
        · rw [card_erase_of_mem hta.2, htc]; omega
      · rintro ⟨a, u⟩ hau
        rw [mem_sigma] at hau ⊢
        rcases mem_powersetCard.mp hau.2 with ⟨huU, huc⟩
        have hnot : a ∉ u := fun hm => (mem_erase.mp (huU hm)).1 rfl
        refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self a u⟩
        · intro x hx; rcases mem_insert.mp hx with rfl | hxu
          · exact hau.1
          · exact mem_of_mem_erase (huU hxu)
        · rw [card_insert_of_notMem hnot, huc]
      · rintro ⟨t, a⟩ hta; rw [mem_sigma] at hta; exact Sigma.ext (insert_erase hta.2) (heq_of_eq rfl)
      · rintro ⟨a, u⟩ hau; rw [mem_sigma] at hau
        have hnot : a ∉ u := fun hm => (mem_erase.mp ((mem_powersetCard.mp hau.2).1 hm)).1 rfl
        exact Sigma.ext rfl (heq_of_eq (erase_insert hnot))
      · rintro ⟨t, a⟩ hta; rw [mem_sigma] at hta; dsimp only
        rw [← mul_prod_erase t val hta.2, Nat.cast_mul, one_div_mul_one_div]
    calc (∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) *
            (((k + 1).factorial : ℕ) : ℝ)
        = ((∑ t ∈ U.powersetCard (k + 1), (1 : ℝ) / ((∏ x ∈ t, val x : ℕ) : ℝ)) *
            ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ = (∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ)) *
            (k.factorial : ℝ) := by rw [hpow_step]
      _ = ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) *
            ((∑ u ∈ (U.erase a).powersetCard k, (1 : ℝ) / ((∏ x ∈ u, val x : ℕ) : ℝ)) *
              (k.factorial : ℝ)) := by
          rw [sum_mul]; refine sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) * (∑ x ∈ U.erase a, (1 : ℝ) / (val x : ℝ)) ^ k :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (U.erase a)) (by positivity)
      _ ≤ ∑ a ∈ U, ((1 : ℝ) / (val a : ℝ)) * (∑ x ∈ U, (1 : ℝ) / (val x : ℝ)) ^ k :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
              (sum_le_sum_of_subset_of_nonneg (erase_subset a U) fun _ _ _ => by positivity) k)
            (by positivity)
      _ = (∑ a ∈ U, (1 : ℝ) / (val a : ℝ)) ^ (k + 1) := by rw [← sum_mul, pow_succ']

/-- Unified double-avoidance Type I bound via single `Bool × ℕ` Bonferroni + `GoldbachTypeIComp.qkb_comp`. -/
lemma typeI_double_avoid_bound
    {C_qkb : ℝ} (_hCqkb : 1 ≤ C_qkb)
    (hqkb : ∀ q r e h N₁ N₂ : ℕ, 1 ≤ q → 1 ≤ r → 1 ≤ e → 1 ≤ h →
      q.Coprime h → r.Coprime h → e.Coprime h → N₁ ≤ N₂ → q * N₂ < h →
      |∑ m ∈ Ioc N₁ N₂, if r ∣ m ∧ e ∣ h - q * m ∧ m.Coprime h then (moebius (h - q * m) : ℝ) else 0| ≤
        C_qkb * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ (1 / 100 : ℝ) *
          ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 100))
    {P₁ P₂ : Finset ℕ} {q h N₁ N₂ R z : ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime ∧ p.Coprime h)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ p.Coprime h)
    (hq : 1 ≤ q) (hh : 1 ≤ h) (hqH : q.Coprime h)
    (hN : N₁ ≤ N₂) (hbound : q * N₂ < h) (hz : 2 ≤ z)
    (hP₁_le : ∀ p ∈ P₁, p ≤ z) (hP₂_le : ∀ p ∈ P₂, p ≤ z) :
    let U : Finset (Bool × ℕ) := P₁.image (fun p => (false, p)) ∪ P₂.image (fun p => (true, p))
    let T := U.powerset.filter (fun t => t.card ≤ 2 * R)
    |∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
        then (moebius (h - q * m) : ℝ) else 0| ≤
      ((N₂ - N₁ : ℕ) : ℝ) *
        ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
          ((2 * R + 1).factorial : ℝ) +
      ((U.powersetCard (2 * R + 1)).card : ℝ) +
      (T.card : ℝ) * C_qkb *
        ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
        ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) := by
  classical
  intro U T
  let rOf : Finset (Bool × ℕ) → ℕ := fun t => ∏ x ∈ t.filter (fun bp => bp.1 = false), x.2
  let eOf : Finset (Bool × ℕ) → ℕ := fun t => ∏ x ∈ t.filter (fun bp => bp.1 = true), x.2
  have hrOf_mul_eOf : ∀ t : Finset (Bool × ℕ), rOf t * eOf t = ∏ x ∈ t, x.2 := fun t => by
    dsimp only [rOf, eOf]
    have heq : t.filter (fun bp => bp.1 = true) = t.filter (fun bp => ¬ bp.1 = false) := by
      ext ⟨b, p⟩; cases b <;> simp
    rw [heq, Finset.prod_filter_mul_prod_filter_not]
  have ht_props : ∀ t ⊆ U,
      1 ≤ rOf t ∧ 1 ≤ eOf t ∧ (rOf t).Coprime h ∧ (eOf t).Coprime h ∧
      (∀ m : ℕ, (rOf t ∣ m ∧ eOf t ∣ h - q * m) ↔
        ∀ x ∈ t, if x.1 = false then x.2 ∣ m else x.2 ∣ h - q * m) := by
    intro t htU
    have hmem_false : ∀ x ∈ t.filter (fun bp => bp.1 = false), x.2 ∈ P₁ := fun x hx => by
      rcases mem_filter.mp hx with ⟨hxt, hbf⟩
      rcases mem_union.mp (htU hxt) with h1 | h2
      · obtain ⟨p, hp, hpeq⟩ := mem_image.mp h1; cases hpeq; exact hp
      · obtain ⟨p, _, hpeq⟩ := mem_image.mp h2; rw [← hpeq] at hbf; simp at hbf
    have hmem_true : ∀ x ∈ t.filter (fun bp => bp.1 = true), x.2 ∈ P₂ := fun x hx => by
      rcases mem_filter.mp hx with ⟨hxt, hbt⟩
      rcases mem_union.mp (htU hxt) with h1 | h2
      · obtain ⟨p, _, hpeq⟩ := mem_image.mp h1; rw [← hpeq] at hbt; simp at hbt
      · obtain ⟨p, hp, hpeq⟩ := mem_image.mp h2; cases hpeq; exact hp
    refine ⟨Finset.prod_pos fun x hx => (hP₁ _ (hmem_false x hx)).1.pos,
      Finset.prod_pos fun x hx => (hP₂ _ (hmem_true x hx)).1.pos,
      Nat.Coprime.prod_left fun x hx => (hP₁ _ (hmem_false x hx)).2,
      Nat.Coprime.prod_left fun x hx => (hP₂ _ (hmem_true x hx)).2,
      fun m => ?_⟩
    constructor
    · rintro ⟨hrd, hed⟩ x hxt
      cases hb : x.1
      · simp only [↓reduceIte]
        exact dvd_trans (Finset.dvd_prod_of_mem Prod.snd (mem_filter.mpr ⟨hxt, hb⟩)) hrd
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact dvd_trans (Finset.dvd_prod_of_mem Prod.snd (mem_filter.mpr ⟨hxt, hb⟩)) hed
    · intro hall
      constructor
      · refine nat_prod_dvd_of_coprime_local _ Prod.snd m ?_ fun x hx => by
          have h := hall x (mem_filter.mp hx).1
          rwa [(mem_filter.mp hx).2, ite_eq_left] at h
        intro x hx y hy hne
        have hpx := (hP₁ _ (hmem_false x hx)).1
        have hpy := (hP₁ _ (hmem_false y hy)).1
        refine (Nat.coprime_primes hpx hpy).mpr fun heq => hne ?_
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
      · refine nat_prod_dvd_of_coprime_local _ Prod.snd (h - q * m) ?_ fun x hx => by
          have h := hall x (mem_filter.mp hx).1
          rw [(mem_filter.mp hx).2] at h; simpa using h
        intro x hx y hy hne
        have hpx := (hP₂ _ (hmem_true x hx)).1
        have hpy := (hP₂ _ (hmem_true y hy)).1
        refine (Nat.coprime_primes hpx hpy).mpr fun heq => hne ?_
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
  let S : ℕ → Finset (Bool × ℕ) := fun m =>
    U.filter (fun x => if x.1 = false then x.2 ∣ m else x.2 ∣ h - q * m)
  let mainSum : ℝ :=
    ∑ t ∈ T, (-1 : ℝ) ^ t.card *
      ∑ m ∈ Ioc N₁ N₂, if rOf t ∣ m ∧ eOf t ∣ h - q * m ∧ m.Coprime h
        then (moebius (h - q * m) : ℝ) else 0
  have hdiff_le :
      |(∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
          then (moebius (h - q * m) : ℝ) else 0) - mainSum| ≤
        ∑ t ∈ U.powersetCard (2 * R + 1),
          (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ eOf t ∣ h - q * m)).card : ℝ) := by
    have hmain_rew : mainSum =
        ∑ m ∈ Ioc N₁ N₂, (if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) *
          ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card := by
      dsimp only [mainSum]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      trans ∑ t ∈ T, if rOf t ∣ m ∧ eOf t ∣ h - q * m then
          (if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) * (-1 : ℝ) ^ t.card else 0
      · refine sum_congr rfl fun t _ => by
          by_cases h1 : rOf t ∣ m ∧ eOf t ∣ h - q * m
          · by_cases h2 : m.Coprime h <;> simp [h1.1, h1.2, h2, mul_comm]
          · have h1' : ¬ (rOf t ∣ m ∧ eOf t ∣ h - q * m ∧ m.Coprime h) := fun h => h1 ⟨h.1, h.2.1⟩
            simp [h1, h1']
      · rw [← Finset.sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext t; simp only [mem_filter, mem_powerset, T, S]
        constructor
        · rintro ⟨⟨htU, htc⟩, hdvd⟩
          exact ⟨fun x hxt => mem_filter.mpr ⟨htU hxt, (ht_props t htU).2.2.2.2 m |>.mp hdvd x hxt⟩, htc⟩
        · rintro ⟨htS, htc⟩
          have htU : t ⊆ U := fun x hx => (mem_filter.mp (htS hx)).1
          exact ⟨⟨htU, htc⟩, (ht_props t htU).2.2.2.2 m |>.mpr fun x hx => (mem_filter.mp (htS hx)).2⟩
    have hlhs_rew :
        (∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
            then (moebius (h - q * m) : ℝ) else 0) =
        ∑ m ∈ Ioc N₁ N₂, (if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) *
          (if S m = ∅ then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun m _ => ?_
      have hiff : ((∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)) ↔ S m = ∅ := by
        dsimp only [S, U]
        rw [Finset.filter_eq_empty_iff]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          rcases mem_union.mp hx with h1' | h2'
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h1'; simpa using h1 p hp
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2'; simpa using h2 p hp
        · intro hall
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · have := hall (x := (false, p)) (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)); simpa using this
          · have := hall (x := (true, p)) (mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)); simpa using this
      by_cases hc : m.Coprime h
      · by_cases hw : (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
        · have hS0 : S m = ∅ := hiff.mp hw
          simp only [hS0, ↓reduceIte, mul_one]
          split_ifs with h1
          · rfl
          · exact absurd ⟨hc, hw⟩ h1
        · have hne : S m ≠ ∅ := mt hiff.mpr hw
          simp only [hne, ↓reduceIte, mul_zero]
          split_ifs with h1
          · exact absurd h1.2 hw
          · rfl
      · simp [hc]
    rw [hlhs_rew, hmain_rew, ← sum_sub_distrib]
    calc |∑ m ∈ Ioc N₁ N₂, ((if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) *
              (if S m = ∅ then (1 : ℝ) else 0) -
            (if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) *
              ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card)|
        ≤ ∑ m ∈ Ioc N₁ N₂, |(if m.Coprime h then (moebius (h - q * m) : ℝ) else 0) *
            ((if S m = ∅ then (1 : ℝ) else 0) -
              ∑ t ∈ (S m).powerset.filter (fun t => t.card ≤ 2 * R), (-1 : ℝ) ^ t.card)| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun m _ => by congr 1; ring))
      _ ≤ ∑ m ∈ Ioc N₁ N₂, (((S m).powersetCard (2 * R + 1)).card : ℝ) := by
          refine sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have hμ1 : |if m.Coprime h then (moebius (h - q * m) : ℝ) else 0| ≤ 1 := by
            split_ifs
            · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := h - q * m)
            · simp
          exact (mul_le_mul hμ1 (bonferroni_even_local (S m) R) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ∑ t ∈ U.powersetCard (2 * R + 1),
            (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ eOf t ∣ h - q * m)).card : ℝ) := by
          have hcard_eq : ∀ m : ℕ, (((S m).powersetCard (2 * R + 1)).card : ℝ) =
              ∑ t ∈ U.powersetCard (2 * R + 1), if rOf t ∣ m ∧ eOf t ∣ h - q * m then (1 : ℝ) else 0 := fun m => by
            rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext t; simp only [mem_filter, mem_powersetCard, S]
            constructor
            · rintro ⟨htS, htc⟩
              have htU : t ⊆ U := fun x hx => (mem_filter.mp (htS hx)).1
              exact ⟨⟨htU, htc⟩, (ht_props t htU).2.2.2.2 m |>.mpr fun x hx => (mem_filter.mp (htS hx)).2⟩
            · rintro ⟨⟨htU, htc⟩, hdvd⟩
              exact ⟨fun x hx => mem_filter.mpr ⟨htU hx, (ht_props t htU).2.2.2.2 m |>.mp hdvd x hx⟩, htc⟩
          simp_rw [hcard_eq]; rw [sum_comm]
          refine sum_congr rfl fun t _ => by rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have herr_le :
      ∑ t ∈ U.powersetCard (2 * R + 1),
        (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ eOf t ∣ h - q * m)).card : ℝ) ≤
      ((N₂ - N₁ : ℕ) : ℝ) *
        ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
          ((2 * R + 1).factorial : ℝ) +
      ((U.powersetCard (2 * R + 1)).card : ℝ) := by
    have hU_sum : ∑ x ∈ U, (1 : ℝ) / (x.2 : ℝ) =
        (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := by
      dsimp only [U]
      have hdisj : Disjoint (P₁.image (fun p => (false, p))) (P₂.image (fun p => (true, p))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨p₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨p₂, _, h2'⟩ := mem_image.mp h2
        simp at h2'
      rw [sum_union hdisj, sum_image (fun _ _ _ _ h => by simpa using h),
        sum_image (fun _ _ _ _ h => by simpa using h)]
    calc ∑ t ∈ U.powersetCard (2 * R + 1),
            (((Ioc N₁ N₂).filter (fun m => rOf t ∣ m ∧ eOf t ∣ h - q * m)).card : ℝ)
        ≤ ∑ t ∈ U.powersetCard (2 * R + 1),
            (((N₂ - N₁ : ℕ) : ℝ) / ((∏ x ∈ t, x.2 : ℕ) : ℝ) + 1) := by
          refine sum_le_sum fun t ht => ?_
          have htU := (mem_powersetCard.mp ht).1
          have hp := ht_props t htU
          rw [← hrOf_mul_eOf t]
          exact card_double_cong_Ioc_le q (rOf t) (eOf t) h N₁ N₂ hq hp.1 hp.2.1 hp.2.2.2.1 hbound
      _ = ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ t ∈ U.powersetCard (2 * R + 1), (1 : ℝ) / ((∏ x ∈ t, x.2 : ℕ) : ℝ)) +
          ((U.powersetCard (2 * R + 1)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
          congr 1; refine sum_congr rfl fun t _ => by ring
      _ ≤ ((N₂ - N₁ : ℕ) : ℝ) *
            ((∑ x ∈ U, (1 : ℝ) / (x.2 : ℝ)) ^ (2 * R + 1) / ((2 * R + 1).factorial : ℝ)) +
          ((U.powersetCard (2 * R + 1)).card : ℝ) := by
          gcongr; exact sum_powersetCard_prod_inv_val_le U Prod.snd (2 * R + 1)
      _ = _ := by rw [hU_sum]; ring
  have hmain_le :
      |mainSum| ≤ (T.card : ℝ) * C_qkb *
        ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
        ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) := by
    dsimp only [mainSum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ T, |(-1 : ℝ) ^ t.card *
              ∑ m ∈ Ioc N₁ N₂, if rOf t ∣ m ∧ eOf t ∣ h - q * m ∧ m.Coprime h
                then (moebius (h - q * m) : ℝ) else 0|
        ≤ ∑ _t ∈ T, (C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
            ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ)) := by
          refine sum_le_sum fun t ht => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have htU : t ⊆ U := mem_powerset.mp (mem_filter.mp ht).1
          have htc : t.card ≤ 2 * R := (mem_filter.mp ht).2
          have hp := ht_props t htU
          have hqkb_t := hqkb q (rOf t) (eOf t) h N₁ N₂ hq hp.1 hp.2.1 hh hqH hp.2.2.1 hp.2.2.2.1 hN hbound
          have hre_le : ((rOf t : ℝ) * (eOf t : ℝ)) ≤ (z : ℝ) ^ (2 * R) := by
            have hnat : rOf t * eOf t ≤ z ^ (2 * R) := by
              rw [hrOf_mul_eOf t]
              calc ∏ x ∈ t, x.2 ≤ ∏ _x ∈ t, z := Finset.prod_le_prod fun x hx => by
                      rcases mem_union.mp (htU hx) with h1 | h2
                      · obtain ⟨p, hp1, rfl⟩ := mem_image.mp h1; exact hP₁_le p hp1
                      · obtain ⟨p, hp2, rfl⟩ := mem_image.mp h2; exact hP₂_le p hp2
                _ = z ^ t.card := by simp
                _ ≤ z ^ (2 * R) := Nat.pow_le_pow_right (by omega) htc
            exact_mod_cast hnat
          have h2h : ((q * N₂ + h : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show q * N₂ + h ≤ 2 * h by omega)
          have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) + 1 / 100 = 76 / 100 := by
            unfold GoldbachQuasiRh.q0a; norm_num
          rw [hq0a] at hqkb_t
          refine hqkb_t.trans ?_
          have hCnn : 0 ≤ C_qkb := by linarith
          have hmul_le : (q : ℝ) * (rOf t : ℝ) * (eOf t : ℝ) * (h : ℝ) ≤
              (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) := by
            calc (q : ℝ) * (rOf t : ℝ) * (eOf t : ℝ) * (h : ℝ)
                = (q : ℝ) * ((rOf t : ℝ) * (eOf t : ℝ)) * (h : ℝ) := by ring
              _ ≤ (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) := by gcongr
          gcongr
      _ = _ := by simp [mul_assoc]
  have htri : |∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
        then (moebius (h - q * m) : ℝ) else 0| ≤
      |(∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
        then (moebius (h - q * m) : ℝ) else 0) - mainSum| + |mainSum| := by
    have := abs_add_le
      ((∑ m ∈ Ioc N₁ N₂, if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ P₂, ¬ p ∣ h - q * m)
        then (moebius (h - q * m) : ℝ) else 0) - mainSum) mainSum
    simpa only [sub_add_cancel] using this
  linarith [htri, hdiff_le, herr_le, hmain_le]

lemma nat_factorial_ge_div_three_pow (n : ℕ) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · norm_num
    · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hratio : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ 3 := by
        have hstep : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          have h1 := Real.add_one_le_exp (1 / (k : ℝ))
          have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 := by
            push_cast; field_simp [hkR.ne']; ring
          linarith
        calc (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k
            ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) hstep k
          _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by congr 1; field_simp [hkR.ne']
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 1)
          = (((k + 1 : ℕ) : ℝ) / 3) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / 3) ^ k := by
            rw [pow_succ', mul_assoc, ← mul_pow]
            congr 1; congr 1; field_simp [hkR.ne']
        _ ≤ (((k + 1 : ℕ) : ℝ) / 3) * 3 * (k.factorial : ℝ) := by
            have h1 : (((k + 1 : ℕ) : ℝ) / 3) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤
                (((k + 1 : ℕ) : ℝ) / 3) * 3 :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
            exact mul_le_mul h1 ih (by positivity) (by positivity)
        _ = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring

lemma card_powerset_le_of_le {α : Type*} [DecidableEq α] (U : Finset α) (K : ℕ) (hU : 1 ≤ U.card) :
    ((U.powerset.filter (fun t => t.card ≤ K)).card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) * (U.card : ℝ) ^ K := by
  have hdisj : (U.powerset.filter (fun t => t.card ≤ K)) =
      (range (K + 1)).biUnion (fun j => U.powersetCard j) := by
    ext t; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨htU, htc⟩; exact ⟨t.card, by omega, htU, rfl⟩
    · rintro ⟨j, hj, htU, htc⟩; exact ⟨htU, by omega⟩
  have hcard : (U.powerset.filter (fun t => t.card ≤ K)).card ≤
      ∑ j ∈ range (K + 1), (U.powersetCard j).card := by
    rw [hdisj]; exact card_biUnion_le
  have hchoose : ∀ j ≤ K, (U.powersetCard j).card ≤ U.card ^ K := fun j hj => by
    rw [card_powersetCard]
    calc U.card.choose j ≤ U.card ^ j := Nat.choose_le_pow U.card j
      _ ≤ U.card ^ K := Nat.pow_le_pow_right hU hj
  have hsum : ∑ j ∈ range (K + 1), (U.powersetCard j).card ≤ (K + 1) * U.card ^ K := by
    calc ∑ j ∈ range (K + 1), (U.powersetCard j).card
        ≤ ∑ _j ∈ range (K + 1), U.card ^ K := sum_le_sum fun j hj => hchoose j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = (K + 1) * U.card ^ K := by simp
  exact_mod_cast hcard.trans hsum

lemma phiJ_indicator_expand (hit : ℕ → ℕ → Prop) [∀ j, DecidablePred (hit j)]
    (J Avoid : Finset ℕ) (x : ℕ) :
    (if (∀ j ∈ J, hit j x) ∧ (∀ j ∈ Avoid, ¬ hit j x) then (1 : ℝ) else 0) =
      ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card *
        (if ∀ j ∈ J' ∪ Avoid, ¬ hit j x then (1 : ℝ) else 0) := by
  by_cases hmiss : ∀ j ∈ Avoid, ¬ hit j x
  · let M : Finset ℕ := J.filter (fun j => ¬ hit j x)
    have hrhs : (∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card *
          (if ∀ j ∈ J' ∪ Avoid, ¬ hit j x then (1 : ℝ) else 0)) =
        ∑ J' ∈ M.powerset, (-1 : ℝ) ^ J'.card := by
      have hfilt : J.powerset.filter (fun J' => ∀ j ∈ J' ∪ Avoid, ¬ hit j x) = M.powerset := by
        ext J'; simp only [mem_filter, mem_powerset, M]
        constructor
        · rintro ⟨hJ'J, hall⟩ j hj
          exact mem_filter.mpr ⟨hJ'J hj, hall j (mem_union_left _ hj)⟩
        · intro hJ'M
          refine ⟨fun j hj => (mem_filter.mp (hJ'M hj)).1, fun j hj => ?_⟩
          rcases mem_union.mp hj with h1 | h2
          · exact (mem_filter.mp (hJ'M h1)).2
          · exact hmiss j h2
      calc ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card *
              (if ∀ j ∈ J' ∪ Avoid, ¬ hit j x then (1 : ℝ) else 0)
          = ∑ J' ∈ J.powerset, if ∀ j ∈ J' ∪ Avoid, ¬ hit j x then (-1 : ℝ) ^ J'.card else 0 :=
            sum_congr rfl fun J' _ => by split_ifs <;> ring
        _ = ∑ J' ∈ J.powerset.filter (fun J' => ∀ j ∈ J' ∪ Avoid, ¬ hit j x), (-1 : ℝ) ^ J'.card :=
            (Finset.sum_filter _ _).symm
        _ = ∑ J' ∈ M.powerset, (-1 : ℝ) ^ J'.card := by rw [hfilt]
    rw [hrhs]
    have hpow : ∑ J' ∈ M.powerset, (-1 : ℝ) ^ J'.card = if M = ∅ then (1 : ℝ) else 0 := by
      have h1 := Finset.sum_powerset_apply_card (x := M) (f := fun k => (-1 : ℝ) ^ k)
      by_cases hM : M = ∅
      · simp [hM]
      · simp only [hM, ↓reduceIte]
        have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
        have hbinom : ((-1 : ℝ) + (1 : ℝ)) ^ M.card = ∑ J' ∈ M.powerset, (-1 : ℝ) ^ J'.card := by
          rw [add_pow, h1]
          refine sum_congr rfl fun j _ => by simp [mul_comm]
        rw [← hbinom, neg_add_cancel, zero_pow hpos.ne']
    rw [hpow]
    have hM_iff : M = ∅ ↔ ∀ j ∈ J, hit j x := by
      dsimp only [M]; rw [Finset.filter_eq_empty_iff]
      constructor
      · intro h j hj; by_contra hn; exact h hj hn
      · intro h j hj hn; exact hn (h j hj)
    by_cases hhit : ∀ j ∈ J, hit j x
    · have hM0 : M = ∅ := hM_iff.mpr hhit
      simp only [hM0, ↓reduceIte]
      split_ifs with h1
      · rfl
      · exact absurd ⟨hhit, hmiss⟩ h1
    · have hne : M ≠ ∅ := mt hM_iff.mp hhit
      simp only [hne, ↓reduceIte]
      split_ifs with h1
      · exact absurd h1.1 hhit
      · rfl
  · have hlhs : ¬ ((∀ j ∈ J, hit j x) ∧ (∀ j ∈ Avoid, ¬ hit j x)) := fun h => hmiss h.2
    simp only [hlhs, ↓reduceIte]
    symm
    apply sum_eq_zero
    intro J' _
    have hnot : ¬ (∀ j ∈ J' ∪ Avoid, ¬ hit j x) := by
      intro hall
      apply hmiss
      intro j hjA
      exact hall j (mem_union_right _ hjA)
    simp only [hnot, ↓reduceIte, mul_zero]

set_option maxHeartbeats 800000 in
/-- Asymptotic Type I bound for `phiJ (hitH ε H) (poolB ε H) J (h - q * m)` with `z`-rough `m`
and small `g'_sm`-coprimality on `h - q * m`. -/
lemma typeI_phiJ_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A_t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hAt : 1 ≤ A_t) (k : ℕ) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧ ∀ H h : ℕ, H₀ ≤ H → h ∣ H →
      (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (h : ℝ) →
      let L : ℝ := Real.log (H : ℝ)
      let z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (J Avoid : Finset ℕ), J ⊆ range (poolB ε H) → J.card = 3 * k → Avoid ⊆ range (poolB ε H) →
      ∀ (g_sm : Finset ℕ), (∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z) →
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < h →
        |∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
             ((∀ j ∈ J, hitH ε H j (h - q * m)) ∧
              (∀ j ∈ Avoid, ¬ hitH ε H j (h - q * m)))
          then (moebius (h - q * m) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ) := by
  obtain ⟨C_qkb, hCqkb, hqkb⟩ :=
    GoldbachTypeIComp.qkb_comp (Θ := 1 / 2) (eps := 1 / 100) (by norm_num) (by norm_num) hGRH (by norm_num)
  obtain ⟨C_m, hCm, hmertens⟩ := mertens_sum_le hGRH
  -- Exponential beats polynomial thresholds for L = log H
  let C_R : ℝ := 50 * (A_t + 10)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; linarith
  -- Choose L₀ large enough for all asymptotic inequalities
  let B_poly : ℝ := (8000 * (2 * C_R + 4)) ^ 4
  obtain ⟨L₂, _hL₂4, hL₂⟩ := exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k) * (100 * C_qkb * (2 * C_R + 4))) (α := 2)
    (c := (1 / 1000 : ℝ)) (β := 1) (by positivity) (by norm_num) (by norm_num)
  let L_thr : ℝ := max (max L₂ (max B_poly 100))
    (max (Real.exp (2 * C_m + 10)) (Real.exp ((3 * (k : ℝ) + 10) * Real.log 2 + 10)))
  let H₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨H₀, le_max_left _ _, fun H h hH hhdvd hh_lo => ?_⟩
  dsimp only
  set L : ℝ := Real.log (H : ℝ)
  set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  set P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  have hL_ge : L_thr ≤ L := by
    have hH_gt : Real.exp L_thr < (H : ℝ) := by
      have h1 : (⌈Real.exp L_thr⌉₊ + 1 : ℕ) ≤ H := (le_max_right 100 _).trans hH
      have h2 : Real.exp L_thr ≤ (⌈Real.exp L_thr⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈Real.exp L_thr⌉₊ : ℝ) + 1) ≤ (H : ℝ) := by exact_mod_cast h1
      linarith
    calc L_thr = Real.log (Real.exp L_thr) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) hH_gt.le
  have hL100 : 100 ≤ L := (le_trans (le_max_right B_poly 100) (le_trans (le_max_right L₂ _) (le_max_left _ _))).trans hL_ge
  have hL_Bpoly : B_poly ≤ L := (le_trans (le_max_left B_poly 100) (le_trans (le_max_right L₂ _) (le_max_left _ _))).trans hL_ge
  have hL_L2 : L₂ ≤ L := (le_trans (le_max_left L₂ _) (le_max_left _ _)).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL_ge : 2 * C_m + 10 ≤ Real.log L := by
    have h1 : Real.exp (2 * C_m + 10) ≤ L :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
    calc 2 * C_m + 10 = Real.log (Real.exp (2 * C_m + 10)) := (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
  have hlogL_ge2 : (3 * (k : ℝ) + 10) * Real.log 2 + 10 ≤ Real.log L := by
    have h1 : Real.exp ((3 * (k : ℝ) + 10) * Real.log 2 + 10) ≤ L :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
    calc (3 * (k : ℝ) + 10) * Real.log 2 + 10
        = Real.log (Real.exp ((3 * (k : ℝ) + 10) * Real.log 2 + 10)) := (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
  have hlogL_pos : 0 < Real.log L := by linarith [hCm]
  -- Lower bound on h: h ≥ H^{1/2}, so log h ≥ L / 2 ≥ 50
  have hh_ge_Hhalf : Real.exp (L / 2) ≤ (h : ℝ) := by
    have hL35 : L ^ (3 / 5 : ℝ) ≤ L / 2 := by
      have hpow : L ^ (2 / 5 : ℝ) ≥ 2 := by
        have h1 : (2 : ℝ) ≤ 100 ^ (2 / 5 : ℝ) := by
          have : (2 : ℝ) ^ (5 : ℕ) ≤ 100 ^ (2 : ℕ) := by norm_num
          have h5 : ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ ((100 : ℝ) ^ (2 : ℕ)) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast this) (by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h5
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h5
          norm_num at h5; exact h5
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hL100 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hLpos.le (3 / 5 : ℝ))
      rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have hH_eq : (H : ℝ) = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
    calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← Real.exp_add]; ring_nf
      _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← hH_eq]
      _ ≤ (h : ℝ) := hh_lo
  have hh_pos : 1 ≤ h := by
    have h1 : (1 : ℝ) < (h : ℝ) := lt_of_lt_of_le (by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ < Real.exp (L / 2) := Real.exp_lt_exp.mpr (by linarith)) hh_ge_Hhalf
    exact_mod_cast h1.le
  have hh_le_H : h ≤ H := Nat.le_of_dvd (by omega) hhdvd
  -- z ≥ 4
  have hz_ge4 : 4 ≤ z := by
    have h4 : (4 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
      have hpow : (2 : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
        have h1 : (2 : ℝ) ≤ 100 ^ (1 / 4 : ℝ) := by
          have : (2 : ℝ) ^ (4 : ℕ) ≤ 100 := by norm_num
          have h4' : ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (100 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) this (by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4'
          norm_num at h4'; exact h4'
        calc (2 : ℝ) ≤ 100 ^ (1 / 4 : ℝ) := h1
          _ ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL100 (by norm_num)
          _ ≤ L ^ (1 / 2 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc (4 : ℝ) ≤ Real.exp 2 := by
            have h2 := Real.add_one_le_exp (1 : ℝ)
            have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        _ ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Real.exp_le_exp.mpr hpow
    exact Nat.le_floor h4
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Nat.floor_le (Real.exp_nonneg _)
  -- Every prime in poolH ε H j (for j < poolB ε H) is ≤ z and coprime to h
  have hpool_le_z : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Prime ∧ p.Coprime h ∧ p ≤ z := by
    intro j hj p hp
    have hb := poolH_mem_bounds hε0 hε1 (by omega) hj hp
    have hcop_h : p.Coprime h := hb.2.1.coprime_dvd_right hhdvd
    have hp_le_exp : (p : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) :=
      hb.2.2.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
    exact ⟨hb.1, hcop_h, Nat.le_floor hp_le_exp⟩
  -- Choose Bonferroni truncation R
  let R : ℕ := ⌈C_R * Real.log L⌉₊
  have h2R1_ge : 100 * (A_t + 10) * Real.log L ≤ ((2 * R + 1 : ℕ) : ℝ) := by
    have hR : C_R * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    dsimp only [C_R] at hR; push_cast; linarith
  have h2R1_le : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * C_R + 4) * Real.log L := by
    have hR : (R : ℝ) < C_R * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; nlinarith [hlogL_ge]
  intro J Avoid hJsub hJcard hAvoid g_sm hg_sm q N₁ N₂ hq hqH hq_le hN hbound
  -- Rewrite LHS using phiJ_indicator_expand
  have hexpand :
      (∑ m ∈ Ioc N₁ N₂,
        if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
           ((∀ j ∈ J, hitH ε H j (h - q * m)) ∧
            (∀ j ∈ Avoid, ¬ hitH ε H j (h - q * m)))
        then (moebius (h - q * m) : ℝ) else 0) =
      ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card *
        ∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
             (∀ p ∈ g_sm ∪ (J' ∪ Avoid).biUnion (poolH ε H), ¬ p ∣ h - q * m)
          then (moebius (h - q * m) : ℝ) else 0 := by
    simp_rw [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    have hphi := phiJ_indicator_expand (hitH ε H) J Avoid (h - q * m)
    by_cases hbase : m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m)
    · have hbase_if :
          (if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
              ((∀ j ∈ J, hitH ε H j (h - q * m)) ∧
               (∀ j ∈ Avoid, ¬ hitH ε H j (h - q * m)))
           then (moebius (h - q * m) : ℝ) else 0) =
          (moebius (h - q * m) : ℝ) *
            (if (∀ j ∈ J, hitH ε H j (h - q * m)) ∧
                (∀ j ∈ Avoid, ¬ hitH ε H j (h - q * m)) then (1 : ℝ) else 0) := by
        split_ifs with h1 h2 h2
        · ring
        · exact absurd h1.2.2.2 h2
        · exact absurd ⟨hbase.1, hbase.2.1, hbase.2.2, h2⟩ h1
        · ring
      rw [hbase_if, hphi, mul_sum]
      refine sum_congr rfl fun J' _ => ?_
      have hcond_iff :
          (∀ j ∈ J' ∪ Avoid, ¬ hitH ε H j (h - q * m)) ↔
          (∀ p ∈ g_sm ∪ (J' ∪ Avoid).biUnion (poolH ε H), ¬ p ∣ h - q * m) := by
        constructor
        · intro hall p hp
          rcases mem_union.mp hp with hp1 | hp2
          · exact hbase.2.2 p hp1
          · rcases mem_biUnion.mp hp2 with ⟨j, hj, hpj⟩
            intro hdvd
            exact hall j hj ((hitH_iff_exists_poolH ε H j (h - q * m)).mpr ⟨p, hpj, hdvd⟩)
        · intro hall j hj hhit
          rcases (hitH_iff_exists_poolH ε H j (h - q * m)).mp hhit with ⟨p, hpj, hdvd⟩
          exact hall p (mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hpj⟩)) hdvd
      split_ifs with h1 h2 h2
      · ring
      · exact absurd ⟨hbase.1, hbase.2.1, hcond_iff.mp h1⟩ h2
      · exact absurd (hcond_iff.mpr h2.2.2) h1
      · ring
    · have hlhs0 : ¬ (m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
          ((∀ j ∈ J, hitH ε H j (h - q * m)) ∧
           (∀ j ∈ Avoid, ¬ hitH ε H j (h - q * m)))) :=
        fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [hlhs0, ↓reduceIte]
      symm; apply sum_eq_zero; intro J' _
      have hrhs0 : ¬ (m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
          ∀ p ∈ g_sm ∪ (J' ∪ Avoid).biUnion (poolH ε H), ¬ p ∣ h - q * m) :=
        fun h => hbase ⟨h.1, h.2.1, fun p hp => h.2.2 p (mem_union_left _ hp)⟩
      simp only [hrhs0, ↓reduceIte, mul_zero]
  rw [hexpand]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  -- Uniform bound for each J' ∈ J.powerset
  have hterm_le : ∀ J' ∈ J.powerset,
      |(-1 : ℝ) ^ J'.card *
        ∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
             (∀ p ∈ g_sm ∪ (J' ∪ Avoid).biUnion (poolH ε H), ¬ p ∣ h - q * m)
          then (moebius (h - q * m) : ℝ) else 0| ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((2 : ℝ) ^ (3 * k) * L ^ A_t) +
        (h : ℝ) ^ (85 / 100 : ℝ) / (2 : ℝ) ^ (3 * k) := by
    intro J' hJ'
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    set P₂ : Finset ℕ := g_sm ∪ (J' ∪ Avoid).biUnion (poolH ε H)
    have hP₁ : ∀ p ∈ P₁, p.Prime ∧ p.Coprime h := fun p hp => (mem_filter.mp hp).2
    have hP₁_le : ∀ p ∈ P₁, p ≤ z := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2
    have hP₂_all : ∀ p ∈ P₂, p.Prime ∧ p.Coprime h ∧ p ≤ z := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · exact hg_sm p hp1
      · rcases mem_biUnion.mp hp2 with ⟨j, hj, hpj⟩
        have hjB : j < poolB ε H := by
          rcases mem_union.mp hj with hj1 | hj2
          · exact mem_range.mp (hJsub (mem_powerset.mp hJ' hj1))
          · exact mem_range.mp (hAvoid hj2)
        exact hpool_le_z j hjB p hpj
    have hbound_da := typeI_double_avoid_bound hCqkb hqkb hP₁
      (fun p hp => ⟨(hP₂_all p hp).1, (hP₂_all p hp).2.1⟩)
      hq hh_pos hqH hN hbound (by omega) hP₁_le (fun p hp => (hP₂_all p hp).2.2) (R := R)
    dsimp only at hbound_da
    set U : Finset (Bool × ℕ) := P₁.image (fun p => (false, p)) ∪ P₂.image (fun p => (true, p))
    set T := U.powerset.filter (fun t => t.card ≤ 2 * R)
    -- Bound 1: Bonferroni tail
    have hSU_le : (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤ 9 * Real.log L := by
      have hsub1 : P₁ ⊆ (Icc 1 z).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
      have hsub2 : P₂ ⊆ (Icc 1 z).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_Icc.mpr ⟨(hP₂_all p hp).1.one_le, (hP₂_all p hp).2.2⟩, (hP₂_all p hp).1⟩
      have hmz := hmertens z hz_ge4
      have hlogz : Real.log (z : ℝ) ≤ L := by
        calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le_exp
          _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ = L := Real.rpow_one L
      have hllz : Real.log (Real.log (z : ℝ)) ≤ Real.log L := by
        have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
        exact Real.log_le_log hlogz_pos hlogz
      have hs1 : ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log L + C_m :=
        (sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity).trans (by linarith)
      have hs2 : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log L + C_m :=
        (sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity).trans (by linarith)
      linarith [hlogL_ge]
    have htail_le :
        ((N₂ - N₁ : ℕ) : ℝ) *
          ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
            ((2 * R + 1).factorial : ℝ) ≤
        ((N₂ - N₁ : ℕ) : ℝ) / ((2 : ℝ) ^ (3 * k) * L ^ A_t) := by
      have hfac := nat_factorial_ge_div_three_pow (2 * R + 1)
      have hratio : ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) /
          (((2 * R + 1 : ℕ) : ℝ) / 3) ≤ Real.exp (-1) := by
        have hden_pos : 0 < ((2 * R + 1 : ℕ) : ℝ) / 3 := by positivity
        rw [div_le_iff₀ hden_pos]
        have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        have h3 : 81 * Real.log L ≤ ((2 * R + 1 : ℕ) : ℝ) := by nlinarith only [h2R1_ge, hAt, hlogL_pos]
        have hprod : 9 * Real.log L ≤ Real.exp (-1) * (((2 * R + 1 : ℕ) : ℝ) / 3) := by
          calc 9 * Real.log L ≤ (1 / 3 : ℝ) * (((2 * R + 1 : ℕ) : ℝ) / 3) := by linarith only [h3]
            _ ≤ Real.exp (-1) * (((2 * R + 1 : ℕ) : ℝ) / 3) := mul_le_mul_of_nonneg_right he1 hden_pos.le
        linarith only [hSU_le, hprod]
      have hpow_le : (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
          ((2 * R + 1).factorial : ℝ) ≤ ((2 : ℝ) ^ (3 * k) * L ^ A_t)⁻¹ := by
        have h1 : (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
            ((2 * R + 1).factorial : ℝ) ≤ Real.exp (-((2 * R + 1 : ℕ) : ℝ)) := by
          have hdiv_pos : (0 : ℝ) < (((2 * R + 1 : ℕ) : ℝ) / 3) ^ (2 * R + 1) := by positivity
          calc (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
                ((2 * R + 1).factorial : ℝ)
              ≤ (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
                ((((2 * R + 1 : ℕ) : ℝ) / 3) ^ (2 * R + 1)) :=
                div_le_div_of_nonneg_left (by positivity) hdiv_pos hfac
            _ = (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) /
                (((2 * R + 1 : ℕ) : ℝ) / 3)) ^ (2 * R + 1) := (div_pow _ _ _).symm
            _ ≤ (Real.exp (-1)) ^ (2 * R + 1) := pow_le_pow_left₀ (by positivity) hratio _
            _ = Real.exp (-((2 * R + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        refine h1.trans ?_
        have hlog_prod : Real.log ((2 : ℝ) ^ (3 * k) * L ^ A_t) =
            (3 * (k : ℝ)) * Real.log 2 + A_t * Real.log L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hLpos]
          push_cast; ring
        have hexp_eq : ((2 : ℝ) ^ (3 * k) * L ^ A_t)⁻¹ =
            Real.exp (-((3 * (k : ℝ)) * Real.log 2 + A_t * Real.log L)) := by
          rw [Real.exp_neg, ← hlog_prod, Real.exp_log (by positivity)]
        rw [hexp_eq, Real.exp_le_exp]
        have h3k_le : (3 * (k : ℝ)) * Real.log 2 ≤ Real.log L := by
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith only [hlogL_ge2, hlog2_nn]
        nlinarith only [h2R1_ge, hAt, hlogL_pos, h3k_le]
      calc ((N₂ - N₁ : ℕ) : ℝ) *
            ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
              ((2 * R + 1).factorial : ℝ)
          = ((N₂ - N₁ : ℕ) : ℝ) *
            (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
              ((2 * R + 1).factorial : ℝ)) := by ring
        _ ≤ ((N₂ - N₁ : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * k) * L ^ A_t)⁻¹ :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((N₂ - N₁ : ℕ) : ℝ) / ((2 : ℝ) ^ (3 * k) * L ^ A_t) := by rw [div_eq_mul_inv]
    -- Bound 2: U.powersetCard (2R+1) + T.card * C_qkb * ... ≤ h^{85/100} / 2^{3k}
    have hU_card : U.card ≤ 2 * z := by
      have h1 : P₁.card ≤ z := by
        calc P₁.card ≤ (Icc 1 z).card := card_le_card (filter_subset _ _)
          _ = z := by simp
      have h2 : P₂.card ≤ z := by
        have hsub : P₂ ⊆ Icc 1 z := fun p hp => mem_Icc.mpr ⟨(hP₂_all p hp).1.one_le, (hP₂_all p hp).2.2⟩
        calc P₂.card ≤ (Icc 1 z).card := card_le_card hsub
          _ = z := by simp
      calc U.card ≤ (P₁.image (fun p => (false, p))).card + (P₂.image (fun p => (true, p))).card :=
            card_union_le _ _
        _ ≤ P₁.card + P₂.card := add_le_add card_image_le card_image_le
        _ ≤ z + z := add_le_add h1 h2
        _ = 2 * z := by ring
    -- Bound (2 * z)^{2R + 1} ≤ exp(L / 1000)
    have h2z_pow : ((2 * z : ℕ) : ℝ) ^ (2 * R + 1) ≤ Real.exp (L / 1000) := by
      have h2z_le : ((2 * z : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 16)) := by
        have h2_le : (2 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
          have : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge4
          linarith [hz_le_exp]
        calc ((2 * z : ℕ) : ℝ) = 2 * (z : ℝ) := by push_cast; ring
          _ ≤ Real.exp (L ^ (1 / 2 - ε / 16)) * Real.exp (L ^ (1 / 2 - ε / 16)) :=
              mul_le_mul h2_le hz_le_exp (by positivity) (by positivity)
          _ = Real.exp (2 * L ^ (1 / 2 - ε / 16)) := by rw [← Real.exp_add]; ring_nf
      have hexp_le : ((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) ≤ L / 1000 := by
        have hlog_le : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
          have h1 : Real.log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ))
            linarith
          rw [Real.log_rpow hLpos] at h1
          linarith
        have hhalf_le : L ^ (1 / 2 - ε / 16) ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hL14_ge : 8000 * (2 * C_R + 4) ≤ L ^ (1 / 4 : ℝ) := by
          have h1 : ((8000 * (2 * C_R + 4)) ^ 4) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hL_Bpoly (by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
          norm_num at h1; exact h1
        have hprod1 : ((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) ≤
            (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) := by
          have ha : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * C_R + 4) * (4 * L ^ (1 / 4 : ℝ)) :=
            h2R1_le.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          have hb : 2 * L ^ (1 / 2 - ε / 16) ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith
          calc ((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16))
              ≤ ((2 * C_R + 4) * (4 * L ^ (1 / 4 : ℝ))) * (2 * L ^ (1 / 2 : ℝ)) :=
                mul_le_mul ha hb (by positivity) (by positivity)
            _ = (8 * (2 * C_R + 4)) * (L ^ (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
            _ = (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_add hLpos]; norm_num
        have hprod2 : (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by
          have h1 : 8 * (2 * C_R + 4) ≤ (1 / 1000 : ℝ) * L ^ (1 / 4 : ℝ) := by linarith
          calc (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ)
              ≤ ((1 / 1000 : ℝ) * L ^ (1 / 4 : ℝ)) * L ^ (3 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / 1000 : ℝ) * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by ring
        rw [← Real.rpow_add hLpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hprod2
        linarith
      calc ((2 * z : ℕ) : ℝ) ^ (2 * R + 1)
          ≤ (Real.exp (2 * L ^ (1 / 2 - ε / 16))) ^ (2 * R + 1) := pow_le_pow_left₀ (by positivity) h2z_le _
        _ = Real.exp (((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (L / 1000) := Real.exp_le_exp.mpr hexp_le
    -- Now bound both card and main qkb terms by (h : ℝ)^{85/100} / 2^{3k}
    have hpow_card_le : ((U.powersetCard (2 * R + 1)).card : ℝ) ≤ Real.exp (L / 1000) := by
      have hnat : (U.powersetCard (2 * R + 1)).card ≤ (2 * z) ^ (2 * R + 1) := by
        rw [card_powersetCard]
        calc U.card.choose (2 * R + 1) ≤ U.card ^ (2 * R + 1) :=
              Nat.choose_le_pow U.card (2 * R + 1)
          _ ≤ (2 * z) ^ (2 * R + 1) := Nat.pow_le_pow_left hU_card _
      exact (Nat.cast_le.mpr hnat).trans (by rw [Nat.cast_pow]; exact h2z_pow)
    have hT_card_le : (T.card : ℝ) ≤ ((2 * C_R + 4) * L) * Real.exp (L / 1000) := by
      have h2R1_L : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * C_R + 4) * L := by
        have hll : Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
        exact h2R1_le.trans (mul_le_mul_of_nonneg_left hll (by positivity))
      rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
      · have hT1 : T.card ≤ 1 :=
          (card_le_card (filter_subset _ _)).trans (by rw [card_powerset, hU0]; norm_num)
        have hT1R : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT1
        have hge1 : 1 ≤ ((2 * C_R + 4) * L) * Real.exp (L / 1000) := by
          have h1 : 1 ≤ (2 * C_R + 4) * L := by nlinarith only [hCR_pos, hL100]
          have h2 : 1 ≤ Real.exp (L / 1000) := Real.one_le_exp (by positivity)
          nlinarith only [h1, h2]
        linarith only [hT1R, hge1]
      · have hT1 := card_powerset_le_of_le U (2 * R) hUpos
        have hU_pow : (U.card : ℝ) ^ (2 * R) ≤ ((2 * z : ℕ) : ℝ) ^ (2 * R + 1) := by
          have h1 : U.card ^ (2 * R) ≤ (2 * z) ^ (2 * R + 1) := by
            calc U.card ^ (2 * R) ≤ (2 * z) ^ (2 * R) := Nat.pow_le_pow_left hU_card _
              _ ≤ (2 * z) ^ (2 * R + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast h1
        calc (T.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) * (U.card : ℝ) ^ (2 * R) := hT1
          _ ≤ ((2 * C_R + 4) * L) * Real.exp (L / 1000) :=
              mul_le_mul h2R1_L (hU_pow.trans h2z_pow) (by positivity) (by positivity)
    have hz2R_le : (z : ℝ) ^ (2 * R) ≤ Real.exp (L / 1000) := by
      have hnat : z ^ (2 * R) ≤ (2 * z) ^ (2 * R + 1) := by
        calc z ^ (2 * R) ≤ (2 * z) ^ (2 * R) := Nat.pow_le_pow_left (by omega) _
          _ ≤ (2 * z) ^ (2 * R + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← Nat.cast_pow]
      exact (Nat.cast_le.mpr hnat).trans (by rw [Nat.cast_pow]; exact h2z_pow)
    have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
    have hh_ge1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    have hqkb_term :
        (T.card : ℝ) * C_qkb *
          ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
          ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
        ((2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by
      have hfactor1 : ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) ≤
          Real.exp (L / 1000) * (h : ℝ) ^ (2 / 100 : ℝ) := by
        have hinner : (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) ≤
            (Real.exp (L / 1000)) ^ (100 : ℕ) * (h : ℝ) ^ (2 : ℝ) := by
          have hexp100 : Real.exp (L / 1000) ≤ (Real.exp (L / 1000)) ^ (100 : ℕ) :=
            le_self_pow₀ (Real.one_le_exp (by positivity)) (by norm_num)
          have hqh : (q : ℝ) * (h : ℝ) ≤ (h : ℝ) ^ (2 : ℝ) := by
            calc (q : ℝ) * (h : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) * (h : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hq_le (by positivity)
              _ = (h : ℝ) ^ (53 / 50 : ℝ) := by rw [← Real.rpow_add hh_posR]; norm_num
              _ ≤ (h : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh_ge1R (by norm_num)
          calc (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)
              = (z : ℝ) ^ (2 * R) * ((q : ℝ) * (h : ℝ)) := by ring
            _ ≤ (Real.exp (L / 1000)) ^ (100 : ℕ) * (h : ℝ) ^ (2 : ℝ) :=
                mul_le_mul (hz2R_le.trans hexp100) hqh (by positivity) (by positivity)
        calc ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ)
            ≤ ((Real.exp (L / 1000)) ^ (100 : ℕ) * (h : ℝ) ^ (2 : ℝ)) ^ (1 / 100 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hinner (by norm_num)
          _ = ((Real.exp (L / 1000)) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) * ((h : ℝ) ^ (2 : ℝ)) ^ (1 / 100 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = Real.exp (L / 1000) * (h : ℝ) ^ (2 / 100 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_nonneg _), ← Real.rpow_mul hh_posR.le]
              norm_num
      have hfactor2 : ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤ 2 * (h : ℝ) ^ (76 / 100 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hh_posR.le]
        have h2p : (2 : ℝ) ^ (76 / 100 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (76 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul_of_nonneg_right h2p (by positivity)
      have hCnn : 0 ≤ C_qkb := by linarith
      calc (T.card : ℝ) * C_qkb *
            ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
            ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ)
          ≤ (((2 * C_R + 4) * L) * Real.exp (L / 1000)) * C_qkb *
            (Real.exp (L / 1000) * (h : ℝ) ^ (2 / 100 : ℝ)) *
            (2 * (h : ℝ) ^ (76 / 100 : ℝ)) := by
            gcongr
        _ = ((2 * C_R + 4) * L * C_qkb * 2) * (Real.exp (L / 1000) * Real.exp (L / 1000)) *
            ((h : ℝ) ^ (2 / 100 : ℝ) * (h : ℝ) ^ (76 / 100 : ℝ)) := by ring
        _ = ((2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by
            rw [← Real.exp_add, ← Real.rpow_add hh_posR]
            congr 2 <;> ring
    have hcomb_h85 :
        ((U.powersetCard (2 * R + 1)).card : ℝ) +
          (T.card : ℝ) * C_qkb *
            ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
            ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
        (h : ℝ) ^ (85 / 100 : ℝ) / (2 : ℝ) ^ (3 * k) := by
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * k) := by positivity
      rw [le_div_iff₀ h2pow_pos]
      have hL2_bound := hL₂ L hL_L2
      rw [Real.rpow_one] at hL2_bound
      have hpre : (2 : ℝ) ^ (3 * k) * (1 + (2 * C_R + 4) * L * C_qkb * 2) ≤ Real.exp (L / 1000) := by
        have h1 : 1 + (2 * C_R + 4) * L * C_qkb * 2 ≤ (100 * C_qkb * (2 * C_R + 4)) * L ^ (2 : ℝ) := by
          have hL2_eq : L ^ (2 : ℝ) = L * L := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          rw [hL2_eq]
          have hpos_coef : 4 ≤ C_qkb * (2 * C_R + 4) := by nlinarith only [hCqkb, hCR_pos]
          have hA : 1 ≤ C_qkb * (2 * C_R + 4) * L := by nlinarith only [hpos_coef, hL100]
          have hB : 3 * (C_qkb * (2 * C_R + 4) * L) ≤ 100 * (C_qkb * (2 * C_R + 4) * L) * L := by
            nlinarith only [hA, hL100]
          linarith only [hA, hB]
        calc (2 : ℝ) ^ (3 * k) * (1 + (2 * C_R + 4) * L * C_qkb * 2)
            ≤ (2 : ℝ) ^ (3 * k) * ((100 * C_qkb * (2 * C_R + 4)) * L ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((2 : ℝ) ^ (3 * k) * (100 * C_qkb * (2 * C_R + 4))) * L ^ (2 : ℝ) := by ring
          _ ≤ Real.exp ((1 / 1000 : ℝ) * L) := hL2_bound
          _ = Real.exp (L / 1000) := by congr 1; ring
      have hexp3_le_h07 : Real.exp (3 * L / 1000) ≤ (h : ℝ) ^ (7 / 100 : ℝ) := by
        have h1 : Real.exp (3 * L / 1000) ≤ Real.exp ((7 / 100 : ℝ) * (L / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp ((7 / 100 : ℝ) * (L / 2)) = (Real.exp (L / 2)) ^ (7 / 100 : ℝ) := by
          rw [← Real.exp_mul]; congr 1; ring
        exact h1.trans (h2.le.trans (Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_Hhalf (by norm_num)))
      have h1h78 : (1 : ℝ) ≤ (h : ℝ) ^ (78 / 100 : ℝ) := Real.one_le_rpow hh_ge1R (by norm_num)
      have hexp1_le_2 : Real.exp (L / 1000) ≤ Real.exp (2 * L / 1000) := Real.exp_le_exp.mpr (by linarith)
      have hsum_step :
          ((U.powersetCard (2 * R + 1)).card : ℝ) +
            (T.card : ℝ) * C_qkb *
              ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
              ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
          (1 + (2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by
        have hp1 : ((U.powersetCard (2 * R + 1)).card : ℝ) ≤
            1 * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by
          calc ((U.powersetCard (2 * R + 1)).card : ℝ)
              ≤ Real.exp (L / 1000) := hpow_card_le
            _ ≤ Real.exp (2 * L / 1000) * 1 := by linarith
            _ ≤ Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_left h1h78 (Real.exp_nonneg _)
            _ = 1 * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by ring
        linarith only [hp1, hqkb_term]
      calc (((U.powersetCard (2 * R + 1)).card : ℝ) +
            (T.card : ℝ) * C_qkb *
              ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
              ((2 * h : ℕ) : ℝ) ^ (76 / 100 : ℝ)) * (2 : ℝ) ^ (3 * k)
          ≤ ((1 + (2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ)) *
              (2 : ℝ) ^ (3 * k) :=
            mul_le_mul_of_nonneg_right hsum_step (by positivity)
        _ = ((2 : ℝ) ^ (3 * k) * (1 + (2 * C_R + 4) * L * C_qkb * 2)) *
              Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by ring
        _ ≤ Real.exp (L / 1000) * Real.exp (2 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by gcongr
        _ = Real.exp (3 * L / 1000) * (h : ℝ) ^ (78 / 100 : ℝ) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ (h : ℝ) ^ (7 / 100 : ℝ) * (h : ℝ) ^ (78 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right hexp3_le_h07 (by positivity)
        _ = (h : ℝ) ^ (85 / 100 : ℝ) := by rw [← Real.rpow_add hh_posR]; norm_num
    linarith only [hbound_da, htail_le, hcomb_h85]
  have hsum_le := sum_le_sum hterm_le
  rw [sum_const, card_powerset, hJcard, nsmul_eq_mul] at hsum_le
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * k) := by positivity
  refine hsum_le.trans (le_of_eq ?_)
  push_cast
  field_simp [h2pow_pos.ne']

end ChowlaPoolTypeI
end

-- ==================== chowla_major.lean ====================
section
open Finset ArithmeticFunction MeasureTheory Complex
open scoped ArithmeticFunction.Moebius BigOperators Classical FourierTransform

namespace ChowlaMajor

noncomputable section

/-! ### Part 0: Compact Mathlib 4.36 helper lemmas -/

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using h

private lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intbl_finset_sum {ι α E : Type*} [MeasurableSpace α] {nu : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) nu) :
    Integrable (fun a => ∑ i ∈ s, f i a) nu := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero α E nu)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {ι α E : Type*} [MeasurableSpace α] {nu : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) nu) :
    ∫ a, (∑ i ∈ s, f i a) ∂nu = ∑ i ∈ s, ∫ a, f i a ∂nu := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (intbl_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma nat_prime_dvd_finset_prod_local {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma nat_mod_coprime_iff {a Q : ℕ} : (a % Q).Coprime Q ↔ a.Coprime Q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec Q a, Nat.gcd_comm]

private lemma norm_eC_local (x : ℝ) : ‖GoldbachVaughan.eC x‖ = 1 := by
  unfold GoldbachVaughan.eC
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma real_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (mem_insert_self a s)
    have ha1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    nlinarith

private lemma real_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => h1 i (mem_insert_of_mem hi))
    nlinarith

private lemma prod_finset_sum_piFinset {k : ℕ} {R : Type*} [CommSemiring R]
    (t : Fin k → Finset ℕ) (f : Fin k → ℕ → R) :
    ∏ i : Fin k, ∑ p ∈ t i, f i p = ∑ g ∈ Fintype.piFinset t, ∏ i : Fin k, f i (g i) := by
  have h1 : (∏ i : Fin k, ∑ p ∈ t i, f i p) = ∏ i : Fin k, ∑ p : t i, f i p.1 :=
    prod_congr rfl fun i _ => (Finset.sum_coe_sort (t i) (f i)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun (g : (i : Fin k) → t i) _ => fun i => (g i).1) ?_ ?_ ?_ ?_
  · intro g _; exact Fintype.mem_piFinset.mpr fun i => (g i).2
  · intro g₁ _ g₂ _ heq; funext i; exact Subtype.ext (congrFun heq i)
  · intro g hg
    have hg' := Fintype.mem_piFinset.mp hg
    exact ⟨fun i => ⟨g i, hg' i⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

/-! ### Part 1: Elementary harmonic, orthogonality, and Cauchy-Schwarz helpers -/

/-- Real-weighted Cauchy-Schwarz for Bochner integrals:
`‖∫ τ, f τ * h τ‖^2 ≤ (∫ τ, ‖f τ‖) * (∫ τ, ‖f τ‖ * ‖h τ‖^2)`. -/
lemma integral_cauchy_schwarz_weight {f h : ℝ → ℂ} {B : ℝ}
    (hf : Integrable f volume) (hh_meas : AEStronglyMeasurable h volume)
    (hh_bd : ∀ τ : ℝ, ‖h τ‖ ≤ B) :
    ‖∫ τ : ℝ, f τ * h τ‖ ^ 2 ≤
      (∫ τ : ℝ, ‖f τ‖) * (∫ τ : ℝ, ‖f τ‖ * ‖h τ‖ ^ 2) := by
  have hB : 0 ≤ B := le_trans (norm_nonneg (h 0)) (hh_bd 0)
  have hf_norm : Integrable (fun τ => ‖f τ‖) volume := hf.norm
  have hfh_int : Integrable (fun τ => ‖f τ‖ * ‖h τ‖) volume := by
    refine (hf_norm.const_mul B).mono' (hf_norm.aestronglyMeasurable.mul hh_meas.norm)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hh_bd τ) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hfh2_int : Integrable (fun τ => ‖f τ‖ * ‖h τ‖ ^ 2) volume := by
    refine (hf_norm.const_mul (B ^ 2)).mono' (hf_norm.aestronglyMeasurable.mul (hh_meas.norm.pow 2))
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ‖h τ‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hh_bd τ) 2
    exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq (mul_comm _ _)
  have htri : ‖∫ τ : ℝ, f τ * h τ‖ ≤ ∫ τ : ℝ, ‖f τ‖ * ‖h τ‖ := by
    calc ‖∫ τ : ℝ, f τ * h τ‖
        ≤ ∫ τ : ℝ, ‖f τ * h τ‖ := norm_integral_le_integral_norm _
      _ = ∫ τ : ℝ, ‖f τ‖ * ‖h τ‖ := by simp_rw [norm_mul]
  set I0 : ℝ := ∫ τ : ℝ, ‖f τ‖
  set I1 : ℝ := ∫ τ : ℝ, ‖f τ‖ * ‖h τ‖
  set I2 : ℝ := ∫ τ : ℝ, ‖f τ‖ * ‖h τ‖ ^ 2
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => norm_nonneg _
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I0 - 2 * t * I1 + I2 := fun t => by
    have hfun : (fun τ : ℝ => ‖f τ‖ * (t - ‖h τ‖) ^ 2) =
        fun τ => (t ^ 2 * ‖f τ‖ - (2 * t) * (‖f τ‖ * ‖h τ‖)) + ‖f τ‖ * ‖h τ‖ ^ 2 := by
      funext τ; ring
    have hnonneg : 0 ≤ ∫ τ : ℝ, ‖f τ‖ * (t - ‖h τ‖) ^ 2 := integral_nonneg fun _ => by positivity
    rw [hfun] at hnonneg
    have h1 : Integrable (fun τ => t ^ 2 * ‖f τ‖) volume := hf_norm.const_mul (t ^ 2)
    have h2 : Integrable (fun τ => (2 * t) * (‖f τ‖ * ‖h τ‖)) volume := hfh_int.const_mul (2 * t)
    have hstep1 : ∫ τ : ℝ, ((t ^ 2 * ‖f τ‖ - (2 * t) * (‖f τ‖ * ‖h τ‖)) + ‖f τ‖ * ‖h τ‖ ^ 2) =
        (∫ τ : ℝ, (t ^ 2 * ‖f τ‖ - (2 * t) * (‖f τ‖ * ‖h τ‖))) + I2 :=
      integral_add (h1.sub h2) hfh2_int
    have hstep2 : ∫ τ : ℝ, (t ^ 2 * ‖f τ‖ - (2 * t) * (‖f τ‖ * ‖h τ‖)) =
        (∫ τ : ℝ, t ^ 2 * ‖f τ‖) - (∫ τ : ℝ, (2 * t) * (‖f τ‖ * ‖h τ‖)) :=
      integral_sub h1 h2
    rw [hstep1, hstep2, integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  have hcs : I1 ^ 2 ≤ I0 * I2 := by
    rcases eq_or_lt_of_le hI0_nn with h0 | hpos
    · have hae : ∀ᵐ τ ∂volume, ‖f τ‖ = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hf_norm).mp h0.symm
      have hI1_zero : I1 = 0 := by
        refine integral_eq_zero_of_ae (hae.mono fun τ hτ => ?_)
        simp [hτ]
      rw [hI1_zero, ← h0]; norm_num
    · have h := hquad (I1 / I0)
      have hsimpl : (I1 / I0) ^ 2 * I0 - 2 * (I1 / I0) * I1 + I2 = I2 - I1 ^ 2 / I0 := by
        field_simp [hpos.ne']; ring
      rw [hsimpl] at h
      have hdiv : I1 ^ 2 / I0 ≤ I2 := by linarith
      exact ((div_le_iff₀ hpos).mp hdiv).trans_eq (mul_comm _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- Standard `L^2` Dirichlet character orthogonality modulo `Q` over coprime residues. -/
lemma dirichlet_orthogonality_mod_Q {Q : ℕ} [NeZero Q] (G : ZMod Q → ℂ) :
    ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), ‖G (r : ZMod Q)‖ ^ 2 =
      (Q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q,
          ‖∑ r ∈ (range Q).filter (fun r => r.Coprime Q), G (r : ZMod Q) * χ (r : ZMod Q)‖ ^ 2 := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQpos)
  have hbi : ∀ (F : ZMod Q → ℂ),
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), F (r : ZMod Q) =
        ∑ u : (ZMod Q)ˣ, F (u : ZMod Q) := fun F => by
    refine Finset.sum_bij (fun r hr => ZMod.unitOfCoprime r (mem_filter.mp hr).2) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have hval : (r₁ : ZMod Q) = (r₂ : ZMod Q) := by
        simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val heq
      have hmod := (ZMod.natCast_eq_natCast_iff' r₁ r₂ Q).mp hval
      rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₁).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₂).1)] at hmod
      exact hmod
    · intro u _
      refine ⟨u.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt u.val), ?_⟩, ?_⟩
      · have hu : IsUnit ((u.val.val : ℕ) : ZMod Q) := by simpa [ZMod.natCast_zmod_val] using u.isUnit
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      · apply Units.ext; simp [ZMod.coe_unitOfCoprime]
    · intro r hr; simp [ZMod.coe_unitOfCoprime]
  have hbiR : ∀ (F : ZMod Q → ℝ),
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), F (r : ZMod Q) =
        ∑ u : (ZMod Q)ˣ, F (u : ZMod Q) := fun F => by
    have hC := congrArg Complex.re (hbi (fun x => (F x : ℂ)))
    simpa [Complex.re_sum] using hC
  rw [hbiR (fun x => ‖G x‖ ^ 2)]
  simp_rw [hbi (fun x => G x * _)]
  have hC_eq :
      ((∑ χ : DirichletCharacter ℂ Q, ‖∑ u : (ZMod Q)ˣ, G (u : ZMod Q) * χ (u : ZMod Q)‖ ^ 2 : ℝ) : ℂ) =
        ((Q.totient : ℝ) : ℂ) * ((∑ u : (ZMod Q)ˣ, ‖G (u : ZMod Q)‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z => by
      rw [← Complex.ofReal_pow, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hnorm_sq, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ Q)))]
    trans ∑ u : (ZMod Q)ˣ, ∑ v : (ZMod Q)ˣ,
        (star (G (u : ZMod Q)) * G (v : ZMod Q)) *
          ∑ χ : DirichletCharacter ℂ Q, star (χ (u : ZMod Q)) * χ (v : ZMod Q)
    · refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun χ _ => by ring
    · simp_rw [GoldbachQuasiRh.q7h]
      have hdiag : ∀ u : (ZMod Q)ˣ,
          (∑ v : (ZMod Q)ˣ, (star (G (u : ZMod Q)) * G (v : ZMod Q)) *
            if u = v then (Q.totient : ℂ) else 0) =
          (Q.totient : ℂ) * (star (G (u : ZMod Q)) * G (u : ZMod Q)) := fun u => by
        rw [Finset.sum_eq_single u]
        · simp [mul_comm]
        · intro v _ hvu; simp [hvu.symm]
        · intro hu; exact absurd (mem_univ u) hu
      simp_rw [hdiag]
  have hR_eq :
      ∑ χ : DirichletCharacter ℂ Q, ‖∑ u : (ZMod Q)ˣ, G (u : ZMod Q) * χ (u : ZMod Q)‖ ^ 2 =
        (Q.totient : ℝ) * ∑ u : (ZMod Q)ˣ, ‖G (u : ZMod Q)‖ ^ 2 := by
    have := congrArg Complex.re hC_eq
    simpa [Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] using this
  rw [hR_eq, inv_mul_cancel_left₀ hphi_pos.ne']

/-- Lifting a Dirichlet character mod `Q` to `Q_big` (`Q ∣ Q_big`) and twisting by a fixed
character `ψ_big` is injective. -/
lemma changeLevel_mul_injective {Q Q_big : ℕ} [NeZero Q] [NeZero Q_big]
    (hQ_dvd : Q ∣ Q_big) (ψ_big : DirichletCharacter ℂ Q_big) :
    Function.Injective (fun χ : DirichletCharacter ℂ Q => χ.changeLevel hQ_dvd * ψ_big) := by
  intro χ₁ χ₂ heq
  have h1 : χ₁.changeLevel hQ_dvd = χ₂.changeLevel hQ_dvd := mul_right_cancel heq
  have h2 : (χ₁ * χ₂⁻¹).changeLevel hQ_dvd = 1 := by
    rw [map_mul, map_inv, h1, mul_inv_cancel]
  by_contra hne
  have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  exact GoldbachQuasiRh.qgq hQ_dvd hne1 h2

/-- Cauchy-Schwarz across the `q` residue classes modulo `q * h` above a fixed residue mod `h`. -/
lemma mod_qH_cauchy_schwarz {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (w : ℕ → ℂ) (hw : ∀ c < q, ‖w c‖ ≤ 1) (G : ℕ → ℂ) :
    ∑ r₀ ∈ range h, ‖∑ c ∈ range q, w c * G (r₀ + c * h)‖ ^ 2 ≤
      (q : ℝ) * ∑ r' ∈ range (q * h), ‖G r'‖ ^ 2 := by
  have hcs : ∀ r₀ ∈ range h,
      ‖∑ c ∈ range q, w c * G (r₀ + c * h)‖ ^ 2 ≤
        (q : ℝ) * ∑ c ∈ range q, ‖G (r₀ + c * h)‖ ^ 2 := fun r₀ _ => by
    have htri : ‖∑ c ∈ range q, w c * G (r₀ + c * h)‖ ≤ ∑ c ∈ range q, ‖G (r₀ + c * h)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun c hc => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hw c (mem_range.mp hc)) (norm_nonneg _)).trans_eq (one_mul _))
    have hsq := sq_sum_le_card_mul_sum_sq_local (s := range q) (f := fun c => ‖G (r₀ + c * h)‖)
    simp only [card_range] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  calc ∑ r₀ ∈ range h, ‖∑ c ∈ range q, w c * G (r₀ + c * h)‖ ^ 2
      ≤ ∑ r₀ ∈ range h, (q : ℝ) * ∑ c ∈ range q, ‖G (r₀ + c * h)‖ ^ 2 := sum_le_sum hcs
    _ = (q : ℝ) * ∑ r₀ ∈ range h, ∑ c ∈ range q, ‖G (r₀ + c * h)‖ ^ 2 := (mul_sum _ _ _).symm
    _ = (q : ℝ) * ∑ r' ∈ range (q * h), ‖G r'‖ ^ 2 := by
        congr 1
        rw [← sum_product']
        refine Finset.sum_bij (fun p _ => p.1 + p.2 * h) ?_ ?_ ?_ ?_
        · intro p hp
          rcases mem_product.mp hp with ⟨h1, h2⟩
          rw [mem_range] at h1 h2 ⊢
          have hmul : (p.2 + 1) * h ≤ q * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt h2)
          nlinarith
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := mem_range.mp (mem_product.mp hp₁).1
          have h2 := mem_range.mp (mem_product.mp hp₂).1
          have hmod := congrArg (· % h) heq
          have hdiv := congrArg (· / h) heq
          simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          simp only [Nat.add_mul_div_right _ _ (by omega : 0 < h),
            Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add] at hdiv
          exact Prod.ext hmod hdiv
        · intro r' hr'
          have hr'lt := mem_range.mp hr'
          refine ⟨(r' % h, r' / h), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt r' (by omega)),
            mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hr'lt))⟩, ?_⟩
          have := Nat.mod_add_div r' h
          linarith
        · intro _ _; rfl

/-- Exact decomposition of a sum over `range M` by `d = gcd(r, M)`. -/
lemma orthogonal_gcd_split {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    ∑ r ∈ range M, f r =
      ∑ d ∈ M.divisors, ∑ r' ∈ (range (M / d)).filter (fun r' => r'.Coprime (M / d)), f (d * r') := by
  have hpart : ∀ r ∈ range M, Nat.gcd r M ∈ M.divisors := fun r _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r M, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => Nat.gcd r M) hpart]
  refine sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  symm
  refine Finset.sum_bij (fun r' _ => d * r') ?_ ?_ ?_ ?_
  · intro r' hr'
    rcases mem_filter.mp hr' with ⟨hr'lt, hcop⟩
    rw [mem_range] at hr'lt
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · calc d * r' < d * (M / d) := Nat.mul_lt_mul_of_pos_left hr'lt hd_pos
        _ = M := Nat.mul_div_cancel' hd_dvd
    · rw [show M = d * (M / d) from (Nat.mul_div_cancel' hd_dvd).symm, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro r₁ _ r₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
  · intro r hr
    rcases mem_filter.mp hr with ⟨hrlt, hgcd⟩
    have hd_r : d ∣ r := hgcd ▸ Nat.gcd_dvd_left r M
    refine ⟨r / d, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel' hd_r⟩
    · exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hd_dvd]; exact mem_range.mp hrlt)
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hmul : d * Nat.gcd (r / d) (M / d) = d * 1 := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hd_r, Nat.mul_div_cancel' hd_dvd, hgcd, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  · intro _ _; rfl

/-- Disjoint Farey arc decomposition on `GoldbachVaughan.q4r A0 L Y`. -/
lemma qdl_local {A0 L Y : ℝ} (hLA0 : 1 ≤ L ^ A0) (hY : 8 * (L ^ A0) ^ 3 < Y) (K : ℤ) :
    (∫ φ in GoldbachVaughan.q4r A0 L Y, GoldbachVaughan.eC (φ * (K : ℝ))) =
      (Y : ℂ)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊,
          ∑ j ∈ (range q).filter (fun j => j.Coprime q),
            ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
              GoldbachVaughan.eC (((j : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ)) := by
  have hLA0_pos : 0 < L ^ A0 := by linarith
  have hY_pos : 0 < Y := by nlinarith [pow_pos hLA0_pos 3]
  let Q : ℕ := ⌊L ^ A0⌋₊
  let δ : ℝ := 2 * L ^ A0 / Y
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h4δ : 4 * δ < (L ^ A0)⁻¹ ^ 2 := by
    dsimp [δ]
    rw [inv_pow, ← one_div, show 4 * (2 * L ^ A0 / Y) = 8 * L ^ A0 / Y by ring,
      div_lt_div_iff₀ hY_pos (pow_pos hLA0_pos 2), one_mul]
    calc 8 * L ^ A0 * (L ^ A0) ^ 2 = 8 * (L ^ A0) ^ 3 := by ring
      _ < Y := hY
  have hδ_lt : δ < 1 / 4 := by
    have h1 : (L ^ A0)⁻¹ ^ 2 ≤ 1 := by
      have : (L ^ A0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLA0
      nlinarith [inv_nonneg.mpr hLA0_pos.le]
    linarith
  let arc (q j : ℕ) : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)
  let baseIdx : Finset (ℕ × ℕ) :=
    (Icc 1 Q).biUnion fun q => ((range q).filter (fun j => j.Coprime q)).image fun j => (q, j)
  let allIdx : Finset (ℕ × ℕ) := insert (1, 1) baseIdx
  have h11_not : (1, 1) ∉ baseIdx := by simp [baseIdx]
  have hunion : GoldbachVaughan.q4r A0 L Y = ⋃ p ∈ allIdx, arc p.1 p.2 := by
    ext φ
    simp only [GoldbachVaughan.q4r, Set.mem_setOf_eq, Set.mem_iUnion, arc, Set.mem_inter_iff,
      Set.mem_Icc, abs_le, allIdx, baseIdx, mem_insert, mem_biUnion, mem_Icc, mem_image,
      mem_filter, mem_range]
    constructor
    · rintro ⟨hIco, q, hq1, hqL, j, hjq, hcop, hlo, hhi⟩
      have hqQ : q ≤ Q := Nat.le_floor hqL
      by_cases hj_eq : j = q
      · have hq_eq : q = 1 := by rw [hj_eq] at hcop; simpa [Nat.coprime_self] using hcop
        have hj1 : j = 1 := hj_eq.trans hq_eq
        rw [hq_eq, hj1] at hlo hhi
        exact ⟨(1, 1), Or.inl rfl, hIco, by linarith, by linarith⟩
      · have hjlt : j < q := lt_of_le_of_ne hjq hj_eq
        exact ⟨(q, j), Or.inr ⟨q, ⟨hq1, hqQ⟩, j, ⟨hjlt, hcop⟩, rfl⟩, hIco, by linarith, by linarith⟩
    · rintro ⟨⟨q, j⟩, hp, hIco, hlo, hhi⟩
      rcases hp with h11 | ⟨q', ⟨hq1, hqQ⟩, j', ⟨hjlt, hcop⟩, hpeq⟩
      · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
        exact ⟨hIco, 1, le_rfl, by simpa using hLA0, 1, le_rfl, Nat.coprime_one_left 1,
          by linarith, by linarith⟩
      · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
        have hqL : (q' : ℝ) ≤ L ^ A0 := (Nat.cast_le.mpr hqQ).trans (Nat.floor_le hLA0_pos.le)
        exact ⟨hIco, q', hq1, hqL, j', hjlt.le, hcop, by linarith, by linarith⟩
  have hdisj : Set.PairwiseDisjoint (allIdx : Set (ℕ × ℕ)) (fun p => arc p.1 p.2) := by
    intro p1 hp1 p2 hp2 hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro φ h1 h2
    have hmem : ∀ p ∈ allIdx, 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ L ^ A0 ∧ p.2.Coprime p.1 := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp'
      · exact ⟨le_rfl, hLA0, Nat.coprime_one_left 1⟩
      · obtain ⟨q, hq, hq'⟩ := mem_biUnion.mp hp'
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hq'
        exact ⟨(mem_Icc.mp hq).1, (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hLA0_pos.le),
          (mem_filter.mp hj).2⟩
    obtain ⟨hq1, hq1L, hc1⟩ := hmem p1 hp1
    obtain ⟨hq2, hq2L, hc2⟩ := hmem p2 hp2
    have hq1_pos : (0 : ℝ) < (p1.1 : ℝ) := Nat.cast_pos.mpr hq1
    have hq2_pos : (0 : ℝ) < (p2.1 : ℝ) := Nat.cast_pos.mpr hq2
    have hfrac_ne : (p1.2 : ℝ) / (p1.1 : ℝ) ≠ (p2.2 : ℝ) / (p2.1 : ℝ) := by
      intro heq
      have hmul : p1.2 * p2.1 = p2.2 * p1.1 := by
        have hR : (p1.2 : ℝ) * (p2.1 : ℝ) = (p2.2 : ℝ) * (p1.1 : ℝ) := by
          field_simp [hq1_pos.ne', hq2_pos.ne'] at heq; linarith
        exact_mod_cast hR
      have hd1 : p1.1 ∣ p2.1 := hc1.symm.dvd_of_dvd_mul_left ⟨p2.2, by rw [mul_comm p1.1, ← hmul]⟩
      have hd2 : p2.1 ∣ p1.1 := hc2.symm.dvd_of_dvd_mul_left ⟨p1.2, by rw [mul_comm p2.1, hmul]⟩
      have he1 : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
      have he2 : p1.2 = p2.2 := by rw [he1] at hmul; exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      exact hne (Prod.ext he1 he2)
    have hnum_ne : (p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ) ≠ 0 := by
      intro hz; apply hfrac_ne
      have hR : (p1.2 : ℝ) * (p2.1 : ℝ) - (p2.2 : ℝ) * (p1.1 : ℝ) = 0 := by exact_mod_cast hz
      field_simp [hq1_pos.ne', hq2_pos.ne']; linarith
    have hgap : (L ^ A0)⁻¹ ^ 2 ≤ |(p1.2 : ℝ) / (p1.1 : ℝ) - (p2.2 : ℝ) / (p2.1 : ℝ)| := by
      have hsub : (p1.2 : ℝ) / (p1.1 : ℝ) - (p2.2 : ℝ) / (p2.1 : ℝ) =
          (((p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ) : ℤ) : ℝ) / ((p1.1 : ℝ) * (p2.1 : ℝ)) := by
        push_cast; field_simp [hq1_pos.ne', hq2_pos.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
      have habs1 : (1 : ℝ) ≤ |(((p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ) : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ)| := Int.one_le_abs hnum_ne
        exact_mod_cast this
      have hden : (p1.1 : ℝ) * (p2.1 : ℝ) ≤ (L ^ A0) ^ 2 := by
        rw [sq]; exact mul_le_mul hq1L hq2L hq2_pos.le hLA0_pos.le
      rw [inv_pow, ← one_div]
      exact div_le_div₀ (by positivity) habs1 (mul_pos hq1_pos hq2_pos) hden
    have hc1' : |φ - (p1.2 : ℝ) / (p1.1 : ℝ)| ≤ δ := abs_le.mpr ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩
    have hc2' : |φ - (p2.2 : ℝ) / (p2.1 : ℝ)| ≤ δ := abs_le.mpr ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
    have hle : |(p1.2 : ℝ) / (p1.1 : ℝ) - (p2.2 : ℝ) / (p2.1 : ℝ)| ≤ 2 * δ := by
      have : (p1.2 : ℝ) / (p1.1 : ℝ) - (p2.2 : ℝ) / (p2.1 : ℝ) =
          (φ - (p2.2 : ℝ) / (p2.1 : ℝ)) - (φ - (p1.2 : ℝ) / (p1.1 : ℝ)) := by ring
      rw [this]
      calc |(φ - (p2.2 : ℝ) / (p2.1 : ℝ)) - (φ - (p1.2 : ℝ) / (p1.1 : ℝ))|
          ≤ |φ - (p2.2 : ℝ) / (p2.1 : ℝ)| + |φ - (p1.2 : ℝ) / (p1.1 : ℝ)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add hc2' hc1'
        _ = 2 * δ := by ring
    linarith
  have hcont : Continuous (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) := by
    unfold GoldbachVaughan.eC
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hint : ∀ p ∈ allIdx, IntegrableOn (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) (arc p.1 p.2) :=
    fun p _ => (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (fun φ hφ => ⟨hφ.1.1, hφ.1.2.le⟩)
  have hmeas : ∀ p ∈ allIdx, MeasurableSet (arc p.1 p.2) :=
    fun _ _ => measurableSet_Ico.inter measurableSet_Icc
  rw [hunion, MeasureTheory.integral_biUnion_finset allIdx hmeas hdisj hint, Finset.sum_insert h11_not]
  have hshift : ∀ c : ℝ,
      (∫ φ in Set.Icc (c - δ) (c + δ), GoldbachVaughan.eC (φ * (K : ℝ))) =
        (Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          GoldbachVaughan.eC ((c + ω / Y) * (K : ℝ)) := fun c => by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ => (Set.Icc (c - δ) (c + δ)).indicator (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) (c + u))
      (Y⁻¹)
    rw [MeasureTheory.integral_add_left_eq_self] at hcomp
    rw [inv_inv, abs_of_pos hY_pos] at hcomp
    have hind :
        (∫ x : ℝ, (Set.Icc (c - δ) (c + δ)).indicator (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) (c + Y⁻¹ * x)) =
        ∫ x : ℝ, (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)).indicator
          (fun ω : ℝ => GoldbachVaughan.eC ((c + ω / Y) * (K : ℝ))) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have hiff : c + Y⁻¹ * ω ∈ Set.Icc (c - δ) (c + δ) ↔ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0) := by
        simp only [Set.mem_Icc, δ]
        have hYne : Y ≠ 0 := hY_pos.ne'
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : -(2 * L ^ A0 / Y) ≤ Y⁻¹ * ω := by linarith
          have h2' : Y⁻¹ * ω ≤ 2 * L ^ A0 / Y := by linarith
          have hmul1 := mul_le_mul_of_nonneg_left h1' hY_pos.le
          have hmul2 := mul_le_mul_of_nonneg_left h2' hY_pos.le
          field_simp [hYne] at hmul1 hmul2
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have ha : -(2 * L ^ A0 / Y) ≤ Y⁻¹ * ω := by
            rw [← neg_div, ← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (by linarith) hY_pos.le
          have hb : Y⁻¹ * ω ≤ 2 * L ^ A0 / Y := by
            rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right h2 hY_pos.le
          exact ⟨by linarith, by linarith⟩
      dsimp only
      by_cases hmem : ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0)
      · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem, div_eq_inv_mul]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
    have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY_pos.ne'
    rw [Complex.real_smul] at hcomp
    calc (∫ x : ℝ, (Set.Icc (c - δ) (c + δ)).indicator (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) x)
        = (Y : ℂ)⁻¹ * ((Y : ℂ) * ∫ x : ℝ, (Set.Icc (c - δ) (c + δ)).indicator (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) x) := by
          rw [inv_mul_cancel_left₀ hYc]
      _ = (Y : ℂ)⁻¹ * ∫ x : ℝ, (Set.Icc (c - δ) (c + δ)).indicator (fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ))) (c + Y⁻¹ * x) := by
          rw [← hcomp]
      _ = (Y : ℂ)⁻¹ * ∫ x : ℝ, (Set.Icc (-2 * L ^ A0) (2 * L ^ A0)).indicator
            (fun ω : ℝ => GoldbachVaughan.eC ((c + ω / Y) * (K : ℝ))) x := by rw [hind]
  have h10_mem : (1, 0) ∈ baseIdx := by
    simp only [baseIdx, mem_biUnion, mem_Icc, mem_image, mem_filter, mem_range]
    exact ⟨1, ⟨le_rfl, Nat.le_floor hLA0⟩, 0, ⟨zero_lt_one, Nat.coprime_zero_left 1 |>.mpr rfl⟩, rfl⟩
  have hsplit10 :
      (∫ φ in arc 1 1, GoldbachVaughan.eC (φ * (K : ℝ))) +
        ∑ p ∈ baseIdx, ∫ φ in arc p.1 p.2, GoldbachVaughan.eC (φ * (K : ℝ)) =
      ((∫ φ in arc 1 1, GoldbachVaughan.eC (φ * (K : ℝ))) +
        ∫ φ in arc 1 0, GoldbachVaughan.eC (φ * (K : ℝ))) +
        ∑ p ∈ baseIdx.erase (1, 0), ∫ φ in arc p.1 p.2, GoldbachVaughan.eC (φ * (K : ℝ)) := by
    rw [← Finset.add_sum_erase baseIdx _ h10_mem]; ring
  have hmerge10 :
      (∫ φ in arc 1 1, GoldbachVaughan.eC (φ * (K : ℝ))) +
        (∫ φ in arc 1 0, GoldbachVaughan.eC (φ * (K : ℝ))) =
      (Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        GoldbachVaughan.eC (((0 : ℝ) / (1 : ℝ) + ω / Y) * (K : ℝ)) := by
    have ha11 : arc 1 1 = Set.Ico (1 - δ) 1 := by
      ext φ; simp only [arc, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, Nat.cast_one, div_one]
      constructor
      · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, ⟨h1, by linarith⟩⟩
    have ha10 : arc 1 0 = Set.Icc 0 δ := by
      ext φ; simp only [arc, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, Nat.cast_zero, Nat.cast_one, zero_div]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hper : (∫ φ in Set.Ico (1 - δ) 1, GoldbachVaughan.eC (φ * (K : ℝ))) =
        ∫ φ in Set.Ico (-δ) 0, GoldbachVaughan.eC (φ * (K : ℝ)) := by
      have h1 : ∀ φ : ℝ, GoldbachVaughan.eC ((φ + 1) * (K : ℝ)) = GoldbachVaughan.eC (φ * (K : ℝ)) := fun φ => by
        unfold GoldbachVaughan.eC
        have harg : 2 * Real.pi * Complex.I * (((φ + 1) * (K : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * ((φ * (K : ℝ) : ℝ) : ℂ) + (K : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [← MeasureTheory.integral_indicator measurableSet_Ico,
        ← MeasureTheory.integral_indicator measurableSet_Ico,
        ← MeasureTheory.integral_add_right_eq_self (Set.indicator (Set.Ico (1 - δ) 1) (fun φ => GoldbachVaughan.eC (φ * (K : ℝ)))) 1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
      dsimp only
      by_cases hφ : φ ∈ Set.Ico (-δ) 0
      · have hφ1 : φ + 1 ∈ Set.Ico (1 - δ) 1 := by simp only [Set.mem_Ico] at hφ ⊢; constructor <;> linarith
        simp only [Set.indicator_of_mem hφ1, Set.indicator_of_mem hφ, h1]
      · have hφ1 : φ + 1 ∉ Set.Ico (1 - δ) 1 := by
          simp only [Set.mem_Ico] at hφ ⊢; intro ⟨ha, hb⟩; exact hφ ⟨by linarith, by linarith⟩
        simp only [Set.indicator_of_notMem hφ1, Set.indicator_of_notMem hφ]
    rw [ha11, ha10, hper]
    have hjoin : (∫ φ in Set.Ico (-δ) 0, GoldbachVaughan.eC (φ * (K : ℝ))) +
        (∫ φ in Set.Icc 0 δ, GoldbachVaughan.eC (φ * (K : ℝ))) =
        ∫ φ in Set.Icc (-δ) δ, GoldbachVaughan.eC (φ * (K : ℝ)) := by
      have hu : Set.Ico (-δ) 0 ∪ Set.Icc 0 δ = Set.Icc (-δ) δ := by
        ext φ; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          by_cases h0 : φ < 0
          · exact Or.inl ⟨h1, h0⟩
          · exact Or.inr ⟨le_of_not_gt h0, h2⟩
      have hd : Disjoint (Set.Ico (-δ) 0) (Set.Icc 0 δ) := by
        rw [Set.disjoint_left]; intro φ h1 h2; linarith [h1.2, h2.1]
      rw [← hu, setIntegral_union hd measurableSet_Icc
        ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
        (hcont.continuousOn.integrableOn_compact isCompact_Icc)]
    rw [hjoin]; simpa using hshift 0
  have hrest : ∀ p ∈ baseIdx.erase (1, 0),
      (∫ φ in arc p.1 p.2, GoldbachVaughan.eC (φ * (K : ℝ))) =
        (Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          GoldbachVaughan.eC (((p.2 : ℝ) / (p.1 : ℝ) + ω / Y) * (K : ℝ)) := by
    intro p hp
    have hne : p ≠ (1, 0) := (mem_erase.mp hp).1
    obtain ⟨q, hq, hq'⟩ := mem_biUnion.mp (mem_erase.mp hp).2
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq'
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (mem_Icc.mp hq).2
    have hjlt : j < q := mem_range.mp (mem_filter.mp hj).1
    have hcop : j.Coprime q := (mem_filter.mp hj).2
    have hq2 : 2 ≤ q := by
      by_contra hlt; have hq_eq : q = 1 := by omega
      subst hq_eq; have hj0 : j = 0 := by omega
      subst hj0; exact hne rfl
    have hj1 : 1 ≤ j := by
      by_contra hj0; have hj_eq : j = 0 := by omega
      subst hj_eq; have : q = 1 := by simpa using hcop
      omega
    have hqL : (q : ℝ) ≤ L ^ A0 := (Nat.cast_le.mpr hqQ).trans (Nat.floor_le hLA0_pos.le)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hδ_lt_inv : δ < (q : ℝ)⁻¹ := by
      have h1 : (L ^ A0)⁻¹ ^ 2 ≤ (L ^ A0)⁻¹ := by
        rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr hLA0_pos.le) (inv_le_one_of_one_le₀ hLA0)
      have h2 : (L ^ A0)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hq_pos hqL
      linarith
    have harc_eq : arc q j = Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ) := by
      ext φ; simp only [arc, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, and_iff_right_iff_imp]
      rintro ⟨hlo, hhi⟩
      have hlow : (q : ℝ)⁻¹ ≤ (j : ℝ) / (q : ℝ) := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hj1) hq_pos.le
      have hhigh : (j : ℝ) / (q : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
        have : ((j : ℝ) + 1) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast (by omega : j + 1 ≤ q))
        rw [add_div, ← inv_eq_one_div] at this; linarith
      exact ⟨by linarith, by linarith⟩
    rw [harc_eq]; exact hshift ((j : ℝ) / (q : ℝ))
  have hreasm :
      ((Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), GoldbachVaughan.eC (((0 : ℝ) / (1 : ℝ) + ω / Y) * (K : ℝ))) +
        ∑ p ∈ baseIdx.erase (1, 0),
          (Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
            GoldbachVaughan.eC (((p.2 : ℝ) / (p.1 : ℝ) + ω / Y) * (K : ℝ)) =
      (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 Q, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
          GoldbachVaughan.eC (((j : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ)) := by
    have hadd := Finset.add_sum_erase baseIdx
      (fun p : ℕ × ℕ => (Y : ℂ)⁻¹ * ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        GoldbachVaughan.eC (((p.2 : ℝ) / (p.1 : ℝ) + ω / Y) * (K : ℝ))) h10_mem
    simp only [Nat.cast_zero, Nat.cast_one] at hadd
    rw [hadd, ← Finset.mul_sum]; congr 1
    dsimp [baseIdx]
    rw [Finset.sum_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image]
      intro j₁ _ j₂ _ heq; exact (Prod.mk.inj heq).2
    · intro q₁ _ q₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨j₁, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨j₂, _, heq⟩ := mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsplit10, hmerge10, sum_congr rfl hrest, hreasm]

/-! ### Part 2: Ramaré product set `A_set` multiplicativity and dyadic `q2l` factorization -/

/-- The `k`-prime product set built from `P : PrimePoolData k`. -/
def prodSet {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) : Finset ℕ :=
  (Fintype.piFinset P.pool).image (fun f => ∏ i : Fin k, f i)

/-- Prime product map on `Fintype.piFinset P.pool` is injective by unique prime factorization
and pairwise disjointness of `P.pool i`. -/
lemma prodSet_injOn {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) :
    Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i) (Fintype.piFinset P.pool : Set (Fin k → ℕ)) := by
  intro f₁ hf₁ f₂ hf₂ heq
  have hf₁' : ∀ i, f₁ i ∈ P.pool i := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf₁)
  have hf₂' : ∀ i, f₂ i ∈ P.pool i := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf₂)
  funext i
  have hp1 : (f₁ i).Prime := P.prime_mem i (f₁ i) (hf₁' i)
  dsimp only at heq
  have hdvd : f₁ i ∣ ∏ j : Fin k, f₂ j := by
    rw [← heq]; exact Finset.dvd_prod_of_mem f₁ (mem_univ i)
  have hex : ∃ j ∈ (univ : Finset (Fin k)), f₁ i ∣ f₂ j := nat_prime_dvd_finset_prod_local hp1 hdvd
  obtain ⟨j, _, hdv⟩ := hex
  have hp2 : (f₂ j).Prime := P.prime_mem j (f₂ j) (hf₂' j)
  have heq_p : f₁ i = f₂ j := ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hdv)
  have hij : i = j := by
    by_contra hne
    have hdisj := P.disjoint_pools i j hne
    exact Finset.disjoint_left.mp hdisj (hf₁' i) (heq_p ▸ hf₂' j)
  subst hij; exact heq_p

/-- Complete multiplicativity turns sums over `prodSet P` into products over `Fin k`. -/
lemma sum_prodSet_mult {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (F : ℕ → ℂ) (hF1 : F 1 = 1) (hFmul : ∀ a b, F (a * b) = F a * F b) :
    ∑ b ∈ prodSet P, F b = ∏ i : Fin k, ∑ p ∈ P.pool i, F p := by
  have hFprod : ∀ (s : Finset (Fin k)) (f : Fin k → ℕ),
      F (∏ i ∈ s, f i) = ∏ i ∈ s, F (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hF1]
    | insert a s ha ih => rw [prod_insert ha, prod_insert ha, hFmul, ih]
  unfold prodSet
  rw [Finset.sum_image (fun f₁ hf₁ f₂ hf₂ heq => prodSet_injOn P hf₁ hf₂ heq)]
  simp_rw [hFprod]
  exact (prod_finset_sum_piFinset P.pool (fun _ p => F p)).symm

/-- Every element of `prodSet P` is positive and coprime to any modulus `M` coprime to all pool primes. -/
lemma prodSet_mem_props {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) {M : ℕ}
    (hcop : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime M) {b : ℕ} (hb : b ∈ prodSet P) :
    1 ≤ b ∧ b.Coprime M := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
  have hf' : ∀ i, f i ∈ P.pool i := Fintype.mem_piFinset.mp hf
  refine ⟨Finset.one_le_prod' fun i _ => (P.prime_mem i _ (hf' i)).one_le, ?_⟩
  exact Nat.Coprime.prod_left fun i _ => hcop i (f i) (hf' i)

/-- Reciprocal sum over `prodSet P` equals `∏ i, P.V i` when `P.V i = ∑ p ∈ P.pool i, 1/p`. -/
lemma sum_prodSet_inv {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) :
    ∑ b ∈ prodSet P, (1 : ℝ) / (b : ℝ) = ∏ i : Fin k, P.V i := by
  unfold prodSet
  rw [Finset.sum_image (prodSet_injOn P)]
  simp_rw [hV_eq]
  rw [prod_finset_sum_piFinset P.pool (fun _ p => (1 : ℝ) / (p : ℝ))]
  refine sum_congr rfl fun f _ => ?_
  rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun i _ => (one_div _).symm

/-- Normalized Ramaré-pool exponential sum mod `Q`. -/
def Anorm {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (V : ℝ) (j : ℤ)
    (q : ℕ) (j_arc : ℤ) (ω : ℝ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) : ℂ :=
  (((2 : ℝ) ^ j * V : ℝ) : ℂ)⁻¹ *
    ∑ b ∈ prodSet P, (GoldbachVaughan.jv j b : ℂ) *
      GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
      χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)

/-- Uniform trivial bound `‖Anorm ...‖ ≤ 4`. -/
lemma Anorm_le_four {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω : ℝ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ τ‖ ≤ 4 := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  unfold Anorm
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hY_pos.le hV_pos.le)]
  have hsum : ‖∑ b ∈ prodSet P, (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
        χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)‖ ≤ 4 * (Y * V) := by
    calc ‖∑ b ∈ prodSet P, _‖
        ≤ ∑ b ∈ prodSet P, ‖(GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
            χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ prodSet P, 4 * Y / (b : ℝ) := by
          refine sum_le_sum fun b hb => ?_
          by_cases hjv : GoldbachVaughan.jv j b = 0
          · simp only [hjv, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
          · have h0v := GoldbachVaughan.q0v hjv
            have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr h0v.1
            have heC : ‖GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ))‖ = 1 := by
              unfold GoldbachVaughan.eC
              rw [Complex.norm_exp]; simp
            have hcpow : ‖(b : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
              rw [Complex.norm_natCast_cpow_of_pos h0v.1]; simp
            have hχ : ‖χ (b : ZMod Q)‖ ≤ 1 := χ.norm_le_one _
            have hjv_le : ‖(GoldbachVaughan.jv j b : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]
              exact GoldbachVaughan.q2s j b
            rw [norm_mul, norm_mul, norm_mul, heC, hcpow, mul_one, mul_one]
            have h1 : ‖(GoldbachVaughan.jv j b : ℂ)‖ * ‖χ (b : ZMod Q)‖ ≤ 1 :=
              (mul_le_mul hjv_le hχ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have h4Y : 1 ≤ 4 * Y / (b : ℝ) := by
              rw [one_le_div hb_pos]; exact h0v.2.2.le
            exact h1.trans h4Y
      _ = 4 * Y * ∑ b ∈ prodSet P, (1 : ℝ) / (b : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => by ring
      _ = 4 * (Y * V) := by rw [sum_prodSet_inv P hV_eq]; ring
  calc (Y * V)⁻¹ * ‖∑ b ∈ prodSet P, _‖
      ≤ (Y * V)⁻¹ * (4 * (Y * V)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 := by field_simp [(mul_pos hY_pos hV_pos).ne']

/-- Dyadic `q2l` factorization bound for `‖Anorm‖^2` on `pool 0`. -/
lemma Anorm_sq_dyadic_q2l_bound {k : ℕ} (hk : 1 ≤ k) (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hV0_lo : (1 / 8 : ℝ) ≤ P.V ⟨0, hk⟩)
    {q h Q : ℕ} [NeZero q] [NeZero h] [NeZero Q]
    (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h)
    (hcop : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime (q * h))
    {dyadP : Finset ℕ}
    (hcover : ∀ p ∈ P.pool ⟨0, hk⟩, ∃ P0 ∈ dyadP, P0 ≤ p ∧ p < 2 * P0)
    (hdyad_disj : ∀ P1 ∈ dyadP, ∀ P2 ∈ dyadP, P1 ≠ P2 →
      Disjoint ((P.pool ⟨0, hk⟩).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
        ((P.pool ⟨0, hk⟩).filter (fun p => P2 ≤ p ∧ p < 2 * P2)))
    (j : ℤ) (j_arc : ℤ) (ω : ℝ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ τ‖ ^ 2 ≤
      (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
        ∑ ψ : DirichletCharacter ℂ q,
          ∑ P0 ∈ dyadP,
            ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
              ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                (fun _ => 1) (q * h)
                (χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd) (τ + ξ')‖ ^ 2 := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hI_q46 := GoldbachMod8a.q64 (-ω)
  rw [abs_neg] at hI_q46
  let χψ (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (q * h) :=
    χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd
  -- Step 1: rewrite Anorm using qau (mod q) + qlm (smooth bump Mellin)
  have hAnorm_eq :
      Anorm P V j q j_arc ω Q χ τ =
        ∑ ψ : DirichletCharacter ℂ q, GoldbachQuasiRh.q2t q j_arc ψ *
          ∫ ξ' : ℝ, GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) *
            ((V : ℂ)⁻¹ * ∑ b ∈ prodSet P, χψ ψ (b : ZMod (q * h)) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (b : ℂ)) := by
    unfold Anorm
    -- First expand each summand via qau and qlm
    have hterm : ∀ b ∈ prodSet P,
        ((Y * V : ℝ) : ℂ)⁻¹ *
          ((GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
            χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)) =
        ∑ ψ : DirichletCharacter ℂ q, GoldbachQuasiRh.q2t q j_arc ψ *
          ∫ ξ' : ℝ, GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) *
            ((V : ℂ)⁻¹ * (χψ ψ (b : ZMod (q * h)) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (b : ℂ))) := by
      intro b hb
      obtain ⟨hb1, hb_cop⟩ := prodSet_mem_props P hcop hb
      have hb_pos : 0 < b := hb1
      have hb_cop_q : b.Coprime q := hb_cop.coprime_dvd_right hq_dvd
      have hb_cop_Q : b.Coprime Q := hb_cop.coprime_dvd_right hQ_dvd
      have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      have hY_ne : (Y : ℂ) ≠ 0 := by exact_mod_cast hY_pos.ne'
      have hV_ne : (V : ℂ) ≠ 0 := by exact_mod_cast hV_pos.ne'
      -- eC split
      have heC_split : GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) =
          GoldbachQuasiRh.q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
            GoldbachQuasiRh.q2h (-(-ω) * (b : ℝ) / Y) := by
        change GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) =
          GoldbachVaughan.eC ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
            GoldbachVaughan.eC (-(-ω) * (b : ℝ) / Y)
        rw [← GoldbachVaughan.qj1]; congr 1; ring
      -- qau expansion
      have hqau := GoldbachQuasiRh.qau q j_arc hb_cop_q
      -- qlm expansion
      have hqlm := GoldbachMod8a.qlm (-ω) hY_pos j rfl hb1
      -- character product lift identity
      have hchar : ∀ ψ : DirichletCharacter ℂ q,
          ψ (b : ZMod q) * χ (b : ZMod Q) = χψ ψ (b : ZMod (q * h)) := fun ψ => by
        dsimp only [χψ]
        rw [MulChar.mul_apply]
        let hu := ZMod.unitOfCoprime b hb_cop
        have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hQ_dvd hu
        have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hq_dvd hu
        dsimp only [hu] at h1 h2
        rw [ZMod.coe_unitOfCoprime] at h1 h2
        rw [h1, h2, ZMod.cast_natCast hQ_dvd, ZMod.cast_natCast hq_dvd, mul_comm]
      -- Combine everything
      have hlhs_rew :
          ((Y * V : ℝ) : ℂ)⁻¹ *
            ((GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
              χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)) =
          (∑ ψ : DirichletCharacter ℂ q, GoldbachQuasiRh.q2t q j_arc ψ * χψ ψ (b : ZMod (q * h))) *
            ((V : ℂ)⁻¹ * (((((b : ℝ) / Y * GoldbachVaughan.jv j b : ℝ) : ℂ) *
              GoldbachQuasiRh.q2h (-(-ω) * (b : ℝ) / Y)) * (b : ℂ) ^ ((τ : ℂ) * I) / (b : ℂ))) := by
        rw [heC_split, hqau]
        have hsum_char :
            (∑ ψ : DirichletCharacter ℂ q, GoldbachQuasiRh.q2t q j_arc ψ * ψ (b : ZMod q)) * χ (b : ZMod Q) =
              ∑ ψ : DirichletCharacter ℂ q, GoldbachQuasiRh.q2t q j_arc ψ * χψ ψ (b : ZMod (q * h)) := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun ψ _ => by rw [mul_assoc, hchar ψ]
        rw [← hsum_char]
        push_cast
        field_simp [hb_ne, hY_ne, hV_ne]
      rw [hlhs_rew, hqlm, Finset.sum_mul]
      refine sum_congr rfl fun ψ _ => ?_
      rw [mul_assoc]
      congr 1
      have hpull :
          χψ ψ (b : ZMod (q * h)) *
            ((V : ℂ)⁻¹ *
              ((∫ ξ' : ℝ, GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) * (b : ℂ) ^ ((ξ' : ℂ) * I)) *
                (b : ℂ) ^ ((τ : ℂ) * I) / (b : ℂ))) =
          ∫ ξ' : ℝ, (χψ ψ (b : ZMod (q * h)) * (V : ℂ)⁻¹ * (b : ℂ) ^ ((τ : ℂ) * I) / (b : ℂ)) *
            (GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) * (b : ℂ) ^ ((ξ' : ℂ) * I)) := by
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hpull]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => ?_)
      have hcpow_add : (b : ℂ) ^ ((τ : ℂ) * I) * (b : ℂ) ^ ((ξ' : ℂ) * I) =
          (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) := by
        rw [← Complex.cpow_add _ _ hb_ne]; congr 1; push_cast; ring
      calc (χψ ψ (b : ZMod (q * h)) * (V : ℂ)⁻¹ * (b : ℂ) ^ ((τ : ℂ) * I) / (b : ℂ)) *
            (GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) * (b : ℂ) ^ ((ξ' : ℂ) * I))
          = GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) *
              ((V : ℂ)⁻¹ * (χψ ψ (b : ZMod (q * h)) *
                ((b : ℂ) ^ ((τ : ℂ) * I) * (b : ℂ) ^ ((ξ' : ℂ) * I)) / (b : ℂ))) := by ring
        _ = _ := by rw [hcpow_add]
    rw [Finset.mul_sum]
    rw [sum_congr rfl fun b hb => hterm b hb]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    -- Swap finite sum over b ∈ prodSet P with integral over ξ'
    have hint_b : ∀ b ∈ prodSet P,
        Integrable (fun ξ' : ℝ => GoldbachMod8a.q46 (-ω) ξ' * (Y : ℂ) ^ (-(ξ' : ℂ) * I) *
          ((V : ℂ)⁻¹ * (χψ ψ (b : ZMod (q * h)) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (b : ℂ)))) volume := by
      intro b hb
      obtain ⟨hb1, _⟩ := prodSet_mem_props P hcop hb
      have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hmeas_cpow : ∀ (r : ℝ) (hr : 0 < r) (s : ℝ → ℝ), Continuous s →
          Continuous (fun ξ' : ℝ => (r : ℂ) ^ ((s ξ' : ℂ) * I)) := fun r hr s hs => by
        have : (fun ξ' : ℝ => (r : ℂ) ^ ((s ξ' : ℂ) * I)) =
            fun ξ' => Complex.exp (Complex.log (r : ℂ) * ((s ξ' : ℂ) * I)) := by
          funext ξ'; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne') _
        rw [this]
        exact Complex.continuous_exp.comp
          (continuous_const.mul ((Complex.continuous_ofReal.comp hs).mul continuous_const))
      have hcont1 := hmeas_cpow Y hY_pos (fun ξ' => -ξ') continuous_neg
      have hcont2 := hmeas_cpow (b : ℝ) (Nat.cast_pos.mpr hb1) (fun ξ' => τ + ξ') (continuous_const.add continuous_id)
      have hq46_cont : Continuous (fun ξ' => GoldbachMod8a.q46 (-ω) ξ') := by
        unfold GoldbachMod8a.q46
        have hf : Continuous (𝓕 (GoldbachMod8a.q1b (-ω))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (GoldbachMod8a.q6n (-ω))
        exact continuous_const.mul (hf.comp (continuous_id.div_const (2 * Real.pi)))
      have hq46_meas : AEStronglyMeasurable (fun ξ' => GoldbachMod8a.q46 (-ω) ξ') volume :=
        hq46_cont.aestronglyMeasurable
      refine (hI_q46.1.const_mul (V⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun ξ' => ?_)
      · exact ((hq46_meas.mul hcont1.aestronglyMeasurable).mul
          (continuous_const.mul ((continuous_const.mul hcont2).div_const _)).aestronglyMeasurable)
      · have hnormY : ‖(Y : ℂ) ^ (-(ξ' : ℂ) * I)‖ = 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; simp
        have hnormb : ‖(b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)‖ = 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hb1]; simp
        rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, hnormY, hnormb, mul_one, mul_one,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg hV_pos.le]
        have h1 : ‖χψ ψ (b : ZMod (q * h))‖ / ‖(b : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_natCast]
          have hχ1 : ‖χψ ψ (b : ZMod (q * h))‖ ≤ 1 := (χψ ψ).norm_le_one _
          have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
          exact (div_le_one (by linarith)).mpr (hχ1.trans hb_ge1)
        calc ‖GoldbachMod8a.q46 (-ω) ξ'‖ * (V⁻¹ * (‖χψ ψ (b : ZMod (q * h))‖ / ‖(b : ℂ)‖))
            ≤ ‖GoldbachMod8a.q46 (-ω) ξ'‖ * (V⁻¹ * 1) := by gcongr
          _ = V⁻¹ * ‖GoldbachMod8a.q46 (-ω) ξ'‖ := by ring
    rw [← int_finset_sum _ hint_b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => ?_)
    simp_rw [← Finset.mul_sum]
  -- Step 2: Factor the multiplicative product over prodSet P and bound by 8 * ∑_{P0 ∈ dyadP} ‖q2l ...‖
  have hprod_le : ∀ (ψ : DirichletCharacter ℂ q) (ξ' : ℝ),
      ‖(V : ℂ)⁻¹ * ∑ b ∈ prodSet P, χψ ψ (b : ZMod (q * h)) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (b : ℂ)‖ ≤
        8 * ∑ P0 ∈ dyadP,
          ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := by
    intro ψ ξ'
    let F : ℕ → ℂ := fun n =>
      if n = 0 then 0 else χψ ψ (n : ZMod (q * h)) * (n : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (n : ℂ)
    have hF1 : F 1 = 1 := by simp [F]
    have hFmul : ∀ a b, F (a * b) = F a * F b := fun a b => by
      dsimp only [F]
      by_cases ha : a = 0
      · simp [ha]
      · by_cases hb : b = 0
        · simp [hb]
        · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
          simp only [ha, hb, hab, ↓reduceIte]
          have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
          have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
          have hcpow : ((a * b : ℕ) : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) =
              (a : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) := by
            rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
          rw [hcpow, Nat.cast_mul, map_mul, Nat.cast_mul]
          ring
    have hsum_eq : ∑ b ∈ prodSet P, χψ ψ (b : ZMod (q * h)) * (b : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (b : ℂ) =
        ∏ i : Fin k, ∑ p ∈ P.pool i, F p := by
      rw [← sum_prodSet_mult P F hF1 hFmul]
      refine sum_congr rfl fun b hb => ?_
      have hb1 := (prodSet_mem_props P hcop hb).1
      have hb0 : b ≠ 0 := by omega
      simp only [F, hb0, ↓reduceIte]
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV_pos.le, norm_prod]
    dsimp only [V]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hfac_le : ∀ i : Fin k, (P.V i)⁻¹ * ‖∑ p ∈ P.pool i, F p‖ ≤ 1 := fun i => by
      have hsum_le : ‖∑ p ∈ P.pool i, F p‖ ≤ P.V i := by
        rw [hV_eq i]
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hp_pos : 0 < p := (P.prime_mem i p hp).pos
        simp only [F, hp_pos.ne', ↓reduceIte, norm_div, norm_mul, Complex.norm_natCast]
        have hcp : ‖(p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)‖ = 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hp_pos]; simp
        rw [hcp, mul_one]
        exact div_le_div_of_nonneg_right ((χψ ψ).norm_le_one _) (Nat.cast_nonneg p)
      calc (P.V i)⁻¹ * ‖∑ p ∈ P.pool i, F p‖
          ≤ (P.V i)⁻¹ * P.V i := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (P.V_pos i).le)
        _ = 1 := inv_mul_cancel₀ (P.V_pos i).ne'
    have hprod_le_0 : ∏ i : Fin k, ((P.V i)⁻¹ * ‖∑ p ∈ P.pool i, F p‖) ≤
        (P.V ⟨0, hk⟩)⁻¹ * ‖∑ p ∈ P.pool ⟨0, hk⟩, F p‖ := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ ⟨0, hk⟩)]
      have hrest : ∏ i ∈ univ.erase (⟨0, hk⟩ : Fin k), ((P.V i)⁻¹ * ‖∑ p ∈ P.pool i, F p‖) ≤ 1 :=
        real_prod_le_one _ _ (fun i _ => by have := P.V_pos i; positivity) (fun i _ => hfac_le i)
      exact mul_le_of_le_one_right (by have := P.V_pos ⟨0, hk⟩; positivity) hrest
    have h0_eq : ∑ p ∈ P.pool ⟨0, hk⟩, F p =
        ∑ P0 ∈ dyadP, GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
          (fun _ => 1) (q * h) (χψ ψ) (τ + ξ') := by
      have hbiU : P.pool ⟨0, hk⟩ = dyadP.biUnion (fun P0 => (P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0)) := by
        ext p; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hp; obtain ⟨P0, hP0, h1, h2⟩ := hcover p hp; exact ⟨P0, hP0, hp, h1, h2⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      conv_lhs => rw [hbiU]
      rw [Finset.sum_biUnion hdyad_disj]
      refine sum_congr rfl fun P0 _ => ?_
      unfold GoldbachQuasiRh.q2l
      refine sum_congr rfl fun p hp => ?_
      have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
      simp [F, hp_pos.ne']
    have hV0_inv : (P.V ⟨0, hk⟩)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (P.V_pos ⟨0, hk⟩) (by norm_num)]; linarith
    calc ∏ i : Fin k, ((P.V i)⁻¹ * ‖∑ p ∈ P.pool i, F p‖)
        ≤ (P.V ⟨0, hk⟩)⁻¹ * ‖∑ p ∈ P.pool ⟨0, hk⟩, F p‖ := hprod_le_0
      _ ≤ 8 * ‖∑ p ∈ P.pool ⟨0, hk⟩, F p‖ := mul_le_mul_of_nonneg_right hV0_inv (norm_nonneg _)
      _ = 8 * ‖∑ P0 ∈ dyadP, GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := by rw [h0_eq]
      _ ≤ 8 * ∑ P0 ∈ dyadP, ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  -- Step 3: Apply triangle inequality + Cauchy-Schwarz over ψ, P0, ξ'
  have hnorm_le :
      ‖Anorm P V j q j_arc ω Q χ τ‖ ≤
        8 * ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
          ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
            ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
              (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := by
    rw [hAnorm_eq]
    calc ‖∑ ψ : DirichletCharacter ℂ q, _‖
        ≤ ∑ ψ : DirichletCharacter ℂ q, ‖GoldbachQuasiRh.q2t q j_arc ψ * ∫ ξ' : ℝ, _‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
            (8 * ∑ P0 ∈ dyadP, ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
              (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) := by
          refine sum_le_sum fun ψ _ => ?_
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (GoldbachQuasiRh.qan q j_arc ψ) (norm_nonneg _)).trans ?_
          rw [one_mul]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hint_rhs : Integrable (fun ξ' : ℝ => ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
              (8 * ∑ P0 ∈ dyadP, ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖)) volume := by
            have hcont_q2l : ∀ P0 ∈ dyadP, Continuous (fun ξ' : ℝ =>
                ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                  (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) := fun P0 _ => by
              refine continuous_norm.comp ?_
              unfold GoldbachQuasiRh.q2l
              refine cont_finset_sum _ fun p hp => ?_
              have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
              have hcp : Continuous (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) := by
                have : (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) =
                    fun ξ' => Complex.exp (Complex.log (p : ℂ) * (((τ + ξ' : ℝ) : ℂ) * I)) := by
                  funext ξ'; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne') _
                rw [this]
                exact Complex.continuous_exp.comp
                  (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const))
              exact (continuous_const.mul hcp).div_const _
            have hbd_sum : ∀ ξ' : ℝ,
                8 * ∑ P0 ∈ dyadP, ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                  (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ ≤ 8 * ((dyadP.card : ℝ) * (P.pool ⟨0, hk⟩).card) := fun ξ' => by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc ∑ P0 ∈ dyadP, ‖GoldbachQuasiRh.q2l _ _ _ _ _‖
                  ≤ ∑ _P0 ∈ dyadP, ((P.pool ⟨0, hk⟩).card : ℝ) := sum_le_sum fun P0 _ => by
                    unfold GoldbachQuasiRh.q2l
                    refine (norm_sum_le _ _).trans ?_
                    calc ∑ p ∈ (P.pool ⟨0, hk⟩).filter _, ‖1 * χψ ψ (p : ZMod (q * h)) * (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I) / (p : ℂ)‖
                        ≤ ∑ _p ∈ (P.pool ⟨0, hk⟩).filter _, (1 : ℝ) := sum_le_sum fun p hp => by
                          have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
                          rw [one_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hp_pos]; simp
                          exact (div_le_one (Nat.cast_pos.mpr hp_pos)).mpr
                            (((χψ ψ).norm_le_one _).trans (by exact_mod_cast hp_pos))
                      _ ≤ ((P.pool ⟨0, hk⟩).card : ℝ) := by
                          simp only [sum_const, nsmul_eq_mul, mul_one]
                          exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
                _ = (dyadP.card : ℝ) * ((P.pool ⟨0, hk⟩).card : ℝ) := by simp
            refine (hI_q46.1.const_mul (8 * ((dyadP.card : ℝ) * (P.pool ⟨0, hk⟩).card))).mono'
              (hI_q46.1.aestronglyMeasurable.mul (continuous_const.mul (cont_finset_sum _ hcont_q2l)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun ξ' => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left (hbd_sum ξ') (norm_nonneg _)).trans_eq (mul_comm _ _)
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint_rhs
            (Filter.Eventually.of_forall fun ξ' => ?_)
          dsimp only
          have hnormY : ‖(Y : ℂ) ^ (-(ξ' : ℂ) * I)‖ = 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; simp
          rw [norm_mul, norm_mul (GoldbachMod8a.q46 (-ω) ξ'), hnormY, mul_one]
          exact mul_le_mul_of_nonneg_left (hprod_le ψ ξ') (norm_nonneg _)
      _ = 8 * ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
            ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
              ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun ψ _ => ?_
          simp_rw [← mul_assoc, mul_comm ‖GoldbachMod8a.q46 (-ω) _‖ 8, mul_assoc]
          rw [MeasureTheory.integral_const_mul]
          congr 1
          simp_rw [Finset.mul_sum]
          have hint_P0 : ∀ P0 ∈ dyadP, Integrable (fun ξ' : ℝ => ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
              ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) volume := fun P0 _ => by
            have hcont : Continuous (fun ξ' : ℝ =>
                ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                  (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) := by
              refine continuous_norm.comp ?_; unfold GoldbachQuasiRh.q2l
              refine cont_finset_sum _ fun p hp => ?_
              have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
              have hcp : Continuous (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) := by
                have : (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) =
                    fun ξ' => Complex.exp (Complex.log (p : ℂ) * (((τ + ξ' : ℝ) : ℂ) * I)) := by
                  funext ξ'; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne') _
                rw [this]
                exact Complex.continuous_exp.comp
                  (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const))
              exact (continuous_const.mul hcp).div_const _
            refine (hI_q46.1.const_mul ((P.pool ⟨0, hk⟩).card : ℝ)).mono'
              (hI_q46.1.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun ξ' => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            have hle : ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
                (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ ≤ ((P.pool ⟨0, hk⟩).card : ℝ) := by
              unfold GoldbachQuasiRh.q2l
              refine (norm_sum_le _ _).trans ?_
              calc ∑ p ∈ (P.pool ⟨0, hk⟩).filter _, _ ≤ ∑ _p ∈ (P.pool ⟨0, hk⟩).filter _, (1 : ℝ) :=
                    sum_le_sum fun p hp => by
                      have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
                      rw [one_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hp_pos]; simp
                      exact (div_le_one (Nat.cast_pos.mpr hp_pos)).mpr
                        (((χψ ψ).norm_le_one _).trans (by exact_mod_cast hp_pos))
                _ ≤ ((P.pool ⟨0, hk⟩).card : ℝ) := by
                    simp only [sum_const, nsmul_eq_mul, mul_one]
                    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
            exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_comm _ _)
          exact int_finset_sum dyadP hint_P0
  -- Square and apply Cauchy-Schwarz over ψ, P0, and ξ'
  have hcs_ξ' : ∀ (ψ : DirichletCharacter ℂ q) (P0 : ℕ),
      (∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
        ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
          (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) ^ 2 ≤
      (12020 * (1 + |ω|)) *
        ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
          ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ ^ 2 := fun ψ P0 => by
    let g : ℝ → ℂ := fun ξ' => (‖GoldbachMod8a.q46 (-ω) ξ'‖ : ℂ)
    let u : ℝ → ℂ := fun ξ' => (‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
        (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ : ℂ)
    have hg : Integrable g volume := Complex.ofRealCLM.integrable_comp hI_q46.1
    have hu_cont : Continuous u := by
      refine Complex.continuous_ofReal.comp (continuous_norm.comp ?_)
      unfold GoldbachQuasiRh.q2l
      refine cont_finset_sum _ fun p hp => ?_
      have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
      have hcp : Continuous (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) := by
        have : (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) =
            fun ξ' => Complex.exp (Complex.log (p : ℂ) * (((τ + ξ' : ℝ) : ℂ) * I)) := by
          funext ξ'; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne') _
        rw [this]
        exact Complex.continuous_exp.comp
          (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const))
      exact (continuous_const.mul hcp).div_const _
    have hu_bd : ∀ ξ' : ℝ, ‖u ξ'‖ ≤ ((P.pool ⟨0, hk⟩).card : ℝ) := fun ξ' => by
      dsimp only [u]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      unfold GoldbachQuasiRh.q2l
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ (P.pool ⟨0, hk⟩).filter _, _ ≤ ∑ _p ∈ (P.pool ⟨0, hk⟩).filter _, (1 : ℝ) :=
            sum_le_sum fun p hp => by
              have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
              rw [one_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hp_pos]; simp
              exact (div_le_one (Nat.cast_pos.mpr hp_pos)).mpr
                (((χψ ψ).norm_le_one _).trans (by exact_mod_cast hp_pos))
        _ ≤ ((P.pool ⟨0, hk⟩).card : ℝ) := by
            simp only [sum_const, nsmul_eq_mul, mul_one]
            exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hcs := integral_cauchy_schwarz_weight hg hu_cont.aestronglyMeasurable hu_bd
    have hlhs : ‖∫ ξ' : ℝ, g ξ' * u ξ'‖ =
        ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
          ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := by
      have hcast : (∫ ξ' : ℝ, g ξ' * u ξ') =
          ((∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
            ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
              (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ : ℝ) : ℂ) := by
        simp only [g, u, ← Complex.ofReal_mul]
        exact integral_ofReal
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    have hgn : ∀ ξ', ‖g ξ'‖ = ‖GoldbachMod8a.q46 (-ω) ξ'‖ := fun ξ' => by
      dsimp only [g]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hun : ∀ ξ', ‖u ξ'‖ = ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
        (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ := fun ξ' => by
      dsimp only [u]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hlhs] at hcs
    simp_rw [hgn, hun] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hI_q46.2 (integral_nonneg fun _ => by positivity))
  have hcard_q : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ (q : ℝ) := by
    have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      simpa only [Nat.card_eq_fintype_card] using DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [h1]; exact_mod_cast Nat.totient_le q
  have hsq1 := sq_sum_le_card_mul_sum_sq_local (s := (univ : Finset (DirichletCharacter ℂ q)))
    (f := fun ψ => ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
      ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
        (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖)
  have hsq2 : ∀ ψ : DirichletCharacter ℂ q,
      (∑ P0 ∈ dyadP, ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
        ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
          (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖) ^ 2 ≤
      (dyadP.card : ℝ) * (12020 * (1 + |ω|)) *
        ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
          ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖ ^ 2 := fun ψ => by
    have h := sq_sum_le_card_mul_sum_sq_local (s := dyadP)
      (f := fun P0 => ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
        ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
          (fun _ => 1) (q * h) (χψ ψ) (τ + ξ')‖)
    calc _ ≤ (dyadP.card : ℝ) * ∑ P0 ∈ dyadP, (∫ ξ' : ℝ, _) ^ 2 := h
      _ ≤ (dyadP.card : ℝ) * ∑ P0 ∈ dyadP, ((12020 * (1 + |ω|)) * ∫ ξ' : ℝ, _) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun P0 _ => hcs_ξ' ψ P0) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2
      ≤ (8 * ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, _) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 64 * (∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, _) ^ 2 := by ring
    _ ≤ 64 * ((Fintype.card (DirichletCharacter ℂ q) : ℝ) *
          ∑ ψ : DirichletCharacter ℂ q, (∑ P0 ∈ dyadP, ∫ ξ' : ℝ, _) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by simpa only [card_univ] using hsq1) (by norm_num)
    _ ≤ 64 * ((q : ℝ) * ∑ ψ : DirichletCharacter ℂ q,
          ((dyadP.card : ℝ) * (12020 * (1 + |ω|)) * ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, _)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul hcard_q (sum_le_sum fun ψ _ => hsq2 ψ)
          (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg q)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-! ### Part 3: Parseval, bulk character-mean bound, and single dyadic `τ`-integral bound -/

lemma continuous_q3g (α : ℝ) : Continuous (GoldbachMod8a.q3g α) := by
  unfold GoldbachMod8a.q3g
  have hcont : Continuous (GoldbachMod8a.q1u α) :=
    (GoldbachMod8a.qaq α ⊤).continuous
  have hsupp : HasCompactSupport (GoldbachMod8a.q1u α) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 4))
      (fun y hy => by
        by_contra hnot
        exact hy (GoldbachMod8a.q5n α hnot))
  have hint : Integrable (GoldbachMod8a.q1u α) volume := hcont.integrable_of_hasCompactSupport hsupp
  have hf : Continuous (𝓕 (GoldbachMod8a.q1u α)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hint
  exact continuous_const.mul (hf.comp (continuous_id.div_const (2 * Real.pi)))

lemma continuous_fourier_q39 : Continuous (𝓕 GoldbachMod8a.q39) := by
  have hcont : Continuous GoldbachMod8a.q39 := (GoldbachMod8a.qo0 ⊤).continuous
  have hsupp : HasCompactSupport GoldbachMod8a.q39 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-5 : ℝ)) (b := 5))
      (fun x hx => by
        by_contra hnot
        apply hx
        have habs : 5 ≤ |x| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        unfold GoldbachMod8a.q39
        rw [GoldbachMod8a.q8j habs, Complex.ofReal_zero])
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (hcont.integrable_of_hasCompactSupport hsupp)

lemma integrable_q3g (α : ℝ) : Integrable (GoldbachMod8a.q3g α) volume := by
  obtain ⟨C, hC, hbd⟩ := GoldbachMod8a.qg3 2
  have h2 := GoldbachMod8a.q2g (n := 2) le_rfl
  refine (h2.const_mul (C * (1 + |α|) ^ 2)).mono' (continuous_q3g α).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  exact (hbd α τ).trans_eq (by ring)

lemma integral_q3g_tail_bound {k_τ : ℕ} (hk : 2 ≤ k_τ) {C_τ : ℝ} (hC : 0 ≤ C_τ)
    (hbd : ∀ α τ : ℝ, ‖GoldbachMod8a.q3g α τ‖ ≤ C_τ * (1 + |α|) ^ k_τ * (1 + |τ|) ^ (-(k_τ : ℝ)))
    (α : ℝ) {B_τ : ℝ} (hB : 0 ≤ B_τ) :
    ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α τ‖ ≤
      2 * C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ)) := by
  obtain ⟨h2int, h2val⟩ := GoldbachQuasiRh.q7l (B0 := 1) (j := 2) zero_lt_one le_rfl
  have hpow2 : ∀ τ : ℝ, (1 + |τ|) ^ (-(2 : ℝ)) = ((1 + |τ|) ^ 2)⁻¹ := fun τ => by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2val' : ∫ τ : ℝ, (1 + |τ|) ^ (-(2 : ℝ)) = 2 := by
    simp_rw [hpow2]
    have h := h2val
    norm_num at h
    simpa [div_one] using h
  have h2int' : Integrable (fun τ : ℝ => (1 + |τ|) ^ (-(2 : ℝ))) volume := by
    simp_rw [hpow2]
    simpa [div_one] using h2int
  have hcoeff_nn : 0 ≤ C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ)) := by positivity
  have hdom : ∀ τ ∈ (Set.Icc (-B_τ) B_τ)ᶜ,
      ‖GoldbachMod8a.q3g α τ‖ ≤
        (C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))) * (1 + |τ|) ^ (-(2 : ℝ)) := by
    intro τ hτ
    have hgt : B_τ < |τ| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hτ
      rcases hτ with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h1τ : 0 < 1 + |τ| := by positivity
    have h1B : 0 < 1 + B_τ := by positivity
    have hpow : (1 + |τ|) ^ (-(k_τ : ℝ)) = (1 + |τ|) ^ (2 - (k_τ : ℝ)) * (1 + |τ|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add h1τ]; congr 1; ring
    have hmono : (1 + |τ|) ^ (2 - (k_τ : ℝ)) ≤ (1 + B_τ) ^ (2 - (k_τ : ℝ)) := by
      have hexp : 2 - (k_τ : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (k_τ : ℝ) := by exact_mod_cast hk
        linarith
      exact Real.rpow_le_rpow_of_nonpos h1B (by linarith) hexp
    refine (hbd α τ).trans ?_
    rw [hpow]
    calc C_τ * (1 + |α|) ^ k_τ * ((1 + |τ|) ^ (2 - (k_τ : ℝ)) * (1 + |τ|) ^ (-(2 : ℝ)))
        = (C_τ * (1 + |α|) ^ k_τ * (1 + |τ|) ^ (2 - (k_τ : ℝ))) * (1 + |τ|) ^ (-(2 : ℝ)) := by ring
      _ ≤ (C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))) * (1 + |τ|) ^ (-(2 : ℝ)) := by gcongr
  calc ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α τ‖
      ≤ ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ,
          (C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))) * (1 + |τ|) ^ (-(2 : ℝ)) := by
        refine setIntegral_mono_on (integrable_q3g α).norm.integrableOn
          (h2int'.const_mul _).integrableOn measurableSet_Icc.compl hdom
    _ ≤ ∫ τ : ℝ, (C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))) * (1 + |τ|) ^ (-(2 : ℝ)) :=
        setIntegral_le_integral (h2int'.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ = (C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))) * 2 := by
        rw [MeasureTheory.integral_const_mul, h2val']
    _ = 2 * C_τ * (1 + |α|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ)) := by ring

/-- Parseval bound for `q2w * q30` mod `Q` via `GoldbachQuasiRh.qe9`. -/
lemma parseval_q2w_q30 {Q h M N' Z : ℕ} [NeZero Q] (hM : 1 ≤ M) (hN' : 1 ≤ N')
    {β' : ℕ → ℂ} {B_β : ℝ} (hB_nn : 0 ≤ B_β)
    (hβ_bd : ∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ B_β) (τ : ℝ) :
    (Q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q,
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
      (4 * B_β ^ 2 / ((M * N' : ℕ) : ℝ)) *
        (4 * ((M * N' : ℕ) : ℝ) / (Q : ℝ) + 1) *
        (1 + Real.log ((4 * (M * N') : ℕ) : ℝ)) ^ 3 := by
  let α' : ℕ → ℂ := fun m =>
    (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m
  have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α' m‖ ≤ 1 := fun m _ => by
    dsimp only [α']
    rw [norm_mul, norm_mul]
    have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
    exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hq2w_eq : ∀ χ : DirichletCharacter ℂ Q,
      GoldbachQuasiRh.q2w M h Z 0 Q χ τ =
        (M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), α' m * χ (m : ZMod Q) * (m : ℂ) ^ ((τ : ℂ) * I) := fun χ => by
    unfold GoldbachQuasiRh.q2w
    simp only [add_zero]
    refine congrArg ((M : ℂ)⁻¹ * ·) (sum_congr rfl fun m _ => ?_)
    dsimp only [α']; ring
  simp_rw [hq2w_eq]
  have hqe9 := GoldbachQuasiRh.qe9 (Q := Q) hM hN' zero_le_one hB_nn hα_bd hβ_bd τ
  simp only [one_pow, mul_one] at hqe9
  exact hqe9

/-- Abstract bulk character-mean bound combining `Anorm_sq_dyadic_q2l_bound` with `Xgood`/`Xbad` split. -/
lemma bulk_char_mean_bound {k : ℕ} (hk : 1 ≤ k) (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hV0_lo : (1 / 8 : ℝ) ≤ P.V ⟨0, hk⟩)
    {q h Q M N' Z : ℕ} [NeZero q] [NeZero h] [NeZero Q]
    (hM : 1 ≤ M) (hN' : 1 ≤ N')
    (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h)
    (hcop : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime (q * h))
    {dyadP : Finset ℕ} (hdyad_ge1 : ∀ P0 ∈ dyadP, 1 ≤ P0)
    (hcover : ∀ p ∈ P.pool ⟨0, hk⟩, ∃ P0 ∈ dyadP, P0 ≤ p ∧ p < 2 * P0)
    (hdyad_disj : ∀ P1 ∈ dyadP, ∀ P2 ∈ dyadP, P1 ≠ P2 →
      Disjoint ((P.pool ⟨0, hk⟩).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
        ((P.pool ⟨0, hk⟩).filter (fun p => P2 ≤ p ∧ p < 2 * P2)))
    {β' : ℕ → ℂ} {B_β Δ M_sup G_HM : ℝ}
    (hB_nn : 0 ≤ B_β) (hΔ : 0 < Δ) (hM_nn : 0 ≤ M_sup) (hG_nn : 0 ≤ G_HM)
    (hβ_bd : ∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ B_β)
    (j : ℤ) (j_arc : ℤ) (ω τ : ℝ)
    (hM_sup : ∀ χ : DirichletCharacter ℂ Q, ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ M_sup)
    (hHM : ∀ (ψ : DirichletCharacter ℂ q) (P0 : ℕ), P0 ∈ dyadP → ∀ ξ' : ℝ,
      let Xbad := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
        Δ < ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
          (fun _ => 1) (q * h) (χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd) (τ + ξ')‖
      ∑ χ ∈ Xbad, ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤ B_β ^ 2 * (1 + G_HM)) :
    let E_orth : ℝ := (4 * B_β ^ 2 / ((M * N' : ℕ) : ℝ)) *
      (4 * ((M * N' : ℕ) : ℝ) / (Q : ℝ) + 1) * (1 + Real.log ((4 * (M * N') : ℕ) : ℝ)) ^ 3
    (Q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q,
          ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ τ‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
      (64 * (q : ℝ) ^ 2 * (dyadP.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2) *
        (Δ ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * M_sup ^ 2 * B_β ^ 2 * (1 + G_HM)) := by
  intro E_orth
  have hI_q46 := GoldbachMod8a.q64 (-ω)
  rw [abs_neg] at hI_q46
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQpos)
  let S_P (P0 : ℕ) : Finset ℕ := (P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0)
  let χψ (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (q * h) :=
    χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd
  -- Pointwise inner bound for fixed (ψ, P0, ξ')
  have hinner : ∀ (ψ : DirichletCharacter ℂ q) (P0 : ℕ), P0 ∈ dyadP → ∀ ξ' : ℝ,
      (Q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q,
          ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
      Δ ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * M_sup ^ 2 * B_β ^ 2 * (1 + G_HM) := by
    intro ψ P0 hP0 ξ'
    let Xbad := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
      Δ < ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖
    let Xgood := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
      ¬ (Δ < ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖)
    have hsplit : ∀ f : DirichletCharacter ℂ Q → ℝ,
        ∑ χ : DirichletCharacter ℂ Q, f χ = (∑ χ ∈ Xgood, f χ) + ∑ χ ∈ Xbad, f χ := fun f => by
      rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not univ _ f).symm
    rw [hsplit, mul_add]
    refine add_le_add ?_ ?_
    · have hgood : ∑ χ ∈ Xgood,
          ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
          Δ ^ 2 * ∑ χ : DirichletCharacter ℂ Q,
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := by
        calc ∑ χ ∈ Xgood, _
            ≤ ∑ χ ∈ Xgood, Δ ^ 2 *
                ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := by
              refine sum_le_sum fun χ hχ => ?_
              have hle : ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ≤ Δ :=
                le_of_not_gt (mem_filter.mp hχ).2
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
          _ ≤ ∑ χ : DirichletCharacter ℂ Q, Δ ^ 2 *
                ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = Δ ^ 2 * ∑ χ : DirichletCharacter ℂ Q, _ := (Finset.mul_sum _ _ _).symm
      calc (Q.totient : ℝ)⁻¹ * ∑ χ ∈ Xgood, _
          ≤ (Q.totient : ℝ)⁻¹ * (Δ ^ 2 * ∑ χ : DirichletCharacter ℂ Q,
              ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgood (inv_nonneg.mpr hphi_pos.le)
        _ = Δ ^ 2 * ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
              ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by ring
        _ ≤ Δ ^ 2 * E_orth := mul_le_mul_of_nonneg_left (parseval_q2w_q30 hM hN' hB_nn hβ_bd τ) (sq_nonneg _)
    · have hbad : ∑ χ ∈ Xbad,
          ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
          M_sup ^ 2 * (B_β ^ 2 * (1 + G_HM)) := by
        calc ∑ χ ∈ Xbad, _
            ≤ ∑ χ ∈ Xbad, M_sup ^ 2 * ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := by
              refine sum_le_sum fun χ _ => ?_
              have hq85 : ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ≤ 1 :=
                GoldbachQuasiRh.q85 (hdyad_ge1 P0 hP0) (fun p hp => (mem_filter.mp hp).2) (fun _ _ => by simp) _ _
              have hq85_sq : ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 ≤ 1 := by
                nlinarith [norm_nonneg (GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ'))]
              rw [norm_mul, mul_pow]
              have hM2 : ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ^ 2 ≤ M_sup ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hM_sup χ) 2
              calc ‖GoldbachQuasiRh.q2l _ _ _ _ _‖ ^ 2 * (‖GoldbachQuasiRh.q2w _ _ _ _ _ _ _‖ ^ 2 * ‖GoldbachQuasiRh.q30 _ _ _ _ _‖ ^ 2)
                  ≤ 1 * (M_sup ^ 2 * ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) :=
                    mul_le_mul hq85_sq (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)) (by positivity) zero_le_one
                _ = M_sup ^ 2 * ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := one_mul _
          _ = M_sup ^ 2 * ∑ χ ∈ Xbad, ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ M_sup ^ 2 * (B_β ^ 2 * (1 + G_HM)) := mul_le_mul_of_nonneg_left (hHM ψ P0 hP0 ξ') (sq_nonneg _)
      calc (Q.totient : ℝ)⁻¹ * ∑ χ ∈ Xbad, _
          ≤ (Q.totient : ℝ)⁻¹ * (M_sup ^ 2 * (B_β ^ 2 * (1 + G_HM))) :=
            mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr hphi_pos.le)
        _ = (Q.totient : ℝ)⁻¹ * M_sup ^ 2 * B_β ^ 2 * (1 + G_HM) := by ring
  -- Apply Anorm_sq_dyadic_q2l_bound, swap sums & integral, apply hinner
  have hstep1 :
      (Q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q,
          ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ τ‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
      (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
        ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
          ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
            ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
              ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by
    have hA_bd := fun χ : DirichletCharacter ℂ Q =>
      Anorm_sq_dyadic_q2l_bound hk P hV_eq hV0_lo hQ_dvd hq_dvd hcop hcover hdyad_disj j j_arc ω χ τ
    calc (Q.totient : ℝ)⁻¹ * ∑ χ, _
        ≤ (Q.totient : ℝ)⁻¹ * ∑ χ,
            ((64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
              ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
                ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                  ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2) *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => mul_le_mul_of_nonneg_right (hA_bd χ) (sq_nonneg _))
            (inv_nonneg.mpr hphi_pos.le)
      _ = (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
            ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
              ∑ χ : DirichletCharacter ℂ Q,
                ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                  ((Q.totient : ℝ)⁻¹ *
                    (‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                      ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2)) := by
          have hpull :
              (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
                ((64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
                  ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
                    ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                      ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2) *
                  ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 =
              (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
                ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
                  (∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
                    ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                      ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2) *
                    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; ring
          rw [hpull]; congr 1
          calc (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
                (∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
                  ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                    ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2) *
                  ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2
              = ∑ χ : DirichletCharacter ℂ Q, ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
                  ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                    ((Q.totient : ℝ)⁻¹ *
                      (‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                        ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2)) := by
                  rw [Finset.mul_sum]
                  refine sum_congr rfl fun χ _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine sum_congr rfl fun ψ _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine sum_congr rfl fun P0 _ => ?_
                  rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => by ring)
            _ = ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP, ∑ χ : DirichletCharacter ℂ Q,
                  ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                    ((Q.totient : ℝ)⁻¹ *
                      (‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                        ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2)) := by
                  rw [Finset.sum_comm]
                  refine sum_congr rfl fun ψ _ => Finset.sum_comm
      _ = (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
            ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
              ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
                  ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by
          congr 1; refine sum_congr rfl fun ψ _ => sum_congr rfl fun P0 hP0 => ?_
          have hint_χ : ∀ χ : DirichletCharacter ℂ Q,
              Integrable (fun ξ' : ℝ => ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
                ((Q.totient : ℝ)⁻¹ *
                  (‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
                    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2))) volume := fun χ => by
            have hcont : Continuous (fun ξ' : ℝ =>
                ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2) := by
              refine (continuous_norm.comp ?_).pow 2
              unfold GoldbachQuasiRh.q2l
              refine cont_finset_sum _ fun p hp => ?_
              have hp_pos : 0 < p := (P.prime_mem ⟨0, hk⟩ p (mem_filter.mp hp).1).pos
              have hcp : Continuous (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) := by
                have : (fun ξ' : ℝ => (p : ℂ) ^ (((τ + ξ' : ℝ) : ℂ) * I)) =
                    fun ξ' => Complex.exp (Complex.log (p : ℂ) * (((τ + ξ' : ℝ) : ℂ) * I)) := by
                  funext ξ'; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne') _
                rw [this]
                exact Complex.continuous_exp.comp
                  (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const))
              exact (continuous_const.mul hcp).div_const _
            let Cχ : ℝ := (Q.totient : ℝ)⁻¹ * ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2
            refine (hI_q46.1.const_mul Cχ).mono'
              (hI_q46.1.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hcont.aestronglyMeasurable.mul aestronglyMeasurable_const)))
              (Filter.Eventually.of_forall fun ξ' => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            have hq85 : ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 ≤ 1 := by
              have h1 := GoldbachQuasiRh.q85 (S_P := S_P P0) (v := fun _ => 1) (hdyad_ge1 P0 hP0) (fun p hp => (mem_filter.mp hp).2) (fun _ _ => by norm_num) (χψ χ ψ) (τ + ξ')
              nlinarith [norm_nonneg (GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ'))]
            dsimp only [Cχ]
            calc ‖GoldbachMod8a.q46 (-ω) ξ'‖ * ((Q.totient : ℝ)⁻¹ * (‖GoldbachQuasiRh.q2l _ _ _ _ _‖ ^ 2 * ‖_‖ ^ 2))
                ≤ ‖GoldbachMod8a.q46 (-ω) ξ'‖ * ((Q.totient : ℝ)⁻¹ * (1 * ‖_‖ ^ 2)) := by gcongr
              _ = _ := by ring
          rw [← int_finset_sum univ (fun χ _ => hint_χ χ)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => ?_)
          dsimp only
          rw [Finset.mul_sum, Finset.mul_sum]
  -- Finish using hinner + hI_q46.2 + card(DirichletCharacter ℂ q) ≤ q
  let B_rhs : ℝ := Δ ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * M_sup ^ 2 * B_β ^ 2 * (1 + G_HM)
  have hB_rhs_nn : 0 ≤ B_rhs := by
    have hE_nn : 0 ≤ E_orth := by
      have : 0 ≤ Real.log ((4 * (M * N') : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * (M * N') by have := Nat.mul_pos hM hN'; omega))
      dsimp only [E_orth]; positivity
    dsimp only [B_rhs]; positivity
  have hcard_q : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ (q : ℝ) := by
    have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      simpa only [Nat.card_eq_fintype_card] using DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [h1]; exact_mod_cast Nat.totient_le q
  refine hstep1.trans ?_
  have hsum_le :
      ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP,
        ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ *
          ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
            ‖GoldbachQuasiRh.q2l (S_P P0) (fun _ => 1) (q * h) (χψ χ ψ) (τ + ξ')‖ ^ 2 *
              ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) ≤
      (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|)) * B_rhs := by
    calc ∑ ψ : DirichletCharacter ℂ q, ∑ P0 ∈ dyadP, ∫ ξ' : ℝ, _
        ≤ ∑ _ψ : DirichletCharacter ℂ q, ∑ _P0 ∈ dyadP, ((12020 * (1 + |ω|)) * B_rhs) := by
          refine sum_le_sum fun ψ _ => sum_le_sum fun P0 hP0 => ?_
          calc ∫ ξ' : ℝ, _
              ≤ ∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖ * B_rhs := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
                  (hI_q46.1.mul_const B_rhs)
                  (Filter.Eventually.of_forall fun ξ' => mul_le_mul_of_nonneg_left (hinner ψ P0 hP0 ξ') (norm_nonneg _))
            _ = (∫ ξ' : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ'‖) * B_rhs := MeasureTheory.integral_mul_const _ _
            _ ≤ (12020 * (1 + |ω|)) * B_rhs := mul_le_mul_of_nonneg_right hI_q46.2 hB_rhs_nn
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (dyadP.card : ℝ) * ((12020 * (1 + |ω|)) * B_rhs) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|)) * B_rhs := by
          have : 0 ≤ (dyadP.card : ℝ) * ((12020 * (1 + |ω|)) * B_rhs) := by positivity
          nlinarith only [hcard_q, this]
  calc (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) * _
      ≤ (64 * (q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|))) *
          ((q : ℝ) * (dyadP.card : ℝ) * (12020 * (1 + |ω|)) * B_rhs) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (64 * (q : ℝ) ^ 2 * (dyadP.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2) * B_rhs := by ring

/-! ### Part 4: Dyadic `τ`-integral, `gcd` reduction, and Hermitian major-arc rewrite -/

def G_dyad {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω α₀ : ℝ) (β' : ℕ → ℂ) (r'' : ℕ) : ℂ :=
  ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
    if (b * m * n') % Q = r'' then
      (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
        β' n' *
        GoldbachVaughan.eC (α₀ * ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * (N' : ℝ))))
    else 0

/-- Core dyadic `L^2` character-integral bound via `GoldbachMod8a.qgj`, Cauchy-Schwarz in `τ`,
and Dirichlet character orthogonality mod `Q`. -/
lemma single_dyadic_char_integral {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    {q h Q M N' Z : ℕ} [NeZero Q] (hM : 1 ≤ M) (hN' : 1 ≤ N')
    (j : ℤ) (j_arc : ℤ) (ω α₀ : ℝ) {β' : ℕ → ℂ} {B_β : ℝ} (hB_nn : 0 ≤ B_β)
    (hβ_bd : ∀ n' ∈ Ioc N' (2 * N'), ‖β' n'‖ ≤ B_β)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime Q)
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime Q)
    (hcop_n' : ∀ n' ∈ Ioc N' (2 * N'), β' n' ≠ 0 → n'.Coprime Q) :
    ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
        ‖G_dyad P h Q M N' Z j q j_arc ω α₀ β' r''‖ ^ 2 ≤
      (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) *
        ((2 : ℝ) ^ j * (∏ i : Fin k, P.V i) * (M : ℝ) * (N' : ℝ)) ^ 2 *
        ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ *
          ((Q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ Q,
              ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ τ‖ ^ 2 *
                ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
  have hYMN_pos : 0 < Y * (M : ℝ) * (N' : ℝ) := by positivity
  let S_res (r'' : ℕ) (τ : ℝ) : ℂ :=
    ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
      if (b * m * n') % Q = r'' then
        (GoldbachVaughan.jv j b : ℂ) *
          GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
          ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
          (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
      else 0
  have hcpow_cont : ∀ (r : ℝ) (hr : 0 < r) (c : ℝ), Continuous (fun τ : ℝ => (r : ℂ) ^ (((c * τ : ℝ) : ℂ) * I)) :=
    fun r hr c => by
      have : (fun τ : ℝ => (r : ℂ) ^ (((c * τ : ℝ) : ℂ) * I)) =
          fun τ => Complex.exp (Complex.log (r : ℂ) * (((c * τ : ℝ) : ℂ) * I)) := by
        funext τ; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne') _
      rw [this]
      exact Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  -- Step 1: Rewrite G_dyad via qgj
  have hG_eq : ∀ r'' : ℕ,
      G_dyad P h Q M N' Z j q j_arc ω α₀ β' r'' =
        ∫ τ : ℝ, GoldbachMod8a.q3g α₀ τ * (((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) * S_res r'' τ) := by
    intro r''
    unfold G_dyad
    have hterm : ∀ b ∈ prodSet P, ∀ m ∈ Ioc M (2 * M), ∀ n' ∈ Ioc N' (2 * N'),
        (if (b * m * n') % Q = r'' then
          (GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
            ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
            β' n' *
            GoldbachVaughan.eC (α₀ * ((b : ℝ) * (m : ℝ) * (n' : ℝ) / (Y * (M : ℝ) * (N' : ℝ))))
         else 0) =
        ∫ τ : ℝ, GoldbachMod8a.q3g α₀ τ * (((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) *
          if (b * m * n') % Q = r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
              (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
          else 0) := by
      intro b hb m hm n' hn'
      by_cases hmod : (b * m * n') % Q = r''
      · simp only [hmod, ↓reduceIte]
        by_cases hjv : GoldbachVaughan.jv j b = 0
        · simp [hjv]
        · have h0v := GoldbachVaughan.q0v hjv
          have hm1 : M < m ∧ m ≤ 2 * M := mem_Ioc.mp hm
          have hn1 : N' < n' ∧ n' ≤ 2 * N' := mem_Ioc.mp hn'
          set U : ℝ := (b : ℝ) * (m : ℝ) * (n' : ℝ) / (Y * (M : ℝ) * (N' : ℝ))
          have hU1 : 1 ≤ U := by
            dsimp only [U]; rw [one_le_div hYMN_pos]
            have h1 : Y * (M : ℝ) ≤ (b : ℝ) * (m : ℝ) :=
              mul_le_mul h0v.2.1.le (by exact_mod_cast hm1.1.le) hM_pos.le (by positivity)
            exact mul_le_mul h1 (by exact_mod_cast hn1.1.le) hN'_pos.le (by positivity)
          have hU16 : U ≤ 16 := by
            dsimp only [U]; rw [div_le_iff₀ hYMN_pos]
            have h1 : (b : ℝ) * (m : ℝ) ≤ (4 * Y) * (2 * (M : ℝ)) :=
              mul_le_mul h0v.2.2.le (by exact_mod_cast hm1.2) (by positivity) (by positivity)
            have h2 : (b : ℝ) * (m : ℝ) * (n' : ℝ) ≤ ((4 * Y) * (2 * (M : ℝ))) * (2 * (N' : ℝ)) :=
              mul_le_mul h1 (by exact_mod_cast hn1.2) (by positivity) (by positivity)
            linarith
          change _ * GoldbachVaughan.eC (α₀ * U) = _
          rw [GoldbachMod8a.qgj α₀ hU1 hU16, ← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          have hU_cpow : (U : ℂ) ^ ((τ : ℂ) * I) =
              ((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) *
                (b : ℂ) ^ ((τ : ℂ) * I) * (m : ℂ) ^ ((τ : ℂ) * I) * (n' : ℂ) ^ ((τ : ℂ) * I) := by
            have hU_pos : 0 < U := by linarith
            have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr h0v.1
            have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hn_posR : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
            have hlogU : Real.log U = Real.log (b : ℝ) + Real.log (m : ℝ) + Real.log (n' : ℝ) -
                Real.log (Y * (M : ℝ) * (N' : ℝ)) := by
              dsimp only [U]
              rw [Real.log_div (by positivity) hYMN_pos.ne',
                Real.log_mul (by positivity) hn_posR.ne',
                Real.log_mul hb_posR.ne' hm_posR.ne']
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hU_pos.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hYMN_pos.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hb_posR.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hm_posR.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_posR.ne'),
              ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
              ← Complex.ofReal_natCast b, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n',
              ← Complex.ofReal_log hU_pos.le, ← Complex.ofReal_log hYMN_pos.le,
              ← Complex.ofReal_log hb_posR.le, ← Complex.ofReal_log hm_posR.le,
              ← Complex.ofReal_log hn_posR.le, hlogU]
            congr 1; push_cast; ring
          dsimp only; rw [hU_cpow]; ring
      · simp [hmod]
    have hint_triple : ∀ b ∈ prodSet P, ∀ m ∈ Ioc M (2 * M), ∀ n' ∈ Ioc N' (2 * N'),
        Integrable (fun τ : ℝ => GoldbachMod8a.q3g α₀ τ * (((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) *
          if (b * m * n') % Q = r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
              (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
          else 0)) volume := by
      intro b hb m hm n' hn'
      by_cases hmod : (b * m * n') % Q = r''
      · simp only [hmod, ↓reduceIte]
        by_cases hjv : GoldbachVaughan.jv j b = 0
        · simp [hjv]
        · have h0v := GoldbachVaughan.q0v hjv
          have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
          have hn0 : 0 < n' := by have := (mem_Ioc.mp hn').1; omega
          have hc0 : Continuous (fun τ : ℝ => ((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I)) := by
            simpa [neg_mul] using hcpow_cont (Y * (M : ℝ) * (N' : ℝ)) hYMN_pos (-1)
          have hcb : Continuous (fun τ : ℝ => (b : ℂ) ^ ((τ : ℂ) * I)) := by
            simpa using hcpow_cont (b : ℝ) (Nat.cast_pos.mpr h0v.1) 1
          have hcm : Continuous (fun τ : ℝ => (m : ℂ) ^ ((τ : ℂ) * I)) := by
            simpa using hcpow_cont (m : ℝ) (Nat.cast_pos.mpr hm0) 1
          have hcn : Continuous (fun τ : ℝ => (n' : ℂ) ^ ((τ : ℂ) * I)) := by
            simpa using hcpow_cont (n' : ℝ) (Nat.cast_pos.mpr hn0) 1
          have hcont_rhs : Continuous (fun τ : ℝ => GoldbachMod8a.q3g α₀ τ * (((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) *
              ((GoldbachVaughan.jv j b : ℂ) *
                GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
                ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
                (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))))) := by
            exact (continuous_q3g α₀).mul (hc0.mul (((continuous_const.mul hcb).mul (continuous_const.mul hcm)).mul (continuous_const.mul hcn)))
          refine ((integrable_q3g α₀).norm.const_mul B_β).mono' hcont_rhs.aestronglyMeasurable
            (Filter.Eventually.of_forall fun τ => ?_)
          have hnormY : ‖((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hYMN_pos]; simp
          have hnormb : ‖(b : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos h0v.1]; simp
          have hnormm : ‖(m : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos hm0]; simp
          have hnormn : ‖(n' : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos hn0]; simp
          have hnorme : ‖GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ))‖ = 1 := by
            unfold GoldbachVaughan.eC; rw [Complex.norm_exp]; simp
          have hjv1 : ‖(GoldbachVaughan.jv j b : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]; exact GoldbachVaughan.q2s j b
          have hα1 : ‖(if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
            rw [norm_mul, norm_mul]
            have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
            have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
            have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
            exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
          have hβ1 : ‖β' n'‖ ≤ B_β := hβ_bd n' hn'
          simp only [norm_mul, hnormY, hnormb, hnormm, hnormn, hnorme, mul_one, one_mul]
          calc ‖GoldbachMod8a.q3g α₀ τ‖ * (‖(GoldbachVaughan.jv j b : ℂ)‖ *
                (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β' n'‖)
              ≤ ‖GoldbachMod8a.q3g α₀ τ‖ * (1 * 1 * B_β) := by
                have hα1' : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
                  simpa only [norm_mul] using hα1
                gcongr
            _ = B_β * ‖GoldbachMod8a.q3g α₀ τ‖ := by ring
      · simp [hmod]
    calc ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), _
        = ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), ∫ τ : ℝ, _ :=
          sum_congr rfl fun b hb => sum_congr rfl fun m hm => sum_congr rfl fun n' hn' => hterm b hb m hm n' hn'
      _ = ∫ τ : ℝ, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), _ := by
          have hint_m : ∀ b ∈ prodSet P, ∀ m ∈ Ioc M (2 * M),
              Integrable (fun τ : ℝ => ∑ n' ∈ Ioc N' (2 * N'), _) volume := fun b hb m hm =>
            intbl_finset_sum _ fun n' hn' => hint_triple b hb m hm n' hn'
          have hint_b : ∀ b ∈ prodSet P,
              Integrable (fun τ : ℝ => ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), _) volume := fun b hb =>
            intbl_finset_sum _ fun m hm => hint_m b hb m hm
          rw [int_finset_sum _ hint_b]
          refine sum_congr rfl fun b hb => ?_
          rw [int_finset_sum _ (hint_m b hb)]
          refine sum_congr rfl fun m hm => ?_
          rw [int_finset_sum _ (hint_triple b hb m hm)]
      _ = ∫ τ : ℝ, GoldbachMod8a.q3g α₀ τ * (((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) * S_res r'' τ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          dsimp only [S_res]
          simp_rw [Finset.mul_sum]
  -- Step 2: Apply integral_cauchy_schwarz_weight to each r'' and pull sum over r'' inside ∫ τ
  have hS_cont : ∀ r'' : ℕ, Continuous (S_res r'') := fun r'' => by
    dsimp only [S_res]
    refine cont_finset_sum _ fun b _ => cont_finset_sum _ fun m hm => cont_finset_sum _ fun n' hn' => ?_
    by_cases hmod : (b * m * n') % Q = r''
    · simp only [hmod, ↓reduceIte]
      by_cases hjv : GoldbachVaughan.jv j b = 0
      · simp only [hjv, Complex.ofReal_zero, zero_mul]; exact continuous_const
      · have h0v := GoldbachVaughan.q0v hjv
        have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
        have hn0 : 0 < n' := by have := (mem_Ioc.mp hn').1; omega
        have hcb : Continuous (fun τ : ℝ => (b : ℂ) ^ ((τ : ℂ) * I)) := by simpa using hcpow_cont (b : ℝ) (Nat.cast_pos.mpr h0v.1) 1
        have hcm : Continuous (fun τ : ℝ => (m : ℂ) ^ ((τ : ℂ) * I)) := by simpa using hcpow_cont (m : ℝ) (Nat.cast_pos.mpr hm0) 1
        have hcn : Continuous (fun τ : ℝ => (n' : ℂ) ^ ((τ : ℂ) * I)) := by simpa using hcpow_cont (n' : ℝ) (Nat.cast_pos.mpr hn0) 1
        exact ((continuous_const.mul hcb).mul (continuous_const.mul hcm)).mul (continuous_const.mul hcn)
    · simp only [hmod, ↓reduceIte]; exact continuous_const
  have hS_bd : ∀ (r'' : ℕ) (τ : ℝ), ‖S_res r'' τ‖ ≤ ((prodSet P).card : ℝ) * (M : ℝ) * (N' : ℝ) * B_β := by
    intro r'' τ
    dsimp only [S_res]
    calc ‖∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), _‖
        ≤ ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'), B_β := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
            (norm_sum_le _ _).trans (sum_le_sum fun n' hn' => ?_)))
          by_cases hmod : (b * m * n') % Q = r''
          · simp only [hmod, ↓reduceIte]
            by_cases hjv : GoldbachVaughan.jv j b = 0
            · simp [hjv]; exact hB_nn
            · have h0v := GoldbachVaughan.q0v hjv
              have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
              have hn0 : 0 < n' := by have := (mem_Ioc.mp hn').1; omega
              have hnormb : ‖(b : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos h0v.1]; simp
              have hnormm : ‖(m : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos hm0]; simp
              have hnormn : ‖(n' : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos hn0]; simp
              have hnorme : ‖GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ))‖ = 1 := by
                unfold GoldbachVaughan.eC; rw [Complex.norm_exp]; simp
              have hjv1 : ‖(GoldbachVaughan.jv j b : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_real, Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]; exact GoldbachVaughan.q2s j b
              have hα1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
                have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
                have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
                  rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
                have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
                exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
              have hβ1 : ‖β' n'‖ ≤ B_β := hβ_bd n' hn'
              simp only [norm_mul, hnormb, hnormm, hnormn, hnorme, mul_one]
              have hre : ‖(GoldbachVaughan.jv j b : ℂ)‖ *
                    (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β' n'‖ ≤ B_β := by
                calc ‖(GoldbachVaughan.jv j b : ℂ)‖ *
                      (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β' n'‖
                    ≤ 1 * 1 * B_β := by gcongr
                  _ = B_β := by ring
              linarith
          · simp only [hmod, ↓reduceIte, norm_zero]; exact hB_nn
      _ = ((prodSet P).card : ℝ) * (M : ℝ) * (N' : ℝ) * B_β := by
          simp only [sum_const, Nat.card_Ioc, show 2 * M - M = M by omega,
            show 2 * N' - N' = N' by omega, nsmul_eq_mul]; ring
  have hcs_r : ∀ r'' : ℕ,
      ‖G_dyad P h Q M N' Z j q j_arc ω α₀ β' r''‖ ^ 2 ≤
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ * ‖S_res r'' τ‖ ^ 2 := fun r'' => by
    rw [hG_eq r'']
    have hc0 : Continuous (fun τ : ℝ => ((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I)) := by
      simpa [neg_mul] using hcpow_cont (Y * (M : ℝ) * (N' : ℝ)) hYMN_pos (-1)
    have hnorm_eq : ∀ τ : ℝ, ‖((Y * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) ^ (-(τ : ℂ) * I) * S_res r'' τ‖ = ‖S_res r'' τ‖ := fun τ => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYMN_pos]; simp
    have hcs := integral_cauchy_schwarz_weight (integrable_q3g α₀) (hc0.mul (hS_cont r'')).aestronglyMeasurable
      (fun τ => by dsimp only [Pi.mul_apply]; rw [hnorm_eq τ]; exact hS_bd r'' τ)
    simpa only [Pi.mul_apply, hnorm_eq] using hcs
  -- Step 3: Dirichlet character orthogonality mod Q for fixed τ
  have horth_τ : ∀ τ : ℝ,
      ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖S_res r'' τ‖ ^ 2 =
        (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
          ((Q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ Q,
              ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
                ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := fun τ => by
    let G_z (x : ZMod Q) : ℂ := S_res x.val τ
    have hGz_eq : ∀ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), G_z (r'' : ZMod Q) = S_res r'' τ := fun r'' hr'' => by
      dsimp only [G_z]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr'').1)]
    have hsum1 : ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖S_res r'' τ‖ ^ 2 =
        ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖G_z (r'' : ZMod Q)‖ ^ 2 :=
      sum_congr rfl fun r'' hr'' => by rw [hGz_eq r'' hr'']
    rw [hsum1, dirichlet_orthogonality_mod_Q G_z]
    -- Show ∑ r'', G_z r'' * χ r'' = (Y*V*M*N') * Anorm * q2w * q30
    have hchar_factor : ∀ χ : DirichletCharacter ℂ Q,
        ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), G_z (r'' : ZMod Q) * χ (r'' : ZMod Q) =
          ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) *
            (Anorm P V j q j_arc ω Q χ τ *
              (GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ)) := fun χ => by
      have hrew : ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), G_z (r'' : ZMod Q) * χ (r'' : ZMod Q) =
          ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), S_res r'' τ * χ (r'' : ZMod Q) :=
        sum_congr rfl fun r'' hr'' => by rw [hGz_eq r'' hr'']
      rw [hrew]
      dsimp only [S_res]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (range Q).filter (fun r'' => r''.Coprime Q))]
      have hcollapse : ∀ b ∈ prodSet P, ∀ m ∈ Ioc M (2 * M), ∀ n' ∈ Ioc N' (2 * N'),
          (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
            (if (b * m * n') % Q = r'' then
              (GoldbachVaughan.jv j b : ℂ) *
                GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
                ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
                (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
             else 0) * χ (r'' : ZMod Q)) =
          ((GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)) *
          (χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
          (β' n' * χ (n' : ZMod Q) * (n' : ℂ) ^ ((τ : ℂ) * I)) := by
        intro b hb m hm n' hn'
        by_cases hnz : m.Coprime h ∧ GoldbachQuasiRh.q25 Z m ≠ 0 ∧ β' n' ≠ 0
        · have hcop_prod : (b * m * n').Coprime Q :=
            ((hcop_b b hb).mul_left (hcop_m m hm hnz.1 hnz.2.1)).mul_left (hcop_n' n' hn' hnz.2.2)
          have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
          have hr0_mem : (b * m * n') % Q ∈ (range Q).filter (fun r'' => r''.Coprime Q) := by
            refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQpos), ?_⟩
            exact nat_mod_coprime_iff.mpr hcop_prod
          rw [Finset.sum_eq_single ((b * m * n') % Q)]
          · simp only [↓reduceIte]
            have hcast_mod : (((b * m * n') % Q : ℕ) : ZMod Q) = ((b * m * n' : ℕ) : ZMod Q) := by
              rw [ZMod.natCast_mod]
            rw [hcast_mod, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
            ring
          · intro r'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd hr0_mem hnot
        · have hzero : (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * β' n' = 0 := by
            by_cases h1 : m.Coprime h
            · by_cases h2 : GoldbachQuasiRh.q25 Z m = 0
              · simp [h2]
              · have h3 : β' n' = 0 := by tauto
                simp [h3]
            · simp [h1]
          have hlhs0 : ∀ r'' : ℕ,
              (if (b * m * n') % Q = r'' then
                (GoldbachVaughan.jv j b : ℂ) *
                  GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
                  ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
                  (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
               else 0) * χ (r'' : ZMod Q) = 0 := fun r'' => by
            by_cases hmod : (b * m * n') % Q = r''
            · simp only [hmod, ↓reduceIte]
              calc _ = ((GoldbachVaughan.jv j b : ℂ) * GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
                    (b : ℂ) ^ ((τ : ℂ) * I) * (m : ℂ) ^ ((τ : ℂ) * I) * (n' : ℂ) ^ ((τ : ℂ) * I) * χ (r'' : ZMod Q)) *
                    ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * β' n') := by ring
                _ = 0 := by rw [hzero, mul_zero]
            · simp only [hmod, ↓reduceIte, zero_mul]
          rw [sum_eq_zero fun r'' _ => hlhs0 r'']
          symm
          calc _ = ((GoldbachVaughan.jv j b : ℂ) * GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
                χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I) * χ (m : ZMod Q) * (m : ℂ) ^ ((τ : ℂ) * I) *
                χ (n' : ZMod Q) * (n' : ℂ) ^ ((τ : ℂ) * I)) *
                ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * β' n') := by ring
            _ = 0 := by rw [hzero, mul_zero]
      have h3sum :
          (∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
            ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
              (if (b * m * n') % Q = r'' then
                (GoldbachVaughan.jv j b : ℂ) *
                  GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * (b : ℂ) ^ ((τ : ℂ) * I) *
                  ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
                  (β' n' * (n' : ℂ) ^ ((τ : ℂ) * I))
               else 0) * χ (r'' : ZMod Q)) =
          (∑ b ∈ prodSet P, (GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)) *
          ((∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
            ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
          (∑ n' ∈ Ioc N' (2 * N'), β' n' * χ (n' : ZMod Q) * (n' : ℂ) ^ ((τ : ℂ) * I))) := by
        calc _ = ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
              ((GoldbachVaughan.jv j b : ℂ) *
                GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) * χ (b : ZMod Q) * (b : ℂ) ^ ((τ : ℂ) * I)) *
              (χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I)) *
              (β' n' * χ (n' : ZMod Q) * (n' : ℂ) ^ ((τ : ℂ) * I)) :=
            sum_congr rfl fun b hb => sum_congr rfl fun m hm => sum_congr rfl fun n' hn' => hcollapse b hb m hm n' hn'
          _ = _ := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [mul_assoc]
      rw [h3sum]
      unfold Anorm GoldbachQuasiRh.q2w GoldbachQuasiRh.q30
      simp only [add_zero]
      have hYV_ne : ((Y * V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hY_pos hV_pos).ne'
      have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have hN'_ne : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'_pos.ne'
      have hcast_prod : ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) = ((Y * V : ℝ) : ℂ) * (M : ℂ) * (N' : ℂ) := by
        push_cast; ring
      rw [hcast_prod]
      dsimp only [Y] at hYV_ne ⊢
      field_simp [hYV_ne, hM_ne, hN'_ne]
    simp_rw [hchar_factor, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ Y * V * (M : ℝ) * (N' : ℝ)), ← Finset.mul_sum]
    ring
  -- Step 4: Combine hcs_r, swap finite sum over r'' with ∫ τ, and substitute horth_τ
  have hint_S2 : ∀ r'' : ℕ, Integrable (fun τ : ℝ => ‖GoldbachMod8a.q3g α₀ τ‖ * ‖S_res r'' τ‖ ^ 2) volume := fun r'' => by
    let B0 : ℝ := ((prodSet P).card : ℝ) * (M : ℝ) * (N' : ℝ) * B_β
    refine ((integrable_q3g α₀).norm.const_mul (B0 ^ 2)).mono'
      ((integrable_q3g α₀).norm.aestronglyMeasurable.mul ((hS_cont r'').norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ‖S_res r'' τ‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS_bd r'' τ) 2
    exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq (mul_comm _ _)
  calc ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖G_dyad P h Q M N' Z j q j_arc ω α₀ β' r''‖ ^ 2
      ≤ ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
          (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ * ‖S_res r'' τ‖ ^ 2 :=
        sum_le_sum fun r'' _ => hcs_r r''
    _ = (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) *
          ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ * ‖S_res r'' τ‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) *
          ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ *
            ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖S_res r'' τ‖ ^ 2 := by
        congr 1
        rw [← int_finset_sum _ (fun r'' _ => hint_S2 r'')]
        refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [← Finset.mul_sum]
    _ = (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) *
          ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
            ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ *
              ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
                ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
                  ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2)) := by
        congr 1
        simp_rw [horth_τ, ← mul_assoc, mul_comm ‖GoldbachMod8a.q3g α₀ _‖ ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2), mul_assoc]
        exact MeasureTheory.integral_const_mul _ _
    _ = _ := by ring

def G_full {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (q h M N Z : ℕ)
    (j : ℤ) (j_arc : ℤ) (ω ξ : ℝ) (β : ℕ → ℂ) (r' : ℕ) : ℂ :=
  ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
    if (b * m * n) % (q * h) = r' then
      (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
        β n *
        GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
    else 0

/-- Splits `∑ r' < q * h, ‖G_full r'‖^2` by `g₁ = gcd(r', q * h) ∣ q` into two dyadic `G_dyad`
sums on `Ioc N₀ (2 * N₀)` and `Ioc (N₀ + 1) (2 * (N₀ + 1))` where `N₀ = N / g₁`. -/
lemma dyadic_gcd_reduction {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {q h M N Z : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hM : 1 ≤ M) (hNq : q ≤ N)
    (j : ℤ) (j_arc : ℤ) (ω ξ : ℝ) {β : ℕ → ℂ}
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q * h))
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q * h))
    (hβ_cop : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j j_arc ω ξ β r'‖ ^ 2 ≤
      2 * ∑ g₁ ∈ q.divisors,
        let Q := (q / g₁) * h
        let N₀ := N / g₁
        let β₁ : ℕ → ℂ := fun n' =>
          if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        let β₂ : ℕ → ℂ := fun n' =>
          if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        ((∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
            ‖G_dyad P h Q M N₀ Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r''‖ ^ 2) +
         (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
            ‖G_dyad P h Q M (N₀ + 1) Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r''‖ ^ 2)) := by
  have hqh_pos : 1 ≤ q * h := Nat.mul_pos hq hh
  rw [orthogonal_gcd_split hqh_pos]
  -- Drop divisors d ∣ q * h that do not divide q (G_full (d * r'') = 0 since b, m, n are coprime to h)
  have hdrop :
      (∑ d ∈ (q * h).divisors, ∑ r'' ∈ (range ((q * h) / d)).filter (fun r'' => r''.Coprime ((q * h) / d)),
          ‖G_full P q h M N Z j j_arc ω ξ β (d * r'')‖ ^ 2) =
      ∑ g₁ ∈ q.divisors, ∑ r'' ∈ (range ((q / g₁) * h)).filter (fun r'' => r''.Coprime ((q / g₁) * h)),
          ‖G_full P q h M N Z j j_arc ω ξ β (g₁ * r'')‖ ^ 2 := by
    have hsub : q.divisors ⊆ (q * h).divisors := fun d hd => by
      rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
      exact Nat.mem_divisors.mpr ⟨hdq.trans (dvd_mul_right q h), by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun g₁ hg₁ => ?_
      have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
      have hdiv_eq : (q * h) / g₁ = (q / g₁) * h := by
        have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
        exact Nat.eq_of_mul_eq_mul_left hg₁_pos
          (by rw [Nat.mul_div_cancel' (hg₁q.trans (dvd_mul_right q h)), ← mul_assoc, Nat.mul_div_cancel' hg₁q])
      rw [hdiv_eq]
    · intro d hd hnd
      apply sum_eq_zero; intro r'' _
      have hG0 : G_full P q h M N Z j j_arc ω ξ β (d * r'') = 0 := by
        unfold G_full
        refine sum_eq_zero fun b hb => sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
        by_cases hmod : (b * m * n) % (q * h) = d * r''
        · simp only [hmod, ↓reduceIte]
          by_cases hnz : m.Coprime h ∧ GoldbachQuasiRh.q25 Z m ≠ 0 ∧ β n ≠ 0
          · exfalso
            have hd_qh : d ∣ q * h := (Nat.mem_divisors.mp hd).1
            have hcop_prod_h : (b * m * n).Coprime h :=
              (((hcop_b b hb).coprime_dvd_right (dvd_mul_left h q)).mul_left hnz.1).mul_left (hβ_cop n hn hnz.2.2)
            have hd_mod : d ∣ (b * m * n) % (q * h) := ⟨r'', hmod⟩
            have hd_bmn : d ∣ b * m * n := by
              have h1 := Nat.div_add_mod (b * m * n) (q * h)
              rw [← h1]
              exact dvd_add (dvd_mul_of_dvd_left hd_qh _) hd_mod
            have hd_cop_h : d.Coprime h := hcop_prod_h.coprime_dvd_left hd_bmn
            have hd_q : d ∣ q := hd_cop_h.dvd_of_dvd_mul_right hd_qh
            exact hnd (Nat.mem_divisors.mpr ⟨hd_q, by omega⟩)
          · by_cases h1 : m.Coprime h
            · by_cases h2 : GoldbachQuasiRh.q25 Z m = 0
              · simp [h2]
              · have h3 : β n = 0 := by tauto
                simp [h3]
            · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
        · simp only [hmod, ↓reduceIte]
      rw [hG0, norm_zero, sq, mul_zero]
  rw [hdrop, Finset.mul_sum]
  refine sum_le_sum fun g₁ hg₁ => ?_
  dsimp only
  have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
  have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
  have hg₁_le : g₁ ≤ q := Nat.le_of_dvd (by omega) hg₁q
  set Q : ℕ := (q / g₁) * h
  set N₀ : ℕ := N / g₁
  have hN₀_pos : 1 ≤ N₀ := Nat.div_pos (hg₁_le.trans hNq) hg₁_pos
  have hqh_eq : q * h = g₁ * Q := by
    dsimp only [Q]; rw [← mul_assoc, Nat.mul_div_cancel' hg₁q]
  let β₁ : ℕ → ℂ := fun n' =>
    if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  let β₂ : ℕ → ℂ := fun n' =>
    if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  have hpoint : ∀ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
      G_full P q h M N Z j j_arc ω ξ β (g₁ * r'') =
        G_dyad P h Q M N₀ Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r'' +
        G_dyad P h Q M (N₀ + 1) Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r'' := by
    intro r'' hr''
    have hr''_lt : r'' < Q := mem_range.mp (mem_filter.mp hr'').1
    have hr''_cop : r''.Coprime Q := (mem_filter.mp hr'').2
    unfold G_full G_dyad
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    -- Helper: phase identity for n = g₁ * n'
    have hphase : ∀ (N' n' : ℕ), 1 ≤ N' →
        ((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * ((g₁ * n' : ℕ) : ℝ)) =
        ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N' : ℝ)) / (h : ℝ)) *
          ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * (N' : ℝ))) := fun N' n' hN' => by
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hN'_ne : (N' : ℝ) ≠ 0 := by exact_mod_cast (by omega : N' ≠ 0)
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
      have hY_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      push_cast; field_simp [hM_ne, hN'_ne, hh_ne, hY_ne]
    -- Helper: when α_pure m ≠ 0, equivalence of mod conditions
    have hmod_iff : ∀ n' : ℕ, (b * m * (g₁ * n')) % (q * h) = g₁ * r'' ↔ (b * m * n') % Q = r'' := fun n' => by
      rw [hqh_eq, show b * m * (g₁ * n') = g₁ * (b * m * n') by ring, Nat.mul_mod_mul_left]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg₁_pos h, fun h => by rw [h]⟩
    -- Notice: on LHS, only n with g₁ ∣ n and gcd(n, q) = g₁ can contribute (when m.Coprime h ∧ q25 ≠ 0)
    by_cases hm_ok : m.Coprime h ∧ GoldbachQuasiRh.q25 Z m ≠ 0
    · have hbm_cop_q : (b * m).Coprime q :=
        ((hcop_b b hb).coprime_dvd_right (dvd_mul_right q h)).mul_left
          ((hcop_m m hm hm_ok.1 hm_ok.2).coprime_dvd_right (dvd_mul_right q h))
      -- Restrict LHS sum to S_n = {n ∈ Ioc N (2*N) | n.gcd q = g₁}
      let S_n := (Ioc N (2 * N)).filter (fun n => n.gcd q = g₁)
      have hlhs_filt :
          (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β n *
              GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
           else 0) =
          ∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β n *
              GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
           else 0 := by
        symm; refine Finset.sum_subset (filter_subset _ _) fun n hn hnot => ?_
        by_cases hmod : (b * m * n) % (q * h) = g₁ * r''
        · exfalso
          have hgcd_qh : (b * m * n).gcd (q * h) = g₁ := by
            rw [Nat.gcd_comm, Nat.gcd_rec, hmod, hqh_eq, Nat.gcd_mul_left, hr''_cop.gcd_eq_one, mul_one]
          have hgcd_q : (b * m * n).gcd q = g₁ := by
            have h1 : g₁ ∣ (b * m * n).gcd q := Nat.dvd_gcd (hgcd_qh ▸ Nat.gcd_dvd_left _ _) hg₁q
            have h2 : (b * m * n).gcd q ∣ g₁ := by
              rw [← hgcd_qh]
              exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right q h))
            exact Nat.dvd_antisymm h2 h1
          have hn_gcd : n.gcd q = g₁ := by
            have h1 := hbm_cop_q.gcd_mul_left_cancel n
            exact h1.symm.trans hgcd_q
          exact hnot (mem_filter.mpr ⟨hn, hn_gcd⟩)
        · simp only [hmod, ↓reduceIte]
      rw [hlhs_filt]
      -- Biject S_n with S_n' = {n' ∈ Ioc N₀ (2*N₀+1) | g₁ * n' ∈ Ioc N (2*N) ∧ (g₁ * n').gcd q = g₁}
      let S_n' := (Ioc N₀ (2 * N₀ + 1)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁)
      have hbij_Sn :
          (∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β n *
              GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
           else 0) =
          ∑ n' ∈ S_n', if (b * m * n') % Q = r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β (g₁ * n') *
              GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * ((g₁ * n' : ℕ) : ℝ)))
           else 0 := by
        symm
        refine Finset.sum_bij (fun n' _ => g₁ * n') ?_ ?_ ?_ ?_
        · intro n' hn'
          rcases (mem_filter.mp hn').2 with ⟨hmem, hgcd⟩
          exact mem_filter.mpr ⟨hmem, hgcd⟩
        · intro a _ c _ heq; exact Nat.eq_of_mul_eq_mul_left hg₁_pos heq
        · intro n hn
          rcases mem_filter.mp hn with ⟨hI, hgcd⟩
          have hdvd : g₁ ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
          refine ⟨n / g₁, mem_filter.mpr ⟨mem_Ioc.mpr ?_, ?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
          · have hI' := mem_Ioc.mp hI
            have hdiv_mod := Nat.div_add_mod N g₁
            have hrem : N % g₁ < g₁ := Nat.mod_lt N hg₁_pos
            have hmul_eq : g₁ * (n / g₁) = n := Nat.mul_div_cancel' hdvd
            constructor
            · by_contra hle; push_neg at hle
              have hle1 : g₁ * (n / g₁) ≤ g₁ * N₀ := Nat.mul_le_mul_left g₁ hle
              have hle2 : g₁ * N₀ ≤ N := Nat.mul_div_le N g₁
              have hcancel := Nat.mul_div_cancel' hdvd
              omega
            · by_contra hgt; push_neg at hgt
              have hgt1 : g₁ * (2 * N₀ + 2) ≤ g₁ * (n / g₁) := Nat.mul_le_mul_left g₁ hgt
              have hdiv_mod := Nat.div_add_mod N g₁
              have hmod_lt := Nat.mod_lt N hg₁_pos
              have hN_lt : N < g₁ * (N₀ + 1) := by dsimp only [N₀]; rw [mul_add, mul_one]; omega
              have h2N : 2 * N < g₁ * (2 * N₀ + 2) := by
                have : g₁ * (2 * N₀ + 2) = 2 * (g₁ * (N₀ + 1)) := by ring
                omega
              have hcancel := Nat.mul_div_cancel' hdvd
              omega
          · rwa [Nat.mul_div_cancel' hdvd]
          · rwa [Nat.mul_div_cancel' hdvd]
        · intro n' _; simp only [hmod_iff n']
      rw [hbij_Sn]
      -- Split S_n' into n' ∈ Ioc N₀ (2*N₀) and n' = 2*N₀+1
      have hsplit_Ioc : Ioc N₀ (2 * N₀ + 1) = insert (2 * N₀ + 1) (Ioc N₀ (2 * N₀)) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot_mem : 2 * N₀ + 1 ∉ Ioc N₀ (2 * N₀) := by simp only [mem_Ioc]; omega
      have hrhs1 :
          (∑ n' ∈ Ioc N₀ (2 * N₀), if (b * m * n') % Q = r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β₁ n' *
              GoldbachVaughan.eC (((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) *
                ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * (N₀ : ℝ))))
           else 0) =
          ∑ n' ∈ (Ioc N₀ (2 * N₀)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁),
            if (b * m * n') % Q = r'' then
              (GoldbachVaughan.jv j b : ℂ) *
                GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
                ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
                β (g₁ * n') *
                GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * ((g₁ * n' : ℕ) : ℝ)))
            else 0 := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun n' hn' => ?_
        dsimp only [β₁]
        by_cases hc : g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁
        · have hall : n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ := ⟨hn', hc⟩
          rw [if_pos hall, if_pos hc, ← hphase N₀ n' hN₀_pos]
        · have hnot : ¬ (n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁) := fun h => hc h.2
          rw [if_neg hnot, if_neg hc]
          simp only [mul_zero, zero_mul, ite_self]
      have hrhs2 :
          (∑ n' ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n') % Q = r'' then
            (GoldbachVaughan.jv j b : ℂ) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
              ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
              β₂ n' *
              GoldbachVaughan.eC (((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) *
                ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ))))
           else 0) =
          if g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ then
            if (b * m * (2 * N₀ + 1)) % Q = r'' then
              (GoldbachVaughan.jv j b : ℂ) *
                GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
                ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
                β (g₁ * (2 * N₀ + 1)) *
                GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * ((g₁ * (2 * N₀ + 1) : ℕ) : ℝ)))
            else 0
          else 0 := by
        have hmem_pt : 2 * N₀ + 1 ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)) := by simp only [mem_Ioc]; omega
        rw [Finset.sum_eq_single (2 * N₀ + 1)]
        · dsimp only [β₂]
          by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁
          · have hall : 2 * N₀ + 1 = 2 * N₀ + 1 ∧ g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ := ⟨rfl, hc⟩
            rw [if_pos hall, if_pos hc, ← hphase (N₀ + 1) (2 * N₀ + 1) (by omega)]
          · have hnot : ¬ (2 * N₀ + 1 = 2 * N₀ + 1 ∧ g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁) := fun h => hc h.2
            rw [if_neg hnot, if_neg hc]
            simp only [mul_zero, zero_mul, ite_self]
        · intro n' _ hne
          have hβ0 : β₂ n' = 0 := by dsimp only [β₂]; simp [hne]
          simp [hβ0]
        · intro hnot; exact absurd hmem_pt hnot
      rw [hrhs1, hrhs2]
      dsimp only [S_n']
      rw [hsplit_Ioc, Finset.filter_insert]
      by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁
      · rw [if_pos hc, if_pos hc, Finset.sum_insert (fun h => hnot_mem (mem_filter.mp h).1), add_comm]
      · rw [if_neg hc, if_neg hc, add_zero]
    · -- α_pure m = 0, so both LHS and RHS are 0
      have hα0 : (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m = 0 := by
        by_cases h1 : m.Coprime h
        · have h2 : GoldbachQuasiRh.q25 Z m = 0 := by tauto
          simp [h2]
        · simp [h1]
      have hl0 : (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then
          (GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
            ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
            β n *
            GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * (2 : ℝ) ^ j)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
          else 0) = 0 := sum_eq_zero fun n _ => by
            by_cases hm' : (b * m * n) % (q * h) = g₁ * r''
            · simp only [hm', ↓reduceIte, hα0, mul_zero, zero_mul]
            · simp only [hm', ↓reduceIte]
      have hr01 : (∑ n' ∈ Ioc N₀ (2 * N₀), if (b * m * n') % Q = r'' then
          (GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
            ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
            β₁ n' *
            GoldbachVaughan.eC (((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) *
              ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * (N₀ : ℝ))))
          else 0) = 0 := sum_eq_zero fun n' _ => by
            by_cases hm' : (b * m * n') % Q = r''
            · simp only [hm', ↓reduceIte, hα0, mul_zero, zero_mul]
            · simp only [hm', ↓reduceIte]
      have hr02 : (∑ n' ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n') % Q = r'' then
          (GoldbachVaughan.jv j b : ℂ) *
            GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
            ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
            β₂ n' *
            GoldbachVaughan.eC (((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) *
              ((b : ℝ) * (m : ℝ) * (n' : ℝ) / ((2 : ℝ) ^ j * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ))))
          else 0) = 0 := sum_eq_zero fun n' _ => by
            by_cases hm' : (b * m * n') % Q = r''
            · simp only [hm', ↓reduceIte, hα0, mul_zero, zero_mul]
            · simp only [hm', ↓reduceIte]
      rw [hl0, hr01, hr02, add_zero]
  -- Finish by ‖x + y‖^2 ≤ 2 ‖x‖^2 + 2 ‖y‖^2
  calc ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q), ‖G_full P q h M N Z j j_arc ω ξ β (g₁ * r'')‖ ^ 2
      ≤ ∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
          (2 * ‖G_dyad P h Q M N₀ Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r''‖ ^ 2 +
           2 * ‖G_dyad P h Q M (N₀ + 1) Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r''‖ ^ 2) := by
        refine sum_le_sum fun r'' hr'' => ?_
        rw [hpoint r'' hr'']
        set x := G_dyad P h Q M N₀ Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r''
        set y := G_dyad P h Q M (N₀ + 1) Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r''
        have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    _ = 2 * ((∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
          ‖G_dyad P h Q M N₀ Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * (N₀ : ℝ)) / (h : ℝ)) β₁ r''‖ ^ 2) +
        (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
          ‖G_dyad P h Q M (N₀ + 1) Z j q j_arc ω ((ξ - ω) * ((g₁ : ℝ) * (M : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) / (h : ℝ)) β₂ r''‖ ^ 2)) := by
        rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

def majSum {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h M N Z : ℕ)
    (j : ℤ) (A0 L_maj : ℝ) (β : ℕ → ℂ) : ℂ :=
  (((∏ i : Fin k, P.V i) ^ (-2 : ℝ) : ℝ) : ℂ) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
          star ((if r.Coprime h then (1 : ℂ) else 0) * ((moebius r : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z r) *
          β n * star (β s) *
          GoldbachMod8aComp.q5f_comp h A0 L_maj ((2 : ℝ) ^ j)
            ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)

private lemma eC_sub (x y : ℝ) : GoldbachVaughan.eC (x - y) = GoldbachVaughan.eC x * star (GoldbachVaughan.eC y) := by
  unfold GoldbachVaughan.eC
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

private lemma eC_int_add_eq (x : ℝ) (k : ℤ) : GoldbachVaughan.eC (x + (k : ℝ)) = GoldbachVaughan.eC x := by
  unfold GoldbachVaughan.eC
  have harg : 2 * Real.pi * Complex.I * ((x + (k : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Hermitian major-arc rewrite + `mod_qH_cauchy_schwarz`: bounds `‖majSum‖` by the nonnegative
real integral of `‖𝓕 q39 ξ‖ * q * ∑ r' < q * h, ‖G_full r'‖^2`. -/
lemma hermitian_major_bound {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z : ℕ} (hh : 1 ≤ h) (j : ℤ) {A0 L_maj : ℝ}
    (hLA0 : 1 ≤ L_maj ^ A0) (hY : 8 * (L_maj ^ A0) ^ 3 < (2 : ℝ) ^ j)
    (β : ℕ → ℂ) :
    ‖majSum P h M N Z j A0 L_maj β‖ ≤
      (∏ i : Fin k, P.V i) ^ (-2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
          ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
            ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
              ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
                ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2) := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  obtain ⟨C2, hC2, hq7a2⟩ := GoldbachMod8a.q7a 2
  have h2int : Integrable (fun ξ : ℝ => (1 + |ξ|) ^ (-(2 : ℝ))) volume := GoldbachMod8a.q2g (n := 2) le_rfl
  have hq39_int : Integrable (𝓕 GoldbachMod8a.q39) volume :=
    (h2int.const_mul C2).mono' continuous_fourier_q39.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => hq7a2 ξ)
  -- Step 1: For every 6-tuple, rewrite q5f_comp via qb7 + qdl_local + qc5
  have hq5f_rew : ∀ a b m n r s : ℕ,
      GoldbachMod8aComp.q5f_comp h A0 L_maj Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) =
        (Y : ℂ)⁻¹ *
          ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
            ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
              ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
                ∫ ξ : ℝ, 𝓕 GoldbachMod8a.q39 ξ *
                  (if (b * m * n) % h = (a * r * s) % h then
                    GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) *
                    star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ))) *
                    GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
                    star (GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (a : ℝ))) *
                    GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((b : ℝ) * (m : ℝ) * (n : ℝ))) *
                    star (GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((a : ℝ) * (r : ℝ) * (s : ℝ))))
                   else 0) := by
    intro a b m n r s
    set u : ℕ := b * m * n
    set v : ℕ := a * r * s
    set t : ℤ := (u : ℤ) - (v : ℤ)
    have ht_eq : ((b * m * n : ℤ) - (a * r * s : ℤ)) = t := by dsimp [t, u, v]
    rw [ht_eq]
    unfold GoldbachMod8aComp.q5f_comp
    have hqb7 := GoldbachVaughan.qb7 hh (GoldbachVaughan.q4r A0 L_maj Y)
      (GoldbachVaughan.q9j A0 L_maj Y) (GoldbachVaughan.q62 A0 L_maj Y) t (b : ℤ) (a : ℤ)
    have hqb7_lhs :
        (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y, GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((a : ℝ) - (b : ℝ))))) =
        if (h : ℤ) ∣ t then
          ∫ φ in GoldbachVaughan.q4r A0 L_maj Y, GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (a : ℝ) + (b : ℝ)))
        else 0 := by
      have harg : (fun θ : ℝ => GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((a : ℝ) - (b : ℝ))))) =
          fun θ : ℝ => GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * (((a : ℤ) : ℝ) - ((b : ℤ) : ℝ)))) := by
        funext θ; push_cast; rfl
      have harg2 : (fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (a : ℝ) + (b : ℝ)))) =
          fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - ((a : ℤ) : ℝ) + ((b : ℤ) : ℝ))) := by
        funext φ; push_cast; rfl
      rw [harg, harg2]
      exact hqb7
    have hdvd_iff : (h : ℤ) ∣ t ↔ u % h = v % h := by
      dsimp only [t]
      constructor
      · intro hd
        have hmod : (u : ℤ) % (h : ℤ) = (v : ℤ) % (h : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
        have h1 : ((u % h : ℕ) : ℤ) = (u : ℤ) % (h : ℤ) := by norm_cast
        have h2 : ((v % h : ℕ) : ℤ) = (v : ℤ) % (h : ℤ) := by norm_cast
        exact_mod_cast h1.trans (hmod.trans h2.symm)
      · intro heq
        have hu := Nat.div_add_mod u h
        have hv := Nat.div_add_mod v h
        refine ⟨(u / h : ℕ) - (v / h : ℕ), ?_⟩
        have hu' : (h : ℤ) * ((u / h : ℕ) : ℤ) + ((u % h : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast hu
        have hv' : (h : ℤ) * ((v / h : ℕ) : ℤ) + ((v % h : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast hv
        have heq' : ((u % h : ℕ) : ℤ) = ((v % h : ℕ) : ℤ) := by exact_mod_cast heq
        linarith
    have hq5f_cast :
        (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y,
          GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * (((a : ℤ) : ℝ) - ((b : ℤ) : ℝ))))) =
        (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y,
          GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((a : ℝ) - (b : ℝ))))) := by
      simp only [Int.cast_natCast]
    rw [hq5f_cast, hqb7_lhs]
    by_cases hmod : u % h = v % h
    · have hdvd : (h : ℤ) ∣ t := hdvd_iff.mpr hmod
      simp only [hdvd, hmod, ↓reduceIte]
      let K : ℤ := -(t / (h : ℤ)) - (a : ℤ) + (b : ℤ)
      have hK_eq : (fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (a : ℝ) + (b : ℝ)))) =
          fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ)) := by
        funext φ; dsimp only [K]; push_cast; ring_nf
      rw [hK_eq, qdl_local hLA0 hY K, GoldbachMod8a.qc5 ((t : ℝ) / ((h : ℝ) * Y))]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j_arc _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
      rw [← MeasureTheory.integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      rw [mul_assoc]; congr 1
      -- Phase algebra: eC(ξ * t / (h * Y)) * eC((j_arc/q + ω/Y) * K) = RHS
      have ht_div : (t / (h : ℤ) : ℤ) = ((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ) := by
        have hu := Nat.div_add_mod u h
        have hv := Nat.div_add_mod v h
        have hteq : t = (h : ℤ) * (((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ)) := by
          have hu' : (h : ℤ) * ((u / h : ℕ) : ℤ) + ((u % h : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast hu
          have hv' : (h : ℤ) * ((v / h : ℕ) : ℤ) + ((v % h : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast hv
          have heq' : ((u % h : ℕ) : ℤ) = ((v % h : ℕ) : ℤ) := by exact_mod_cast hmod
          dsimp only [t]; linarith
        rw [hteq, Int.mul_ediv_cancel_left _ (by omega : (h : ℤ) ≠ 0)]
      have ht_real : (t : ℝ) / (h : ℝ) = ((t / (h : ℤ) : ℤ) : ℝ) := by
        obtain ⟨k0, hk0⟩ := hdvd
        rw [hk0, Int.mul_ediv_cancel_left _ (by omega : (h : ℤ) ≠ 0)]
        push_cast; field_simp [hh_pos.ne']
      have heC_j :
          GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ)) * (-((t / (h : ℤ) : ℤ) : ℝ))) =
          GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((u / h) % q : ℕ) : ℝ))) *
          star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((v / h) % q : ℕ) : ℝ)))) := by
        rw [← eC_sub, ht_div]
        have hu_div := Nat.div_add_mod (u / h) q
        have hv_div := Nat.div_add_mod (v / h) q
        let k_int : ℤ := -(j_arc : ℤ) * ((((u / h) / q : ℕ) : ℤ) - (((v / h) / q : ℕ) : ℤ))
        have hdiff : ((j_arc : ℝ) / (q : ℝ)) * (-((((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ) : ℤ) : ℝ)) =
            (-(j_arc : ℝ) / (q : ℝ) * (((u / h) % q : ℕ) : ℝ) -
              -(j_arc : ℝ) / (q : ℝ) * (((v / h) % q : ℕ) : ℝ)) + (k_int : ℝ) := by
          have huR : ((u / h : ℕ) : ℝ) = (q : ℝ) * (((u / h) / q : ℕ) : ℝ) + (((u / h) % q : ℕ) : ℝ) := by
            exact_mod_cast hu_div.symm
          have hvR : ((v / h : ℕ) : ℝ) = (q : ℝ) * (((v / h) / q : ℕ) : ℝ) + (((v / h) % q : ℕ) : ℝ) := by
            exact_mod_cast hv_div.symm
          dsimp only [k_int]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]; rw [huR, hvR]; field_simp [hq_pos.ne']; ring
        rw [hdiff, eC_int_add_eq]
      have harg_split :
          ((j_arc : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ) =
            ((j_arc : ℝ) / (q : ℝ)) * (-((t / (h : ℤ) : ℤ) : ℝ)) +
            (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ) - ((j_arc : ℝ) / (q : ℝ) + ω / Y) * (a : ℝ)) +
            (-(ω / ((h : ℝ) * Y)) * (t : ℝ)) := by
        dsimp only [K]; push_cast; rw [← ht_real]; field_simp [hh_pos.ne', hY_pos.ne']; ring
      rw [harg_split, GoldbachVaughan.qj1, GoldbachVaughan.qj1, heC_j, eC_sub]
      have hξ_comb :
          GoldbachVaughan.eC (ξ * ((t : ℝ) / ((h : ℝ) * Y))) *
            GoldbachVaughan.eC (-(ω / ((h : ℝ) * Y)) * (t : ℝ)) =
          GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((b : ℝ) * (m : ℝ) * (n : ℝ))) *
          star (GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((a : ℝ) * (r : ℝ) * (s : ℝ)))) := by
        rw [← GoldbachVaughan.qj1, ← eC_sub]
        congr 1; dsimp only [t, u, v]; push_cast; field_simp [hh_pos.ne', hY_pos.ne']; ring
      calc 𝓕 GoldbachMod8a.q39 ξ * GoldbachVaughan.eC (ξ * ((t : ℝ) / ((h : ℝ) * Y))) *
            (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (((u / h) % q : ℕ) : ℝ)) *
              star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (((v / h) % q : ℕ) : ℝ))) *
              (GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
                star (GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (a : ℝ)))) *
              GoldbachVaughan.eC (-(ω / ((h : ℝ) * Y)) * (t : ℝ)))
          = 𝓕 GoldbachMod8a.q39 ξ *
            (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (((u / h) % q : ℕ) : ℝ)) *
              star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (((v / h) % q : ℕ) : ℝ))) *
              GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
              star (GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (a : ℝ))) *
              (GoldbachVaughan.eC (ξ * ((t : ℝ) / ((h : ℝ) * Y))) *
                GoldbachVaughan.eC (-(ω / ((h : ℝ) * Y)) * (t : ℝ)))) := by ring
        _ = _ := by rw [hξ_comb]; ring
    · have hndvd : ¬ ((h : ℤ) ∣ t) := mt hdvd_iff.mp hmod
      simp [hndvd, hmod]
  -- Step 2: Pull finite 6-fold sum inside ∑ q, ∑ j_arc, ∫ ω, ∫ ξ and collapse to Hermitian square
  let cTerm (a b m n r s : ℕ) : ℂ :=
    (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
    ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
    star ((if r.Coprime h then (1 : ℂ) else 0) * ((moebius r : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z r) *
    β n * star (β s)
  let ph (q j_arc : ℕ) (ω ξ : ℝ) (a b m n r s : ℕ) : ℂ :=
    if (b * m * n) % h = (a * r * s) % h then
      GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) *
      star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ))) *
      GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
      star (GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (a : ℝ))) *
      GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((b : ℝ) * (m : ℝ) * (n : ℝ))) *
      star (GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((a : ℝ) * (r : ℝ) * (s : ℝ))))
    else 0
  have hph_norm : ∀ q j_arc ω ξ a b m n r s, ‖ph q j_arc ω ξ a b m n r s‖ ≤ 1 := by
    intro q j_arc ω ξ a b m n r s; dsimp only [ph]
    split_ifs
    · have he1 : ∀ x : ℝ, ‖GoldbachVaughan.eC x‖ = 1 := fun x => by unfold GoldbachVaughan.eC; rw [Complex.norm_exp]; simp
      simp [norm_mul, norm_star, he1]
    · simp
  have hph_cont_ξ : ∀ q j_arc ω a b m n r s, Continuous (fun ξ : ℝ => ph q j_arc ω ξ a b m n r s) := by
    intro q j_arc ω a b m n r s; dsimp only [ph]
    split_ifs
    · have hec : ∀ (c : ℝ), Continuous (fun ξ : ℝ => GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * c)) := fun c => by
        unfold GoldbachVaughan.eC
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (((continuous_id.sub continuous_const).div_const _).mul continuous_const)))
      exact (continuous_const.mul (hec _)).mul (continuous_star.comp (hec _))
    · exact continuous_const
  have hint_ξ : ∀ q j_arc ω a b m n r s,
      Integrable (fun ξ : ℝ => cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ a b m n r s)) volume := by
    intro q j_arc ω a b m n r s
    refine (hq39_int.norm.const_mul ‖cTerm a b m n r s‖).mono'
      (aestronglyMeasurable_const.mul (continuous_fourier_q39.aestronglyMeasurable.mul (hph_cont_ξ q j_arc ω a b m n r s).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul (cTerm a b m n r s), norm_mul (𝓕 GoldbachMod8a.q39 ξ)]
    have h1 := hph_norm q j_arc ω ξ a b m n r s
    calc ‖cTerm a b m n r s‖ * (‖𝓕 GoldbachMod8a.q39 ξ‖ * ‖ph q j_arc ω ξ a b m n r s‖)
        ≤ ‖cTerm a b m n r s‖ * (‖𝓕 GoldbachMod8a.q39 ξ‖ * 1) := by gcongr
      _ = ‖cTerm a b m n r s‖ * ‖𝓕 GoldbachMod8a.q39 ξ‖ := by ring
  have hint_ω : ∀ q j_arc a b m n r s,
      IntegrableOn (fun ω : ℝ => ∫ ξ : ℝ, cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ a b m n r s))
        (Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0)) volume := by
    intro q j_arc a b m n r s
    have hmeas_prod : Continuous (fun p : ℝ × ℝ => cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 p.2 * ph q j_arc p.1 p.2 a b m n r s)) := by
      refine continuous_const.mul ((continuous_fourier_q39.comp continuous_snd).mul ?_)
      dsimp only [ph]
      split_ifs
      · have he1 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ => GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + p.1 / Y) * c)) := fun c => by
          unfold GoldbachVaughan.eC
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.add (continuous_fst.div_const _)).mul continuous_const)))
        have he2 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ => GoldbachVaughan.eC (((p.2 - p.1) / ((h : ℝ) * Y)) * c)) := fun c => by
          unfold GoldbachVaughan.eC
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (((continuous_snd.sub continuous_fst).div_const _).mul continuous_const)))
        exact (((continuous_const.mul (he1 _)).mul (continuous_star.comp (he1 _))).mul (he2 _)).mul (continuous_star.comp (he2 _))
      · exact continuous_const
    have haesm : AEStronglyMeasurable
        (fun ω : ℝ => ∫ ξ : ℝ, cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ a b m n r s))
        (volume.restrict (Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0))) :=
      hmeas_prod.aestronglyMeasurable.integral_prod_right'
    let M0 : ℝ := ‖cTerm a b m n r s‖ * ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M0)).mono' haesm
      (Filter.Eventually.of_forall fun ω => ?_)
    calc ‖∫ ξ : ℝ, cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ a b m n r s)‖
        ≤ ∫ ξ : ℝ, ‖cTerm a b m n r s * (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ a b m n r s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, ‖cTerm a b m n r s‖ * ‖𝓕 GoldbachMod8a.q39 ξ‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hq39_int.norm.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [norm_mul (cTerm a b m n r s), norm_mul (𝓕 GoldbachMod8a.q39 ξ)]
          have h1 := hph_norm q j_arc ω ξ a b m n r s
          calc ‖cTerm a b m n r s‖ * (‖𝓕 GoldbachMod8a.q39 ξ‖ * ‖ph q j_arc ω ξ a b m n r s‖)
              ≤ ‖cTerm a b m n r s‖ * (‖𝓕 GoldbachMod8a.q39 ξ‖ * 1) := by gcongr
            _ = ‖cTerm a b m n r s‖ * ‖𝓕 GoldbachMod8a.q39 ξ‖ := by ring
      _ = M0 := MeasureTheory.integral_const_mul _ _
  -- Hermitian square identity for fixed (q, j_arc, ω, ξ)
  have hherm : ∀ q j_arc : ℕ, 1 ≤ q → ∀ ω ξ : ℝ,
      (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          cTerm a b m n r s * ph q j_arc ω ξ a b m n r s) =
      ((∑ r₀ ∈ range h,
          ‖∑ c ∈ range q, GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)) *
            G_full P q h M N Z j (j_arc : ℤ) ω ξ β (r₀ + c * h)‖ ^ 2 : ℝ) : ℂ) := by
    intro q j_arc hq1 ω ξ
    let F_tr (b m n : ℕ) : ℂ :=
      (GoldbachVaughan.jv j b : ℂ) *
      GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
      ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
      β n *
      GoldbachVaughan.eC (((ξ - ω) / ((h : ℝ) * Y)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))
    -- Show RHS = ∑ r₀ ∈ range h, H(r₀) * star (H(r₀)) where H(r₀) = ∑_{(b,m,n), bmn % h = r₀} eC(...) * F_tr b m n
    have hH_eq : ∀ r₀ ∈ range h,
        (∑ c ∈ range q, GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)) *
          G_full P q h M N Z j (j_arc : ℤ) ω ξ β (r₀ + c * h)) =
        ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          if (b * m * n) % h = r₀ then
            GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) * F_tr b m n
          else 0 := by
      intro r₀ hr₀
      have hr₀_lt : r₀ < h := mem_range.mp hr₀
      unfold G_full
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun n _ => ?_
      set u : ℕ := b * m * n
      by_cases hmod : u % h = r₀
      · simp only [hmod, ↓reduceIte]
        have hc0_lt : (u / h) % q < q := Nat.mod_lt _ hq1
        have hrem_eq : u % (q * h) = r₀ + ((u / h) % q) * h := by
          have h1 : u % (q * h) = u % h + ((u / h) % q) * h := by
            rw [mul_comm q h, Nat.mod_mul, mul_comm h]
          rw [h1, hmod]
        rw [Finset.sum_eq_single ((u / h) % q)]
        · simp only [hrem_eq, ↓reduceIte, F_tr, Y, Int.cast_natCast]
        · intro c _ hne
          have hne_mod : u % (q * h) ≠ r₀ + c * h := by
            intro heq; apply hne
            have h2 := hrem_eq.symm.trans heq
            have h3 : ((u / h) % q) * h = c * h := by omega
            exact (Nat.eq_of_mul_eq_mul_right hh h3).symm
          simp [hne_mod]
        · intro hnot; exact absurd (mem_range.mpr hc0_lt) hnot
      · simp only [hmod, ↓reduceIte]
        apply sum_eq_zero; intro c _
        have hne_mod : u % (q * h) ≠ r₀ + c * h := by
          intro heq; apply hmod
          have h1 := congrArg (· % h) heq
          rw [Nat.mod_mul_left_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt] at h1
          exact h1
        simp [hne_mod]
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z => by
      rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hnorm_sq]
    trans ∑ r₀ ∈ range h,
        (∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          if (b * m * n) % h = r₀ then
            GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) * F_tr b m n
          else 0) *
        star (∑ a ∈ prodSet P, ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if (a * r * s) % h = r₀ then
            GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ)) * F_tr a r s
          else 0)
    swap
    · refine sum_congr rfl fun r₀ hr₀ => by rw [hH_eq r₀ hr₀]
    -- Expand product and collapse ∑ r₀ ∈ range h
    symm
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    -- Move ∑ r₀ to the innermost level via Finset.sum_comm
    have hswap :
        (∑ r₀ ∈ range h, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ a ∈ prodSet P, ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            (if (b * m * n) % h = r₀ then
              GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) * F_tr b m n else 0) *
            star (if (a * r * s) % h = r₀ then
              GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ)) * F_tr a r s else 0)) =
        ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            ∑ r₀ ∈ range h,
              (if (b * m * n) % h = r₀ then
                GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) * F_tr b m n else 0) *
              star (if (a * r * s) % h = r₀ then
                GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ)) * F_tr a r s else 0) := by
      have hmove_r0 : ∀ (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ r₀ ∈ range h, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            ∑ a ∈ prodSet P, ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), g r₀ b m n a r s) =
          ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            ∑ a ∈ prodSet P, ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), ∑ r₀ ∈ range h, g r₀ b m n a r s := by
        intro g
        rw [Finset.sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun r _ => Finset.sum_comm
      rw [hmove_r0]
      have hmove_a : ∀ (g : ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ a ∈ prodSet P, g b m n a) =
          ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), g b m n a := by
        intro g
        calc ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ a ∈ prodSet P, g b m n a
            = ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ a ∈ prodSet P, ∑ n ∈ Ioc N (2 * N), g b m n a :=
              sum_congr rfl fun b _ => sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ b ∈ prodSet P, ∑ a ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), g b m n a :=
              sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), g b m n a :=
              Finset.sum_comm
      exact hmove_a _
    rw [hswap]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun m _ =>
      sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single ((b * m * n) % h)]
    · by_cases hmod : (b * m * n) % h = (a * r * s) % h
      · simp only [hmod, ↓reduceIte, ph, cTerm, F_tr, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        ring
      · have hne : (a * r * s) % h ≠ (b * m * n) % h := Ne.symm hmod
        simp [hne, ph, hmod]
    · intro r₀ _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_range.mpr (Nat.mod_lt _ hh)) hnot
  -- Step 3: Put Steps 1-2 together, take norm, apply triangle inequality + mod_qH_cauchy_schwarz
  have hmaj_eq :
      majSum P h M N Z j A0 L_maj β =
        ((V ^ (-2 : ℝ) : ℝ) : ℂ) * ((Y : ℂ)⁻¹ *
          ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
            ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
              ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
                ∫ ξ : ℝ, 𝓕 GoldbachMod8a.q39 ξ *
                  ((∑ r₀ ∈ range h,
                    ‖∑ c ∈ range q, GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)) *
                      G_full P q h M N Z j (j_arc : ℤ) ω ξ β (r₀ + c * h)‖ ^ 2 : ℝ) : ℂ)) := by
    unfold majSum
    congr 1
    -- Swap finite 6-fold sum with ∑ q, ∑ j_arc, ∫ ω, ∫ ξ
    let IDX := prodSet P ×ˢ prodSet P ×ˢ Ioc M (2 * M) ×ˢ Ioc N (2 * N) ×ˢ Ioc M (2 * M) ×ˢ Ioc N (2 * N)
    have h6_sum : ∀ f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
        (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), f a b m n r s) =
        ∑ x ∈ IDX, f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := fun f => by
      symm; dsimp only [IDX]; simp only [Finset.sum_product]
    calc ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              cTerm a b m n r s * GoldbachMod8aComp.q5f_comp h A0 L_maj Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
        = ∑ x ∈ IDX, cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
            GoldbachMod8aComp.q5f_comp h A0 L_maj Y
              ((x.2.1 * x.2.2.1 * x.2.2.2.1 : ℤ) - (x.1 * x.2.2.2.2.1 * x.2.2.2.2.2 : ℤ))
              (x.1 : ℤ) (x.2.1 : ℤ) := h6_sum _
      _ = (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊, ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
            ∑ x ∈ IDX, ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
              ∫ ξ : ℝ, cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
                (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
          have hrew_x : ∀ x ∈ IDX,
              cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
                GoldbachMod8aComp.q5f_comp h A0 L_maj Y
                  ((x.2.1 * x.2.2.1 * x.2.2.2.1 : ℤ) - (x.1 * x.2.2.2.2.1 * x.2.2.2.2.2 : ℤ))
                  (x.1 : ℤ) (x.2.1 : ℤ) =
              (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊, ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
                ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
                  ∫ ξ : ℝ, cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
                    (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := fun x _ => by
            rw [hq5f_rew, mul_left_comm, Finset.mul_sum]; congr 1
            refine sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine sum_congr rfl fun j_arc _ => ?_
            rw [← MeasureTheory.integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
            rw [← MeasureTheory.integral_const_mul]
          rw [sum_congr rfl hrew_x, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine sum_congr rfl fun q _ => Finset.sum_comm
      _ = (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊, ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
            ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
              ∫ ξ : ℝ, 𝓕 GoldbachMod8a.q39 ξ *
                ((∑ r₀ ∈ range h,
                  ‖∑ c ∈ range q, GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)) *
                    G_full P q h M N Z j (j_arc : ℤ) ω ξ β (r₀ + c * h)‖ ^ 2 : ℝ) : ℂ) := by
          congr 1; refine sum_congr rfl fun q hq => sum_congr rfl fun j_arc _ => ?_
          rw [← int_finset_sum IDX (fun x _ => hint_ω q j_arc x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)]
          refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
          rw [← int_finset_sum IDX (fun x _ => hint_ξ q j_arc ω x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          have hfact :
              (∑ x ∈ IDX, cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
                (𝓕 GoldbachMod8a.q39 ξ * ph q j_arc ω ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) =
              𝓕 GoldbachMod8a.q39 ξ *
                ∑ x ∈ IDX, cTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 *
                  ph q j_arc ω ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun x _ => by ring
          dsimp only
          rw [hfact, ← h6_sum (fun a b m n r s => cTerm a b m n r s * ph q j_arc ω ξ a b m n r s),
            hherm q j_arc (mem_Icc.mp hq).1 ω ξ]
  rw [hmaj_eq, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hV_pos.le _), norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hY_pos.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => (norm_sum_le _ _).trans (sum_le_sum fun j_arc _ => ?_))
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcont_G : ∀ r', Continuous (fun p : ℝ × ℝ => G_full P q h M N Z j (j_arc : ℤ) p.1 p.2 β r') := fun r' => by
    unfold G_full
    refine cont_finset_sum _ fun b _ => cont_finset_sum _ fun m _ => cont_finset_sum _ fun n _ => ?_
    by_cases hmod : (b * m * n) % (q * h) = r'
    · simp only [hmod, ↓reduceIte]
      have he1 : Continuous (fun p : ℝ × ℝ => GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + p.1 / Y) * (b : ℝ))) := by
        unfold GoldbachVaughan.eC
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_fst.div_const _)).mul continuous_const)))
      have he2 : Continuous (fun p : ℝ × ℝ => GoldbachVaughan.eC (((p.2 - p.1) / ((h : ℝ) * Y)) * ((b : ℝ) * (m : ℝ) * (n : ℝ)))) := by
        unfold GoldbachVaughan.eC
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (((continuous_snd.sub continuous_fst).div_const _).mul continuous_const)))
      exact (((continuous_const.mul he1).mul continuous_const).mul continuous_const).mul he2
    · simp only [hmod, ↓reduceIte]; exact continuous_const
  -- Uniform bound on ∑ r', ‖G_full ... r'‖^2 for integrability
  have hG_bd : ∃ B_G : ℝ, 0 ≤ B_G ∧ ∀ ω ξ : ℝ,
      (q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2 ≤ B_G := by
    let B0 : ℝ := ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ‖β n‖
    refine ⟨(q : ℝ) * ((q * h : ℕ) : ℝ) * B0 ^ 2, by positivity, fun ω ξ => ?_⟩
    have hpt : ∀ r', ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ≤ B0 := fun r' => by
      unfold G_full
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)))
      by_cases hmod : (b * m * n) % (q * h) = r'
      · simp only [hmod, ↓reduceIte]
        have hjv1 : ‖(GoldbachVaughan.jv j b : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]; exact GoldbachVaughan.q2s j b
        have hα1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
          have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
          have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
          have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by unfold GoldbachQuasiRh.q25; split_ifs <;> simp
          exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
        simp only [norm_mul, norm_eC_local, mul_one]
        have hre : ‖(GoldbachVaughan.jv j b : ℂ)‖ *
              (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β n‖ ≤ ‖β n‖ := by
          calc ‖(GoldbachVaughan.jv j b : ℂ)‖ *
                (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β n‖
              ≤ 1 * 1 * ‖β n‖ := by gcongr
            _ = ‖β n‖ := by ring
        calc _ = ‖(GoldbachVaughan.jv j b : ℂ)‖ *
              (‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ * ‖GoldbachQuasiRh.q25 Z m‖) * ‖β n‖ := by ring
          _ ≤ ‖β n‖ := hre
      · simp only [hmod, ↓reduceIte, norm_zero]; exact norm_nonneg _
    calc (q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2
        ≤ (q : ℝ) * ∑ _r' ∈ range (q * h), B0 ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r' _ => pow_le_pow_left₀ (norm_nonneg _) (hpt r') 2) (Nat.cast_nonneg _)
      _ = (q : ℝ) * ((q * h : ℕ) : ℝ) * B0 ^ 2 := by simp [mul_assoc]
  obtain ⟨B_G, hBG_nn, hBG_le⟩ := hG_bd
  have hrhs_int_ξ : ∀ ω : ℝ, Integrable (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ *
      ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2)) volume := fun ω => by
    have hcont : Continuous (fun ξ : ℝ => ‖𝓕 GoldbachMod8a.q39 ξ‖ *
        ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2)) :=
      continuous_fourier_q39.norm.mul (continuous_const.mul
        (cont_finset_sum (range (q * h)) fun r' _ => ((hcont_G r').comp (continuous_const.prodMk continuous_id)).norm.pow 2))
    refine (hq39_int.norm.const_mul B_G).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hBG_le ω ξ) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hrhs_int_ω : IntegrableOn (fun ω : ℝ => ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ *
      ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2))
      (Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0)) volume := by
    have hcont_prod : Continuous (fun p : ℝ × ℝ => ‖𝓕 GoldbachMod8a.q39 p.2‖ *
        ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) p.1 p.2 β r'‖ ^ 2)) :=
      (continuous_fourier_q39.comp continuous_snd).norm.mul
        (continuous_const.mul (cont_finset_sum (range (q * h)) fun r' _ => (hcont_G r').norm.pow 2))
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B_G * ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖)).mono'
      hcont_prod.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    calc ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ * ((q : ℝ) * ∑ r' ∈ range (q * h), ‖G_full P q h M N Z j (j_arc : ℤ) ω ξ β r'‖ ^ 2)
        ≤ ∫ ξ : ℝ, B_G * ‖𝓕 GoldbachMod8a.q39 ξ‖ :=
          integral_mono (hrhs_int_ξ ω) (hq39_int.norm.const_mul B_G)
            (fun ξ => (mul_le_mul_of_nonneg_left (hBG_le ω ξ) (norm_nonneg _)).trans_eq (mul_comm _ _))
      _ = B_G * ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ := MeasureTheory.integral_const_mul _ _
  refine setIntegral_mono_on ?_ hrhs_int_ω measurableSet_Icc fun ω _ => ?_
  · -- IntegrableOn of norm of inner ξ-integral
    have hcont_H : Continuous (fun p : ℝ × ℝ => 𝓕 GoldbachMod8a.q39 p.2 *
        ((∑ r₀ ∈ range h, ‖∑ c ∈ range q, GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)) *
          G_full P q h M N Z j (j_arc : ℤ) p.1 p.2 β (r₀ + c * h)‖ ^ 2 : ℝ) : ℂ)) :=
      (continuous_fourier_q39.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp (cont_finset_sum _ fun r₀ _ =>
          (cont_finset_sum _ fun c _ => continuous_const.mul (hcont_G (r₀ + c * h))).norm.pow 2))
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B_G * ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖)).mono'
      hcont_H.aestronglyMeasurable.integral_prod_right'.norm (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖∫ ξ : ℝ, _‖ ≤ ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ * _‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, B_G * ‖𝓕 GoldbachMod8a.q39 ξ‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hq39_int.norm.const_mul B_G) (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
          have hcs := mod_qH_cauchy_schwarz hq1 hh
            (fun c => GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)))
            (fun c _ => by unfold GoldbachVaughan.eC; rw [Complex.norm_exp]; simp)
            (G_full P q h M N Z j (j_arc : ℤ) ω ξ β)
          exact (mul_le_mul_of_nonneg_left (hcs.trans (hBG_le ω ξ)) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B_G * ∫ ξ : ℝ, ‖𝓕 GoldbachMod8a.q39 ξ‖ := MeasureTheory.integral_const_mul _ _
  · refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hrhs_int_ξ ω)
      (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (mod_qH_cauchy_schwarz hq1 hh
        (fun c => GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ)))
        (fun c _ => by unfold GoldbachVaughan.eC; rw [Complex.norm_exp]; simp)
        (G_full P q h M N Z j (j_arc : ℤ) ω ξ β))
      (norm_nonneg _)

/-! ### Part 5: Asymptotic Major-Arc Closure (`major_arc_chowla_bound`) -/

private lemma exp_rpow_beats_poly_maj {C α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let N : ℕ := ⌈max α 0 / β⌉₊ + 1
  have hN_ge : max α 0 + β ≤ β * (N : ℝ) := by
    have h1 := Nat.le_ceil (max α 0 / β)
    have h2 : max α 0 ≤ β * (⌈max α 0 / β⌉₊ : ℝ) := (div_le_iff₀' hβ).mp h1
    dsimp only [N]; push_cast; nlinarith
  have hexp_ge : ∀ L : ℝ, 1 ≤ L → (c * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * L ^ β) := fun L hL => by
    have hu : 0 ≤ c * L ^ β := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    exact (Finset.single_le_sum (f := fun m => (c * L ^ β) ^ m / (m.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg hu (N + 1))
  let K : ℝ := max 1 (max C 0 * (N.factorial : ℝ) / c ^ N)
  let L₀ : ℝ := max 4 (K ^ (1 / β))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left 4 _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKL : K ≤ L ^ β := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc K = (K ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hKpos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (by positivity) ((le_max_right 4 _).trans hL) hβ.le
  have hC_le : max C 0 * (N.factorial : ℝ) / c ^ N ≤ K := le_max_right _ _
  have h1 : max C 0 * L ^ α ≤ (c * L ^ β) ^ N / (N.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [le_div_iff₀ hfac_pos, mul_pow, ← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    have hpow_le : L ^ α * L ^ β ≤ L ^ (β * (N : ℝ)) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left α 0])
    have h2 : max C 0 * (N.factorial : ℝ) ≤ c ^ N * L ^ β := by
      have hmul := (div_le_iff₀ (pow_pos hc N)).mp (hC_le.trans hKL)
      linarith
    calc max C 0 * L ^ α * (N.factorial : ℝ)
        = (max C 0 * (N.factorial : ℝ)) * L ^ α := by ring
      _ ≤ (c ^ N * L ^ β) * L ^ α := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le _)
      _ = c ^ N * (L ^ α * L ^ β) := by ring
      _ ≤ c ^ N * L ^ (β * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hLpos.le _)).trans
    (h1.trans (hexp_ge L hL1))

private lemma qfp_sup_bound {ε A0 A₁ C_M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hA1 : 1 ≤ A₁) (hCM : 1 ≤ C_M)
    (hqfp : ∀ (Q H M Z T : ℕ) [NeZero Q] [NeZero H], 1 ≤ M → 8 ≤ Z → 1 ≤ T → T ≤ M →
      ∀ (χ : DirichletCharacter ℂ Q) (t0 : ℝ),
        ‖(M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime H then (1 : ℂ) else 0) *
          ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((t0 : ℂ) * I)‖ ≤
        2 * C_M * ((Q : ℝ) * (H : ℝ) * (2 + |t0|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (M : ℝ) +
        192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
    {Q h M Z : ℕ} [NeZero Q] [NeZero h] {L τ : ℝ}
    (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ))
    (hM_ge : (h : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (hQ_le : (Q : ℝ) ≤ L ^ A0 * (h : ℝ)) (hτ : |τ| ≤ L ^ (A0 + 4))
    (hZ_ge8 : 8 ≤ Z) (hZ_le : (Z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)))
    (hL2 : 64 * C_M * L ^ (2 * A0 + A₁ + 10) ≤ Real.exp (L / 1000))
    (hL3 : 1000 * Real.exp 6 * L ^ (A₁ + 1) ≤ Real.exp ((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)))
    (hL_eps8 : (10 ^ 6 : ℝ) ≤ L ^ (ε / 8))
    (χ : DirichletCharacter ℂ Q) :
    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ L ^ (-A₁) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh_posR : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_lo
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let T : ℕ := ⌊(h : ℝ) ^ (1 / 1600 : ℝ)⌋₊
  have hh1600_ge2 : (2 : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := by
    have h1 : Real.exp (L / 3200) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := by
      have : Real.exp (L / 3200) = (Real.exp (L / 2)) ^ (1 / 1600 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_lo (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.exp (L / 3200) := by
      have := Real.add_one_le_exp (L / 3200); linarith
    exact h2.trans h1
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by linarith)
  have hT_le_M : T ≤ M := by
    have h1 : (T : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (h : ℝ) ^ (1 / 1600 : ℝ) ≤ (h : ℝ) ^ (1 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by norm_num)
    exact_mod_cast h1.trans (h2.trans hM_ge)
  have hT_le_r : (T : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
  have hT_ge_half : (h : ℝ) ^ (1 / 1600 : ℝ) / 2 ≤ (T : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((h : ℝ) ^ (1 / 1600 : ℝ))
    linarith
  have hbound := hqfp Q h M Z T hM1 hZ_ge8 hT_ge1 hT_le_M χ τ
  have hq2w_eq : GoldbachQuasiRh.q2w M h Z 0 Q χ τ =
      (M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
        ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I) := by
    unfold GoldbachQuasiRh.q2w; simp only [add_zero]
  rw [hq2w_eq]
  -- Term 1 ≤ (1/2) * L^{-A₁}
  have hterm1 :
      2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
        ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (M : ℝ) ≤
      (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hq0a : GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000 = 3 / 4 + 1 / 10000 := by
      unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a]
    have h2τ : 2 + |τ| ≤ 3 * L ^ (A0 + 4) := by
      have h1 : (1 : ℝ) ≤ L ^ (A0 + 4) := Real.one_le_rpow hL1 (by linarith)
      linarith
    have hQhτ : ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) ≤
        3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ) := by
      have hinner : (Q : ℝ) * (h : ℝ) * (2 + |τ|) ≤ (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
        have h1 : (Q : ℝ) * (h : ℝ) ≤ L ^ A0 * (h : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (Q : ℝ) * (h : ℝ) ≤ (L ^ A0 * (h : ℝ)) * (h : ℝ) := mul_le_mul_of_nonneg_right hQ_le hh_posR.le
            _ = L ^ A0 * ((h : ℝ) * (h : ℝ)) := by ring
        calc (Q : ℝ) * (h : ℝ) * (2 + |τ|)
            ≤ (L ^ A0 * (h : ℝ) ^ (2 : ℝ)) * (3 * L ^ (A0 + 4)) :=
              mul_le_mul h1 h2τ (by positivity) (by positivity)
          _ = 3 * (L ^ A0 * L ^ (A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by ring
          _ = (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add hLpos]; congr 2; ring
      have hge1 : 1 ≤ 3 * L ^ (2 * A0 + 4) := by
        have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 2 * A0 + 4 by linarith); linarith
      calc ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ)
          ≤ ((3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinner (by norm_num)
        _ = (3 * L ^ (2 * A0 + 4)) ^ (1 / 10000 : ℝ) * ((h : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 * L ^ (2 * A0 + 4)) ^ (1 : ℝ) * (h : ℝ) ^ (2 / 10000 : ℝ) := by
            rw [← Real.rpow_mul hh_posR.le, show (2 : ℝ) * (1 / 10000 : ℝ) = 2 / 10000 by norm_num]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)) (by positivity)
        _ = 3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ) := by rw [Real.rpow_one]
    have hM_fac : ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) ≤
        2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_posR.le]
      have h2p : (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hM_div : (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) := by
        conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_sub hM_posR]; congr 1; ring
      have hM_neg : (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) ≤ (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
        calc (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000)
            ≤ ((h : ℝ) ^ (1 / 50 : ℝ)) ^ (-(1 / 4 : ℝ) + 1 / 10000) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by norm_num)
          _ = (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
              rw [← Real.rpow_mul hh_posR.le]; congr 1; norm_num
      calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
          = (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * ((M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
            rw [hM_div]; exact mul_le_mul h2p hM_neg (by positivity) (by norm_num)
    have hh_decay : (h : ℝ) ^ (2 / 10000 : ℝ) * (h : ℝ) ^ (1 / 1600 : ℝ) *
        (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) ≤ Real.exp (-(L / 500)) := by
      rw [← Real.rpow_add hh_posR, ← Real.rpow_add hh_posR]
      have h1 : (h : ℝ) ^ (2 / 10000 + 1 / 1600 + (-(1 / 200 : ℝ) + 1 / 500000)) ≤
          (h : ℝ) ^ (-(1 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hh_ge1 (by norm_num)
      have h2 : (h : ℝ) ^ (-(1 / 250 : ℝ)) ≤ (Real.exp (L / 2)) ^ (-(1 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hh_lo (by norm_num)
      rw [← Real.exp_mul] at h2
      have h3 : (L / 2) * (-(1 / 250 : ℝ)) = -(L / 500) := by ring
      rw [h3] at h2
      exact h1.trans h2
    have hpre : 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
      have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
      have hpow_le : 24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁ ≤ Real.exp (L / 1000) := by
        have h1 : L ^ (2 * A0 + 4) * L ^ A₁ = L ^ (2 * A0 + A₁ + 4) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        have h2 : L ^ (2 * A0 + A₁ + 4) ≤ L ^ (2 * A0 + A₁ + 10) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [mul_assoc, h1]
        have h3 : 24 * C_M * L ^ (2 * A0 + A₁ + 4) ≤ 64 * C_M * L ^ (2 * A0 + A₁ + 10) := by
          nlinarith only [hCM, h2, Real.rpow_pos_of_pos hLpos (2 * A0 + A₁ + 4)]
        exact h3.trans hL2
      have hexp_half : Real.exp (L / 1000) * Real.exp (-(L / 500)) ≤ 1 := by
        rw [← Real.exp_add, show L / 1000 + -(L / 500) = -(L / 1000) by ring]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hprod : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) * L ^ A₁ ≤ 1 := by
        calc 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) * L ^ A₁
            = (24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁) * Real.exp (-(L / 500)) := by ring
          _ ≤ Real.exp (L / 1000) * Real.exp (-(L / 500)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
          _ ≤ 1 := hexp_half
      rw [Real.rpow_neg hLpos.le]
      have hdiv : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) ≤ (L ^ A₁)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
      linarith
    calc 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
        = 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            (((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 2 * C_M * (3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ)) * (h : ℝ) ^ (1 / 1600 : ℝ) *
            (2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000)) := by gcongr
      _ = 12 * C_M * L ^ (2 * A0 + 4) *
            ((h : ℝ) ^ (2 / 10000 : ℝ) * (h : ℝ) ^ (1 / 1600 : ℝ) * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000)) := by ring
      _ ≤ 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) :=
            mul_le_mul_of_nonneg_left hh_decay (by positivity)
      _ ≤ (1 / 2 : ℝ) * L ^ (-A₁) := hpre
  -- Term 2 ≤ (1/2) * L^{-A₁}
  have hterm2 :
      192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hlogZ_le : Real.log (Z : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
      calc Real.log (Z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
            Real.log_le_log hZ_pos hZ_le
        _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    have hlogT_ge : L / 5000 ≤ Real.log (T : ℝ) := by
      have h1 : Real.log ((h : ℝ) ^ (1 / 1600 : ℝ) / 2) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) hT_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hh_posR] at h1
      have hlogh : L / 2 ≤ Real.log (h : ℝ) := by
        calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (h : ℝ) := Real.log_le_log (Real.exp_pos _) hh_lo
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    have hratio : (1 / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
      have hdiv_le : L / 5000 / L ^ (1 / 2 - ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
        calc L / 5000 / L ^ (1 / 2 - ε / 16)
            ≤ Real.log (T : ℝ) / L ^ (1 / 2 - ε / 16) := div_le_div_of_nonneg_right hlogT_ge (by positivity)
          _ ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := div_le_div_of_nonneg_left (by linarith) hlogZ_pos hlogZ_le
      have hpow_eq : L / 5000 / L ^ (1 / 2 - ε / 16) = (1 / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
        rw [show L / 5000 / L ^ (1 / 2 - ε / 16) = (1 / 5000 : ℝ) * (L ^ (1 : ℝ) / L ^ (1 / 2 - ε / 16)) by
          rw [Real.rpow_one]; ring]
        rw [← Real.rpow_sub hLpos]; congr 2; ring
      rwa [hpow_eq] at hdiv_le
    have h6logZ : 6 * Real.log (Z : ℝ) ≤ (1 / 20000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
      have hmul := mul_le_mul_of_nonneg_left hL_eps8 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16))
      rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 16) + ε / 8 = 1 / 2 + ε / 16 by ring] at hmul
      linarith
    have hZT : (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤
        Real.exp (-((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) := by
      have hZ6 : (Z : ℝ) ^ 6 = Real.exp (6 * Real.log (Z : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hZ_pos]
        rw [← Real.exp_nat_mul]; push_cast; rfl
      have hTp : (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) = Real.exp (-(Real.log (T : ℝ) / Real.log (Z : ℝ))) := by
        rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
      rw [hZ6, hTp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
    have hprod : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁ ≤ 1 := by
      have h1 : 384 * Real.exp 6 * L ^ A₁ ≤ 1000 * Real.exp 6 * L ^ (A₁ + 1) := by
        have hle : L ^ A₁ ≤ L ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have : 0 < Real.exp 6 := Real.exp_pos 6
        nlinarith only [hle, hLA1_pos, this]
      calc 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁
          = (384 * Real.exp 6 * L ^ A₁) * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) := by ring
        _ ≤ Real.exp ((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)) * Real.exp (-((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) :=
            mul_le_mul (h1.trans hL3) hZT (by positivity) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.rpow_neg hLpos.le]
    have hdiv : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) ≤ (L ^ A₁)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
    linarith
  linarith [hbound, hterm1, hterm2]

private lemma qmx_qhj_bound {ε A0 A₁ C_beta C_HM : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hA1 : 1 ≤ A₁) (hCb : 0 ≤ C_beta) (hCHM : 1 ≤ C_HM)
    (hqhj : ∀ (Q N : ℕ) [NeZero Q], 1 ≤ N →
      ∀ (Xset : Finset (DirichletCharacter ℂ Q)) (β : ℕ → ℂ) (B : ℝ),
        0 ≤ B → (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ B) → ∀ t : ℝ,
        ∑ χ ∈ Xset, ‖(N : ℂ)⁻¹ * ∑ n ∈ Ioc N (2 * N), β n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 ≤
          B ^ 2 * (1 + 2 * C_HM * (Xset.card : ℝ) * (Q : ℝ) ^ (1 / 10000 : ℝ) *
            ((2 * N : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (N : ℝ)))
    {q h Q N' P0 : ℕ} [NeZero q] [NeZero h] [NeZero Q] [NeZero (q * h)]
    (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h) (hN'1 : 1 ≤ N')
    {S_P : Finset ℕ} (hS : ∀ p ∈ S_P, p.Prime ∧ P0 ≤ p ∧ p < 2 * P0 ∧ p.Coprime (q * h))
    {L : ℝ} (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ Real.exp L)
    (hq_le : (q : ℝ) ≤ L ^ A0) (hq_le_h : (q : ℝ) ≤ (h : ℝ))
    (hN'_ge : (h : ℝ) ^ (1 / 100 : ℝ) ≤ (N' : ℝ))
    (hP0_ge2 : 2 ≤ P0) (hP0_lo : Real.exp (L ^ (ε / 8)) / 2 < (P0 : ℝ))
    (hP0_hi : (P0 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)))
    (hL4 : 16 * C_HM * L ^ (A0 + 2) ≤ Real.exp (L / 4000))
    (hL_eps16 : 10 ^ 6 * (2 * A₁ + 10) * (16 / ε) ≤ L ^ (ε / 16))
    (ψ : DirichletCharacter ℂ q) {β' : ℕ → ℂ} (hβ_bd : ∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ L ^ C_beta)
    (τ ξ' : ℝ) :
   