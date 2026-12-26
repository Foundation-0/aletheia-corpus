-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeDivisorSumPreimages.Proof_dominant_family_density.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeDivisorSumPreimages

open Prove2MeDivisorSumPreimages

open scoped BigOperators

namespace Prove2MeDivisorSumPreimages.Proof_dominant_family_density

def P2MGood (m : ℕ) : Prop := ∃ q l : ℕ, q.Prime ∧ 1 ≤ l ∧ m = q * l ∧ l < q

lemma P2M_dominant_iff (n : ℕ) :
    Dominant n ↔ ∃ p m : ℕ, p.Prime ∧ n = p * m ∧ m < p ∧ P2MGood m := by
  constructor
  · rintro ⟨p, q, l, hp, hq, hl, rfl, h1, h2⟩
    exact ⟨p, q * l, hp, by ring, h1, q, l, hq, hl, rfl, h2⟩
  · rintro ⟨p, m, hp, rfl, hm, q, l, hq, hl, rfl, h2⟩
    exact ⟨p, q, l, hp, hq, hl, by ring, hm, h2⟩

lemma P2MGood_pos {m : ℕ} (h : P2MGood m) : 1 ≤ m := by
  obtain ⟨q, l, hq, hl, rfl, -⟩ := h
  have := hq.two_le
  nlinarith

open Classical in
lemma P2M_count_gen (N : ℕ) (Good : ℕ → Prop) (Dom : ℕ → Prop)
    (hD : ∀ n, Dom n ↔ ∃ p m : ℕ, p.Prime ∧ n = p * m ∧ m < p ∧ Good m)
    (hG : ∀ m, Good m → 1 ≤ m) :
    ({n | Dom n} ∩ Set.Icc 1 N).ncard = ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime,
      ({m | Good m} ∩ Set.Icc 1 (min (p-1) (N/p))).ncard := by
  have hset : {n | Dom n} ∩ Set.Icc 1 N = ↑(((Finset.range (N+1)).filter Nat.Prime).biUnion
      (fun p => ((Finset.Icc 1 (min (p-1) (N/p))).filter Good).image (p * ·))) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Finset.coe_biUnion,
      Finset.coe_filter, Finset.mem_range, Set.mem_iUnion, Finset.coe_image, Set.mem_image,
      Finset.mem_Icc, hD]
    constructor
    · rintro ⟨⟨p, m, hp, rfl, hm, hg⟩, h1, h2⟩
      have := hG m hg
      have hp2 := hp.two_le
      refine ⟨p, ⟨?_, hp⟩, m, ⟨⟨this, ?_⟩, hg⟩, rfl⟩
      · nlinarith
      · refine le_min (by omega) ?_
        rw [Nat.le_div_iff_mul_le hp.pos]; linarith [mul_comm p m]
    · rintro ⟨p, ⟨hpN, hp⟩, m, ⟨⟨h1, h2⟩, hg⟩, rfl⟩
      have hp2 := hp.two_le
      have h3 := (le_min_iff.mp h2)
      refine ⟨⟨p, m, hp, rfl, by omega, hg⟩, by nlinarith, ?_⟩
      have := (Nat.le_div_iff_mul_le hp.pos).mp h3.2
      linarith [mul_comm p m]
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp.2.pos h)]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext m; simp [and_comm]
  · intro p hp p' hp' hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
    have hpP : p.Prime := hp.2
    have hpP' : p'.Prime := hp'.2
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hn hn'
    obtain ⟨m, ⟨⟨h1, h2⟩, _⟩, rfl⟩ := hn
    obtain ⟨m', ⟨⟨h1', h2'⟩, _⟩, he⟩ := hn'
    have a1 := (le_min_iff.mp h2).1
    have a2 := (le_min_iff.mp h2').1
    have d1 : p ∣ p' * m' := he ▸ dvd_mul_right p m
    have d2 : p' ∣ p * m := he ▸ dvd_mul_right p' m'
    rcases (Nat.Prime.dvd_mul hpP).mp d1 with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hpP hpP').mp h)
    · rcases (Nat.Prime.dvd_mul hpP').mp d2 with h' | h'
      · exact hne ((Nat.prime_dvd_prime_iff_eq hpP' hpP).mp h').symm
      · have := Nat.le_of_dvd (by omega) h
        have := Nat.le_of_dvd (by omega) h'
        have := hpP.two_le; have := hpP'.two_le
        omega

/-- G x = number of Good m in [1, x]. -/
noncomputable def P2MG (x : ℕ) : ℕ := ({m | P2MGood m} ∩ Set.Icc 1 x).ncard

lemma P2M_count (N : ℕ) :
    ({n | Dominant n} ∩ Set.Icc 1 N).ncard =
      ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, P2MG (min (p-1) (N/p)) :=
  P2M_count_gen N P2MGood Dominant P2M_dominant_iff (fun _ h => P2MGood_pos h)

lemma P2MG_eq (x : ℕ) :
    P2MG x = ∑ q ∈ (Finset.range (x+1)).filter Nat.Prime, min (q-1) (x/q) := by
  unfold P2MG
  rw [P2M_count_gen x (fun l => 1 ≤ l) P2MGood ?_ (fun _ h => h)]
  · apply Finset.sum_congr rfl
    intro q _
    have : {m : ℕ | 1 ≤ m} ∩ Set.Icc 1 (min (q - 1) (x / q)) = Set.Icc 1 (min (q - 1) (x / q)) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]; tauto
    rw [this, Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]
    exact Nat.add_sub_cancel _ _
  · intro n
    constructor
    · rintro ⟨q, l, hq, hl, rfl, h⟩; exact ⟨q, l, hq, rfl, h, hl⟩
    · rintro ⟨q, l, hq, rfl, h, hl⟩; exact ⟨q, l, hq, hl, rfl, h⟩

/-- π(N)/N → 0 (Chebyshev). -/
lemma P2M_pi_little_o :
    Filter.Tendsto (fun N : ℕ => (((Finset.range (N+1)).filter Nat.Prime).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  have key : Filter.Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ)/x) Filter.atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
    have hlog := Real.tendsto_log_atTop
    have hinv : Filter.Tendsto (fun x : ℝ => (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
      hlog.inv_tendsto_atTop
    have hu : Filter.Tendsto (fun x : ℝ => Real.log 4 * (Real.log x)⁻¹ + C * ((Real.log x)⁻¹)^2)
        Filter.atTop (nhds 0) := by
      have := (hinv.const_mul (Real.log 4)).add ((hinv.pow 2).const_mul C)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 0] with x hx
      positivity
    · filter_upwards [hC, Filter.eventually_ge_atTop 3] with x hx h3
      have hl : 1 < Real.log x := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have hx0 : 0 < x := by linarith
      have hθ := Chebyshev.theta_le_log4_mul_x hx0.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < x / Real.log x ^ 2)] at hx
      have h1 := (abs_le.mp hx).2
      have hlp : 0 < Real.log x := by linarith
      rw [div_le_iff₀ hx0]
      have e1 : Chebyshev.theta x / Real.log x ≤ Real.log 4 * x / Real.log x := by
        apply div_le_div_of_nonneg_right hθ hlp.le
      have e2 : (Real.log 4 * (Real.log x)⁻¹ + C * ((Real.log x)⁻¹)^2) * x
          = Real.log 4 * x / Real.log x + C * (x / Real.log x ^ 2) := by
        field_simp
      rw [e2]
      linarith
  refine (key.comp tendsto_natCast_atTop_atTop).congr (fun N => ?_)
  simp only [Function.comp, Nat.floor_natCast]
  congr 2
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']; rfl

lemma P2M_floor_lower (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma P2M_log_factorial (N : ℕ) : Real.log (N.factorial : ℝ) =
    ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime,
      ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp.1).mp hp.2.1), hp.1⟩
  · intro i _; simp

/-- telescoping: Σ_{n=2}^N log n / (n(n-1)) ≤ 2 - (log N + 2)/N. -/
lemma P2M_tele (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 - (Real.log N + 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N := by linarith
    have hl : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) hpos.ne']
      have := Real.log_le_sub_one_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
      have e : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN'
    push_cast
    have key : Real.log ((N : ℝ) + 1) / (((N : ℝ) + 1) * ((N : ℝ) + 1 - 1)) ≤
        (Real.log N + 2) / N - (Real.log ((N : ℝ) + 1) + 2) / ((N : ℝ) + 1) := by
      rw [show ((N : ℝ) + 1 - 1) = N by ring]
      rw [div_le_iff₀ (by positivity)]
      have e : ((Real.log N + 2) / N - (Real.log ((N : ℝ) + 1) + 2) / ((N : ℝ) + 1)) *
          (((N : ℝ) + 1) * N) = (Real.log N + 2) * (N + 1) - (Real.log ((N : ℝ) + 1) + 2) * N := by
        field_simp
      rw [e]
      have h2 : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hl hpos.le
        rwa [mul_one_div_cancel hpos.ne'] at this
      nlinarith
    linarith

lemma P2M_theta_le (N : ℕ) :
    ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * N := by
  have h := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at h
  convert h using 2
  ext p; simp

lemma P2M_vp_ge (N p : ℕ) (hp : p.Prime) (hN : 1 ≤ N) : N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp
    (Nat.log_lt_self p (by omega : N ≠ 0) |>.trans (Nat.lt_succ_self N))]
  have : (1 : ℕ) ∈ Finset.Ico 1 (N+1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) this
  simpa using this

lemma P2M_log_fact_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

/-- Mertens upper. -/
lemma P2M_mertens_upper (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, (N * (Real.log p / p) - Real.log p)
      ≤ Real.log (N.factorial : ℝ) := by
    rw [P2M_log_factorial]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hpp : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have a := P2M_floor_lower N p hp.2.pos
    have b : ((N / p : ℕ) : ℝ) ≤ ((N.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast P2M_vp_ge N p hp.2 hN
    have : (N : ℝ) * (Real.log p / p) - Real.log p = ((N : ℝ) / p - 1) * Real.log p := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (a.trans b) hl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h2 := P2M_log_fact_le N
  have h3 := P2M_theta_le N
  have : (N : ℝ) * ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / p
      ≤ N * (Real.log N + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hN'

/-- Mertens lower. -/
lemma P2M_mertens_lower (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 3 ≤ ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / p := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime,
        (N * (Real.log p / p) + N * (Real.log p / (p * (p - 1)))) := by
    rw [P2M_log_factorial]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have b : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hp.2 N
    have c : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := p - 1)
      rwa [Nat.cast_sub hp.2.one_le, Nat.cast_one] at this
    have e : (N : ℝ) * (Real.log p / p) + N * (Real.log p / (p * (p - 1)))
        = (N : ℝ) / ((p : ℝ) - 1) * Real.log p := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (b.trans c) hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 : ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / (p * (p - 1)) ≤ 2 := by
    have hsub : (Finset.range (N+1)).filter Nat.Prime ⊆ Finset.Icc 2 N := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
    · intro n hn _
      simp only [Finset.mem_Icc] at hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      apply div_nonneg this
      nlinarith
    · have := P2M_tele N hN
      have : 0 ≤ (Real.log N + 2) / N := by
        have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
        positivity
      linarith
  have h3 := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have h4 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h5 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have : (N : ℝ) * (Real.log N - 3) ≤
      N * ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log p / p := by nlinarith
  exact le_of_mul_le_mul_left this hN'

/-- local comparison of 1 - log m/log(m+1) with log log increments. -/
lemma P2M_LL (m : ℕ) (hm : 2 ≤ m) :
    1 - Real.log m / Real.log (m+1) ≤ Real.log (Real.log (m+1)) - Real.log (Real.log m) ∧
    (1 - 1 / (m : ℝ)) * (Real.log (Real.log (m+1)) - Real.log (Real.log m)) ≤
      1 - Real.log m / Real.log (m+1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log (m : ℝ) < Real.log ((m : ℝ) + 1) := Real.log_lt_log (by linarith) (by linarith)
  have hl3 : 1 ≤ Real.log ((m : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set u := Real.log m / Real.log ((m : ℝ) + 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [div_lt_one (by linarith)]; exact hl2
  have hLL : Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m) = - Real.log u := by
    rw [hu, Real.log_div hl1.ne' (by linarith)]; ring
  rw [hLL]
  have a1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have a2 : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  rw [Real.log_inv] at a2
  refine ⟨by linarith, ?_⟩
  -- u ≥ 1 - 1/m
  have hdiff : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := ((m : ℝ) + 1) / m) (by positivity)
    have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hum : 1 - 1 / (m : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ (by linarith)]
    have h1 : 1 / (m : ℝ) ≤ Real.log ((m : ℝ) + 1) * (1 / m) :=
      le_mul_of_one_le_left (by positivity) hl3
    have e : (1 - 1 / (m : ℝ)) * Real.log ((m : ℝ) + 1)
        = Real.log ((m : ℝ) + 1) - Real.log ((m : ℝ) + 1) * (1 / m) := by ring
    rw [e]; linarith
  have hneg : 0 ≤ - Real.log u := by linarith [Real.log_neg hu0 hu1]
  have : -Real.log u * u ≤ 1 - u := by
    have := mul_le_mul_of_nonneg_left a2 hu0.le
    have e : u * (u⁻¹ - 1) = 1 - u := by field_simp
    nlinarith
  nlinarith

lemma P2M_tsum (s N : ℕ) (hs : 2 ≤ s) (hsN : s ≤ N) :
    ∑ m ∈ Finset.Ico s N, (1 - Real.log m / Real.log ((m : ℝ) + 1)) ≤
      Real.log (Real.log N) - Real.log (Real.log s) ∧
    (1 - 1 / (s : ℝ)) * (Real.log (Real.log N) - Real.log (Real.log s)) ≤
      ∑ m ∈ Finset.Ico s N, (1 - Real.log m / Real.log ((m : ℝ) + 1)) := by
  induction N, hsN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN]
    obtain ⟨h1, h2⟩ := P2M_LL N (by omega)
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hN
    have hc : 1 - 1 / (s : ℝ) ≤ 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hsN'
      linarith
    have hd : 0 ≤ Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N) := le_trans
      (by
        have hl2 : Real.log (N : ℝ) < Real.log ((N : ℝ) + 1) :=
          Real.log_lt_log (by linarith) (by linarith)
        have : Real.log (N : ℝ) / Real.log ((N : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by linarith [Real.log_pos (by linarith : (1:ℝ) < N)])]; exact hl2.le
        linarith) h1
    push_cast
    constructor
    · linarith [ih.1]
    · have : (1 - 1 / (s : ℝ)) * (Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N)) ≤
          (1 - 1 / (N : ℝ)) * (Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N)) :=
        mul_le_mul_of_nonneg_right hc hd
      nlinarith [ih.2]

lemma P2M_half_reform (N : ℕ) :
    ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), (1 : ℝ) / p =
    ∑ n ∈ Finset.Ioc (Nat.sqrt N) N,
      (if n.Prime then Real.log n / n else 0) / Real.log n := by
  simp only [ite_div, zero_div]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, by omega⟩, h2⟩
      by_contra h
      push_neg at h
      have := Nat.le_sqrt'.mp h
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by omega, h3, ?_⟩
      by_contra h
      push_neg at h
      have := Nat.le_sqrt'.mpr h
      omega
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.2.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.2.pos.ne'
    field_simp

/-- summation by parts. -/
lemma P2M_abel (a : ℕ → ℝ) (s N : ℕ) (hsN : s ≤ N) :
    ∑ n ∈ Finset.Ioc s N, a n / Real.log n =
      (∑ k ∈ Finset.range (N+1), a k - ∑ k ∈ Finset.range (s+1), a k) / Real.log ((N : ℝ) + 1) +
      ∑ m ∈ Finset.Ioc s N, (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) *
        (∑ k ∈ Finset.range (m+1), a k - ∑ k ∈ Finset.range (s+1), a k) := by
  induction N, hsN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_range_succ _ (N+1)]
    push_cast
    ring

lemma P2M_R_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (if k.Prime then Real.log k / k else 0) =
      ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log p / p := by
  rw [Finset.sum_filter]

lemma P2M_R_err (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.range (n+1), (if k.Prime then Real.log k / k else 0) - Real.log n| ≤ 3 := by
  rw [P2M_R_eq, abs_le]
  have h1 := P2M_mertens_upper n hn
  have h2 := P2M_mertens_lower n hn
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    linarith
  constructor <;> linarith

lemma P2M_dsum (s N : ℕ) (hsN : s ≤ N) :
    ∑ m ∈ Finset.Ioc s N, (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) =
      1 / Real.log ((s : ℝ) + 1) - 1 / Real.log ((N : ℝ) + 1) := by
  induction N, hsN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring

lemma P2M_d_nonneg (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ 1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have := one_div_le_one_div_of_le hl1 hl2
  linarith

lemma P2M_sqrt_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) + 1 ≤ ((Nat.sqrt N : ℝ) + 1) ^ 2 ∧ ((Nat.sqrt N : ℝ) + 1) ^ 2 ≤ 4 * ((N : ℝ) + 1) := by
  have h1 := Nat.lt_succ_sqrt N
  have h2 := Nat.sqrt_le N
  constructor
  · have : N + 1 ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := h1
    have : ((N + 1 : ℕ) : ℝ) ≤ ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) := by exact_mod_cast this
    push_cast at this; nlinarith
  · have : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
    push_cast at this
    nlinarith [sq_nonneg ((Nat.sqrt N : ℝ) - 1)]

lemma P2M_log_ratio :
    Filter.Tendsto (fun N : ℕ => Real.log ((Nat.sqrt N : ℝ) + 1) / Real.log ((N : ℝ) + 1))
      Filter.atTop (nhds (1 / 2)) := by
  have hL : Filter.Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto (fun N : ℕ => 1 / 2 + Real.log 4 / 2 * (Real.log ((N : ℝ) + 1))⁻¹)
      Filter.atTop (nhds (1 / 2)) := by
    have := (hL.inv_tendsto_atTop.const_mul (Real.log 4 / 2)).const_add (1 / 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨h1, -⟩ := P2M_sqrt_bounds N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this
    rw [le_div_iff₀ hl]; push_cast at this; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨-, h2⟩ := P2M_sqrt_bounds N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
    rw [div_le_iff₀ hl]
    have e : (1 / 2 + Real.log 4 / 2 * (Real.log ((N : ℝ) + 1))⁻¹) * Real.log ((N : ℝ) + 1)
        = Real.log ((N : ℝ) + 1) / 2 + Real.log 4 / 2 := by field_simp
    rw [e]; push_cast at this; linarith

lemma P2M_R_err' (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.range (n+1), (if k.Prime then Real.log k / k else 0)
      - Real.log ((n : ℝ) + 1)| ≤ 3 + Real.log 2 := by
  have h := P2M_R_err n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma P2M_rest (s N : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    |∑ n ∈ Finset.Ioc s N, (if n.Prime then Real.log n / n else 0) / Real.log n
      - ∑ m ∈ Finset.Ioc s N, (1 - Real.log m / Real.log ((m : ℝ) + 1))|
      ≤ 15 / Real.log ((s : ℝ) + 1) := by
  set a : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0 with ha
  set R : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n+1), a k with hR
  set d : ℕ → ℝ := fun m => 1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) with hdd
  have hab : ∑ n ∈ Finset.Ioc s N, a n / Real.log n =
      (R N - R s) / Real.log ((N : ℝ) + 1) + ∑ m ∈ Finset.Ioc s N, d m * (R m - R s) :=
    P2M_abel a s N hsN
  have hd : ∑ m ∈ Finset.Ioc s N, d m = 1 / Real.log ((s : ℝ) + 1) - 1 / Real.log ((N : ℝ) + 1) :=
    P2M_dsum s N hsN
  have hB : ∑ m ∈ Finset.Ioc s N, (1 - Real.log m / Real.log ((m : ℝ) + 1)) =
      ∑ m ∈ Finset.Ioc s N, d m * Real.log m := by
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_Ioc] at hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hl1 : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    simp only [hdd]
    field_simp
  have hsplit : ∑ m ∈ Finset.Ioc s N, d m * (R m - R s) =
      ∑ m ∈ Finset.Ioc s N, d m * Real.log m +
      ∑ m ∈ Finset.Ioc s N, d m * ((R m - Real.log m) - (R s - Real.log ((s : ℝ) + 1))) -
      Real.log ((s : ℝ) + 1) * ∑ m ∈ Finset.Ioc s N, d m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEs := P2M_R_err' s hs
  have hEN := P2M_R_err' N (le_trans hs hsN)
  have hD : |∑ m ∈ Finset.Ioc s N, d m * ((R m - Real.log m) - (R s - Real.log ((s : ℝ) + 1)))|
      ≤ (6 + Real.log 2) * ∑ m ∈ Finset.Ioc s N, d m := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    simp only [Finset.mem_Ioc] at hm
    have hdn : 0 ≤ d m := P2M_d_nonneg m (by omega)
    rw [abs_mul, abs_of_nonneg hdn, mul_comm (6 + Real.log 2)]
    apply mul_le_mul_of_nonneg_left _ hdn
    have hEm := P2M_R_err m (by omega)
    have := abs_sub (R m - Real.log m) (R s - Real.log ((s : ℝ) + 1))
    have h1 : |R m - Real.log m| ≤ 3 := hEm
    have h2 : |R s - Real.log ((s : ℝ) + 1)| ≤ 3 + Real.log 2 := hEs
    linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hLs : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hLsN : Real.log ((s : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLN : 0 < Real.log ((N : ℝ) + 1) := by linarith
  show |∑ n ∈ Finset.Ioc s N, a n / Real.log n - _| ≤ _
  rw [hab, hsplit, hB]
  set D := ∑ m ∈ Finset.Ioc s N, d m * ((R m - Real.log m) - (R s - Real.log ((s : ℝ) + 1)))
  set B := ∑ m ∈ Finset.Ioc s N, d m * Real.log m
  have e : (R N - R s) / Real.log ((N : ℝ) + 1) +
      (B + D - Real.log ((s : ℝ) + 1) * ∑ m ∈ Finset.Ioc s N, d m) - B =
      (R N - Real.log ((N : ℝ) + 1) - (R s - Real.log ((s : ℝ) + 1))) / Real.log ((N : ℝ) + 1)
        + D := by
    rw [hd]; field_simp; ring
  rw [e]
  have hX : |(R N - Real.log ((N : ℝ) + 1) - (R s - Real.log ((s : ℝ) + 1))) /
      Real.log ((N : ℝ) + 1)| ≤ (6 + 2 * Real.log 2) / Real.log ((s : ℝ) + 1) := by
    rw [abs_div, abs_of_pos hLN]
    have h1 : |R N - Real.log ((N : ℝ) + 1)| ≤ 3 + Real.log 2 := hEN
    have h2 : |R s - Real.log ((s : ℝ) + 1)| ≤ 3 + Real.log 2 := hEs
    have := abs_sub (R N - Real.log ((N : ℝ) + 1)) (R s - Real.log ((s : ℝ) + 1))
    calc _ ≤ (6 + 2 * Real.log 2) / Real.log ((N : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ hLN.le; linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hLs hLsN
  have hD' : |D| ≤ (6 + Real.log 2) / Real.log ((s : ℝ) + 1) := by
    refine hD.trans ?_
    rw [hd]
    have : 0 ≤ 1 / Real.log ((N : ℝ) + 1) := by positivity
    rw [div_eq_mul_one_div (6 + Real.log 2)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have h15 : (6 + 2 * Real.log 2) / Real.log ((s : ℝ) + 1) +
      (6 + Real.log 2) / Real.log ((s : ℝ) + 1) ≤ 15 / Real.log ((s : ℝ) + 1) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hLs.le; linarith
  linarith [abs_add_le ((R N - Real.log ((N : ℝ) + 1) - (R s - Real.log ((s : ℝ) + 1))) /
      Real.log ((N : ℝ) + 1)) D]

lemma P2M_sqrt_tendsto : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 2, fun a ha => ?_⟩
  rw [← Nat.sqrt_eq' b]
  exact Nat.sqrt_le_sqrt ha

lemma P2M_LL_tendsto :
    Filter.Tendsto (fun N : ℕ => Real.log (Real.log ((N : ℝ) + 1)) -
      Real.log (Real.log ((Nat.sqrt N : ℝ) + 1))) Filter.atTop (nhds (Real.log 2)) := by
  have h := (P2M_log_ratio.log (by norm_num)).neg
  rw [one_div, Real.log_inv, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hs : 1 ≤ Nat.sqrt N := by rw [Nat.le_sqrt']; simpa using hN
  have hs' : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < Real.log ((Nat.sqrt N : ℝ) + 1) := Real.log_pos (by linarith)
  have h2 : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
  rw [Real.log_div h1.ne' h2.ne']
  ring

lemma P2M_B_tendsto :
    Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.Ioc (Nat.sqrt N) N,
      (1 - Real.log m / Real.log ((m : ℝ) + 1))) Filter.atTop (nhds (Real.log 2)) := by
  have hL := P2M_LL_tendsto
  have hc : Filter.Tendsto (fun N : ℕ => 1 - 1 / ((Nat.sqrt N : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp P2M_sqrt_tendsto
    have := this.const_sub 1
    simpa using this
  have hlow := hc.mul hL
  rw [one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hL ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hs : 2 ≤ Nat.sqrt N := by rw [Nat.le_sqrt']; simpa using hN
    have hsN : Nat.sqrt N + 1 ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
    have := (P2M_tsum (Nat.sqrt N + 1) (N + 1) (by omega) hsN).2
    rw [Finset.Ico_add_one_add_one_eq_Ioc] at this
    push_cast at this
    exact this
  · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hs : 2 ≤ Nat.sqrt N := by rw [Nat.le_sqrt']; simpa using hN
    have hsN : Nat.sqrt N + 1 ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
    have := (P2M_tsum (Nat.sqrt N + 1) (N + 1) (by omega) hsN).1
    rw [Finset.Ico_add_one_add_one_eq_Ioc] at this
    push_cast at this
    exact this

/-- Σ_{√N < p ≤ N} 1/p → log 2 (Mertens). -/
lemma P2M_mertens_half :
    Filter.Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N+1)).filter
        (fun p => p.Prime ∧ N < p ^ 2), (1 : ℝ) / p)
      Filter.atTop (nhds (Real.log 2)) := by
  have hLs : Filter.Tendsto (fun N : ℕ => Real.log ((Nat.sqrt N : ℝ) + 1)) Filter.atTop
      Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp P2M_sqrt_tendsto).atTop_add
      tendsto_const_nhds)
  have h0 : Filter.Tendsto (fun N : ℕ => 15 / Real.log ((Nat.sqrt N : ℝ) + 1)) Filter.atTop
      (nhds 0) := by
    have := hLs.inv_tendsto_atTop.const_mul 15
    simpa [div_eq_mul_inv] using this
  have hdiff : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Ioc (Nat.sqrt N) N, (if n.Prime then Real.log n / n else 0) / Real.log n
      - ∑ m ∈ Finset.Ioc (Nat.sqrt N) N, (1 - Real.log m / Real.log ((m : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards with N; exact abs_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hs : 1 ≤ Nat.sqrt N := by rw [Nat.le_sqrt']; simpa using hN
      exact P2M_rest _ _ hs (Nat.sqrt_le_self N)
  have htot := hdiff.add P2M_B_tendsto
  rw [zero_add] at htot
  refine htot.congr (fun N => ?_)
  rw [P2M_half_reform]
  ring

lemma P2M_big_card_le (N : ℕ) : ((Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2)).card
    ≤ ((Finset.range (N+1)).filter Nat.Prime).card := by
  apply Finset.card_le_card
  intro p; simp only [Finset.mem_filter]; tauto

lemma P2M_floor_sum :
    Filter.Tendsto (fun N : ℕ => (∑ p ∈ (Finset.range (N+1)).filter
        (fun p => p.Prime ∧ N < p ^ 2), ((N / p : ℕ) : ℝ)) / N)
      Filter.atTop (nhds (Real.log 2)) := by
  have hl := P2M_mertens_half.sub P2M_pi_little_o
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl P2M_mertens_half ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN', sub_mul, Finset.sum_mul, div_mul_cancel₀ _ hN'.ne']
    have hc : (((Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2)).card : ℝ)
        ≤ ((Finset.range (N+1)).filter Nat.Prime).card := by exact_mod_cast P2M_big_card_le N
    have : ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), (1 : ℝ) / p * N
        - (((Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2)).card : ℝ)
        ≤ ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), ((N / p : ℕ) : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter] at hp
      have := P2M_floor_lower N p hp.2.1.pos
      push_cast
      rw [one_div_mul_eq_div]; linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN', Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [one_div_mul_eq_div]
    exact Nat.cast_div_le

lemma P2M_small :
    Filter.Tendsto (fun N : ℕ => (∑ p ∈ (Finset.range (N+1)).filter
        (fun p => p.Prime ∧ p ^ 2 ≤ N), (p : ℝ)) / N)
      Filter.atTop (nhds 0) := by
  have hg := P2M_pi_little_o.comp P2M_sqrt_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp only [Function.comp]
    set s := Nat.sqrt N with hs
    have hs1 : 1 ≤ s := by rw [hs, Nat.le_sqrt']; simpa using hN
    have hss : s * s ≤ N := Nat.sqrt_le N
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs1
    have hsub : (Finset.range (N+1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ N)
        ⊆ (Finset.range (s+1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨?_, hp.2.1⟩
      have := Nat.le_sqrt'.mpr hp.2.2
      omega
    have h1 : ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ N), (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (s+1)).filter Nat.Prime, (s : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact_mod_cast (by omega : p ≤ s)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hss' : (s : ℝ) * s ≤ N := by exact_mod_cast hss
    rw [div_le_div_iff₀ hN' hs']
    calc (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ N), (p : ℝ)) * s
        ≤ (((Finset.range (s+1)).filter Nat.Prime).card * s) * s := by gcongr
      _ = ((Finset.range (s+1)).filter Nat.Prime).card * (s * s) := by ring
      _ ≤ ((Finset.range (s+1)).filter Nat.Prime).card * N := by gcongr

lemma P2M_err (f : ℕ → ℝ) (c : ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfx : ∀ x, f x ≤ x)
    (hf : Filter.Tendsto (fun x : ℕ => f x / x) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun N : ℕ => (∑ p ∈ (Finset.range (N+1)).filter
        (fun p => p.Prime ∧ N < p ^ 2), |f (N / p) - c * ((N / p : ℕ) : ℝ)|) / N)
      Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall (fun N => lt_of_lt_of_le ha (by
    have : 0 ≤ ∑ p ∈ (Finset.range (N+1)).filter
        (fun p => p.Prime ∧ N < p ^ 2), |f (N / p) - c * ((N / p : ℕ) : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    positivity)), fun ε hε => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ := ε / (4 * (Real.log 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hf δ hδ0
  set X' := max X 1 with hX'
  set K : ℝ := (1 + |c|) * X' with hK
  have hK0 : 0 < K := by
    have : (1 : ℝ) ≤ X' := by exact_mod_cast le_max_right X 1
    positivity
  have hb : ∀ x : ℕ, |f x - c * x| ≤ δ * x + K := by
    intro x
    by_cases hx : X' ≤ x
    · have hx1 : 1 ≤ x := le_trans (le_max_right X 1) hx
      have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
      have hd := hX x (le_trans (le_max_left X 1) hx)
      rw [Real.dist_eq] at hd
      have : f x - c * x = (f x / x - c) * x := by field_simp
      rw [this, abs_mul, abs_of_pos hxpos]
      have : |f x / ↑x - c| * x ≤ δ * x := by gcongr
      linarith
    · push_neg at hx
      have hxX : (x : ℝ) ≤ X' := by exact_mod_cast hx.le
      have h1 : |f x - c * x| ≤ |f x| + |c * x| := abs_sub _ _
      rw [abs_of_nonneg (hf0 x), abs_mul, Nat.abs_cast] at h1
      have h2 := hfx x
      have h3 : (1 + |c|) * x ≤ K := by rw [hK]; gcongr
      have : 0 ≤ δ * x := by positivity
      nlinarith [abs_nonneg c]
  have hM := (tendsto_order.1 P2M_mertens_half).2 (Real.log 2 + 1) (by linarith)
  have hP := (tendsto_order.1 P2M_pi_little_o).2 (ε / (2 * K)) (by positivity)
  filter_upwards [hM, hP, Filter.eventually_ge_atTop 1] with N hMN hPN hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set big := (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2) with hbig
  have h1 : ∑ p ∈ big, |f (N / p) - c * ((N / p : ℕ) : ℝ)| ≤
      ∑ p ∈ big, (δ * ((1 : ℝ) / p * N) + K) := by
    apply Finset.sum_le_sum
    intro p _
    refine (hb _).trans ?_
    have : ((N / p : ℕ) : ℝ) ≤ (1 : ℝ) / p * N := by
      rw [one_div_mul_eq_div]; exact Nat.cast_div_le
    gcongr
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul] at h1
  have hc : (big.card : ℝ) ≤ ((Finset.range (N+1)).filter Nat.Prime).card := by
    exact_mod_cast P2M_big_card_le N
  rw [div_lt_iff₀ hN'] at hPN
  rw [div_lt_iff₀ hN']
  have e1 : δ * ((∑ p ∈ big, (1 : ℝ) / p) * N) ≤ δ * ((Real.log 2 + 1) * N) := by
    gcongr
  have e2 : δ * ((Real.log 2 + 1) * N) = ε * N / 4 := by
    rw [hδ]; field_simp
  have e3 : (big.card : ℝ) * K ≤ ((Finset.range (N+1)).filter Nat.Prime).card * K := by
    gcongr
  have e4 : (((Finset.range (N+1)).filter Nat.Prime).card : ℝ) * K < ε * N / 2 := by
    have := mul_lt_mul_of_pos_right hPN hK0
    calc _ < ε / (2 * K) * N * K := this
      _ = ε * N / 2 := by field_simp
  nlinarith

/-- abstract averaging lemma. -/
lemma P2M_abstract (f : ℕ → ℝ) (c : ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfx : ∀ x, f x ≤ x)
    (hf : Filter.Tendsto (fun x : ℕ => f x / x) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, f (min (p-1) (N/p))) / N)
      Filter.atTop (nhds (c * Real.log 2)) := by
  have hsplit : ∀ N : ℕ, ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, f (min (p-1) (N/p)) =
      ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ N), f (min (p-1) (N/p)) +
      ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), f (N/p) := by
    intro N
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (N+1)).filter Nat.Prime)
      (fun p => N < p^2), Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.sum_congr (by ext; simp [not_lt])
      intros; rfl
    · apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hpp := hp.2.1.pos
      have : N / p < p := by
        rw [Nat.div_lt_iff_lt_mul hpp]; nlinarith [hp.2.2]
      rw [min_eq_right (by omega)]
  set A : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ N), f (min (p-1) (N/p))
  set B : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), f (N/p)
  set F : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ N < p ^ 2), ((N / p : ℕ) : ℝ)
  have hA : Filter.Tendsto (fun N : ℕ => A N / N) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds P2M_small ?_ ?_
    · filter_upwards with N
      have : 0 ≤ A N := Finset.sum_nonneg (fun p _ => hf0 _)
      positivity
    · filter_upwards with N
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      apply Finset.sum_le_sum
      intro p _
      refine (hfx _).trans ?_
      exact_mod_cast (min_le_left _ _).trans (Nat.sub_le p 1)
  have hE : Filter.Tendsto (fun N : ℕ => (B N - c * F N) / N) Filter.atTop (nhds 0) := by
    have he := P2M_err f c hf0 hfx hf
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards with N
      exact abs_nonneg _
    · filter_upwards with N
      simp only [Function.comp]
      rw [abs_div, Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      simp only [B, F, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
  have hF := P2M_floor_sum
  have htot := (hA.add (hF.const_mul c)).add hE
  rw [zero_add, add_zero] at htot
  refine htot.congr (fun N => ?_)
  rw [hsplit N]
  simp only [A, B, F]
  ring

lemma P2MG_le (x : ℕ) : P2MG x ≤ x := by
  unfold P2MG
  calc ({m | P2MGood m} ∩ Set.Icc 1 x).ncard ≤ (Set.Icc 1 x).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 x)
    _ = x := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]; exact Nat.add_sub_cancel _ _

lemma P2MG_density :
    Filter.Tendsto (fun x : ℕ => (P2MG x : ℝ) / x) Filter.atTop (nhds (Real.log 2)) := by
  have h := P2M_abstract (fun n => (n : ℝ)) 1 (fun x => Nat.cast_nonneg x) (fun x => le_refl _) ?_
  · rw [one_mul] at h
    refine h.congr (fun N => ?_)
    rw [P2MG_eq]; push_cast; rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have : (x : ℝ) ≠ 0 := by positivity
    field_simp

end Prove2MeDivisorSumPreimages.Proof_dominant_family_density

open Prove2MeDivisorSumPreimages.Proof_dominant_family_density

theorem Prove2MeDivisorSumPreimages.dominant_family_density :
    Density {n | Dominant n} ((Real.log 2)^2) := by
  have h := P2M_abstract (fun n => (P2MG n : ℝ)) (Real.log 2) (fun x => Nat.cast_nonneg _)
    (fun x => by exact_mod_cast P2MG_le x) P2MG_density
  unfold Density
  rw [sq]
  refine h.congr (fun N => ?_)
  rw [P2M_count]; push_cast; rfl
