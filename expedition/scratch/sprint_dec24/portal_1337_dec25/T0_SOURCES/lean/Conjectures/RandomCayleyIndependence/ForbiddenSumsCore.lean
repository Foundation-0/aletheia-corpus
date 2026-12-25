import Conjectures.RandomCayleyIndependence.ForbiddenSumsNum

/-!
# Forbidden sums: core

Natural-number form of the forbidden-sums theorem with explicit exponent bound.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

lemma X_le (w m Lg : ℕ) (hw : 1 ≤ w) (hm : 1 ≤ m) (hm2 : m ^ 2 ≤ 32 * w) (hL : Lg ≤ w ^ 3 * m) :
    1 + (m + 1) * (w + 1) ^ 2 + m * (w + 1) + Ctot w m Lg ≤ 300000 * (w ^ 2 * m) := by
  have hmw : m ≤ 32 * w := le_trans (by nlinarith) hm2
  have hY1 : 1 ≤ w ^ 2 * m := Nat.mul_pos (by positivity) hm
  have hwY : w ≤ w ^ 2 * m := by nlinarith [Nat.mul_le_mul hw hm]
  have hmY : m ≤ w ^ 2 * m := by exact Nat.le_mul_of_pos_left _ (by positivity)
  have hdiv : Lg / w ≤ w ^ 2 * m := by
    apply Nat.div_le_of_le_mul
    calc Lg ≤ w ^ 3 * m := hL
      _ = w * (w ^ 2 * m) := by ring
  have hwm : w * m ≤ w ^ 2 * m := by nlinarith [Nat.zero_le (w * m)]
  have t1 : (m + 1) * (w + 1) ^ 2 ≤ 8 * (w ^ 2 * m) := by
    have : (w + 1) ^ 2 ≤ 4 * w ^ 2 := by nlinarith
    have h2 : m + 1 ≤ 2 * m := by omega
    calc (m + 1) * (w + 1) ^ 2 ≤ (2 * m) * (4 * w ^ 2) := Nat.mul_le_mul h2 this
      _ = 8 * (w ^ 2 * m) := by ring
  have t2 : m * (w + 1) ≤ 2 * (w ^ 2 * m) := by nlinarith
  have t3 : 4 * (20 + 5 * m + 4 * w) ^ 2 * m ≤ 135424 * (w ^ 2 * m) := by
    have h1 : 20 + 5 * m + 4 * w ≤ 184 * w := by omega
    have h2 : (20 + 5 * m + 4 * w) ^ 2 ≤ (184 * w) ^ 2 := Nat.pow_le_pow_left h1 2
    calc 4 * (20 + 5 * m + 4 * w) ^ 2 * m ≤ 4 * (184 * w) ^ 2 * m := by gcongr
      _ = 135424 * (w ^ 2 * m) := by ring
  have t4 : w * Acost m ≤ 113000 * (w ^ 2 * m) := by
    unfold Acost
    have h1 : 16 + 5 * m ≤ 21 * m := by omega
    have h2 : (16 + 5 * m) ^ 2 ≤ (21 * m) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : w * (m * m ^ 2) ≤ 32 * (w ^ 2 * m) := by nlinarith [Nat.zero_le (w * m)]
    have h4 : 10 + 3 * m + 8 * m * (16 + 5 * m) ^ 2 ≤ 13 * m + 3528 * (m * m ^ 2) := by
      have : 8 * m * (16 + 5 * m) ^ 2 ≤ 8 * m * (21 * m) ^ 2 := by gcongr
      nlinarith
    calc w * Acost m ≤ w * (13 * m + 3528 * (m * m ^ 2)) := by unfold Acost; exact Nat.mul_le_mul_left _ h4
      _ = 13 * (w * m) + 3528 * (w * (m * m ^ 2)) := by ring
      _ ≤ 13 * (w ^ 2 * m) + 3528 * (32 * (w ^ 2 * m)) := by gcongr
      _ ≤ 113000 * (w ^ 2 * m) := by nlinarith
  have t5 : 4 * w ^ 2 * Bcost m ≤ 524 * (w ^ 2 * m) := by
    unfold Bcost
    nlinarith [Nat.zero_le (w ^ 2 * m)]
  unfold Ctot
  nlinarith

theorem core_chain (G : Type) [AddCommGroup G] [Finite G] :
    ∃ Y X : ℕ, Y ^ 3 ≤ 64 * (Nat.log 2 (Nat.card G) + 1) ^ 2 * Nat.clog 2 (Nat.log 2 (Nat.card G) + 1 + 1) ∧
      X ≤ 300000 * Y ∧
      ∀ K, 2 ≤ K → ∃ S : Finset G, S.card * K ≤ Nat.card G * 2 ^ X ∧
        ∀ A : Finset G, K ≤ A.card → ∀ z, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u + v + z ∈ S := by
  set n := Nat.card G with hn
  set Lg := Nat.log 2 n + 1 with hLg
  have hnpos : 0 < n := Nat.card_pos
  have hLg1 : 1 ≤ Lg := by omega
  have hGLg : n ≤ 2 ^ Lg := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  obtain ⟨hm1, hmLg, -, hm7⟩ := clog_facts Lg hLg1
  set m := Nat.clog 2 (Lg + 1) with hm
  obtain ⟨w, hw1, hLw, hwmin⟩ := exists_w Lg m hLg1 hm1
  have hm2 : m ^ 2 ≤ 32 * w := by
    have h1 : m ^ 7 ≤ 2 ^ 15 * (w ^ 3 * m) := hm7.trans (Nat.mul_le_mul_left _ hLw)
    have h2 : m ^ 6 * m ≤ (32 * w) ^ 3 * m := by
      calc m ^ 6 * m = m ^ 7 := by ring
        _ ≤ 2 ^ 15 * (w ^ 3 * m) := h1
        _ = (32 * w) ^ 3 * m := by ring
    have h3 : m ^ 6 ≤ (32 * w) ^ 3 := Nat.le_of_mul_le_mul_right h2 (by omega)
    have h4 : (m ^ 2) ^ 3 ≤ (32 * w) ^ 3 := by rw [← pow_mul]; simpa using h3
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h4
  refine ⟨w ^ 2 * m, 1 + (m + 1) * (w + 1) ^ 2 + m * (w + 1) + Ctot w m Lg, ?_, ?_, ?_⟩
  · by_cases hw1' : w = 1
    · subst hw1'
      have : m ^ 2 ≤ Lg ^ 2 := Nat.pow_le_pow_left hmLg 2
      calc (1 ^ 2 * m) ^ 3 = m ^ 2 * m := by ring
        _ ≤ Lg ^ 2 * m := Nat.mul_le_mul_right _ this
        _ ≤ 64 * Lg ^ 2 * m := by nlinarith [Nat.zero_le (Lg ^ 2 * m)]
    · have h := hwmin.resolve_left hw1'
      have hw2 : 2 ≤ w := by omega
      have h1 : w ≤ 2 * (w - 1) := by omega
      have h2 : w ^ 3 ≤ 8 * (w - 1) ^ 3 := by
        calc w ^ 3 ≤ (2 * (w - 1)) ^ 3 := Nat.pow_le_pow_left h1 3
          _ = 8 * (w - 1) ^ 3 := by ring
      have h3 : w ^ 3 * m ≤ 8 * Lg := by
        calc w ^ 3 * m ≤ 8 * (w - 1) ^ 3 * m := Nat.mul_le_mul_right _ h2
          _ = 8 * ((w - 1) ^ 3 * m) := by ring
          _ ≤ 8 * Lg := Nat.mul_le_mul_left _ h.le
      calc (w ^ 2 * m) ^ 3 = (w ^ 3 * m) ^ 2 * m := by ring
        _ ≤ (8 * Lg) ^ 2 * m := by gcongr
        _ = 64 * Lg ^ 2 * m := by ring
  · exact X_le w m Lg hw1 hm1 hm2 hLw
  · intro K hK2
    obtain ⟨c, D, hGood, hD, hc⟩ := exists_good w hw1 Lg hLg1 G hGLg
    obtain ⟨S, hS1, hS2⟩ := chain_final Lg hGood (Nat.log_mono_right hGLg |>.trans (by
      rw [Nat.log_pow (by norm_num)])) K hK2
    refine ⟨S, ?_, hS2⟩
    refine hS1.trans (Nat.mul_le_mul_left _ ?_)
    have hLg2 : Lg + 1 ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) _
    have hlam := lam_le Lg m hLg2 D
    have hDw : D ≤ w + 1 := hD
    have hc' : c ≤ Ctot w m Lg := hc
    have e1 : lam Lg D ≤ 2 ^ ((m + 1) * (w + 1) ^ 2) :=
      hlam.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDw 2)))
    have e2 : (Lg + 1) ^ D ≤ 2 ^ (m * (w + 1)) := by
      calc (Lg + 1) ^ D ≤ (2 ^ m) ^ D := Nat.pow_le_pow_left hLg2 D
        _ = 2 ^ (m * D) := by rw [pow_mul]
        _ ≤ 2 ^ (m * (w + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hDw)
    have e3 : 2 ^ c ≤ 2 ^ Ctot w m Lg := Nat.pow_le_pow_right (by norm_num) hc'
    calc 2 * lam Lg D * (Lg + 1) ^ D * 2 ^ c
        ≤ 2 * 2 ^ ((m + 1) * (w + 1) ^ 2) * 2 ^ (m * (w + 1)) * 2 ^ Ctot w m Lg := by gcongr
      _ = 2 ^ (1 + (m + 1) * (w + 1) ^ 2 + m * (w + 1) + Ctot w m Lg) := by
          rw [pow_add, pow_add, pow_add, pow_one]

end RandomCayleyIndependence.ForbiddenSums
