import Conjectures.RandomCayleyIndependence.ForbiddenSumsCost
import Mathlib.NumberTheory.Bertrand

/-!
# Forbidden sums: total

Assembly of a good chain for an arbitrary finite abelian group with explicit cost bound.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- The total cost bound for the chain. -/
def Ctot (w m Lg : ℕ) : ℕ :=
  13 + 3 * m + 4 * (w + 1) + 4 * (20 + 5 * m + 4 * w) ^ 2 * m + 5 * (Lg / w) +
    (w * Acost m + 4 * w ^ 2 * Bcost m)

theorem exists_good (w : ℕ) (hw : 1 ≤ w) (Lg : ℕ) (hLg : 1 ≤ Lg) (G : Type) [AddCommGroup G]
    [Finite G] (hG : Nat.card G ≤ 2 ^ Lg) :
    ∃ c D, Good G c D ∧ D ≤ w + 1 ∧ c ≤ Ctot w (Nat.clog 2 (Lg + 1)) Lg := by
  classical
  obtain ⟨k, Q, instQ, instF, φ, hs, hE, hc, m, hm1, hm2, hm3⟩ := struct_group w G
  have hcardQ : Nat.card Q ≤ Nat.card G := Nat.card_le_card_of_surjective φ hs
  have hk : w * k ≤ Lg := by
    have : 2 ^ (w * k) ≤ 2 ^ Lg := hc.trans (hcardQ.trans hG)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ w) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hp2' : 2 ≤ p := hp.two_le
  set lam0 := Nat.clog 2 (Lg + 1) with hlam0
  have hlam2 : Lg + 1 ≤ 2 ^ lam0 := Nat.le_pow_clog (by norm_num) _
  have hlam1 : 1 ≤ lam0 := Nat.clog_pos (by norm_num) (by omega)
  set d := Nat.clog p (Nat.card Q) with hd
  have hdle : Nat.card Q ≤ p ^ d := Nat.le_pow_clog hp.one_lt _
  have hQpos : 0 < Nat.card Q := Nat.card_pos
  have hdp : d = 0 ∨ p ^ (d - 1) < Nat.card Q := by
    by_cases h0 : d = 0
    · exact Or.inl h0
    · right
      have h1 : 1 < Nat.card Q := by
        by_contra hcon
        have : Nat.card Q = 1 := by omega
        rw [hd, this, Nat.clog_one_right] at h0
        exact h0 rfl
      exact Nat.pow_pred_clog_lt_self hp.one_lt h1
  have hdbound : w * (d - 1) < Lg ∨ d = 0 := by
    rcases hdp with h0 | h1
    · exact Or.inr h0
    · left
      have h2 : (2 ^ w) ^ (d - 1) ≤ p ^ (d - 1) := Nat.pow_le_pow_left hp1.le _
      have h3 : 2 ^ (w * (d - 1)) < 2 ^ Lg := by
        rw [pow_mul]
        exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (hcardQ.trans hG))
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
  have hdLg : d ≤ Lg := by
    rcases hdbound with h | h
    · have h5 : d - 1 ≤ w * (d - 1) := Nat.le_mul_of_pos_left _ hw
      omega
    · omega
  have hdw : d ≤ Lg / w + 1 := by
    rcases hdbound with h | h
    · have : d - 1 ≤ Lg / w := by
        rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
      omega
    · rw [h]; exact Nat.zero_le _
  have hkw : k ≤ Lg / w := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hpd : p ^ d ≤ p * Nat.card Q := by
    by_cases h0 : d = 0
    · rw [h0]; simp only [pow_zero]; nlinarith
    · have h1 := hdp.resolve_left h0
      calc p ^ d = p * p ^ (d - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ p * Nat.card Q := Nat.mul_le_mul_left _ h1.le
  have h1d : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (by norm_num) _
  have hcp : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by norm_num) _
  obtain ⟨T, hit, hsz⟩ := layer_of_emb k hE p d hdle
    (10 + 3 * Nat.clog 2 (d + 1) + 4 * Nat.clog 2 p + seedBits p d + 2 * k + 3 * d) (by
      calc 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * (3 ^ k * 8 ^ d) * p ^ d
          ≤ 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * (3 ^ k * 8 ^ d) * (p * Nat.card Q) :=
            Nat.mul_le_mul_left _ hpd
        _ = Nat.card Q * (1024 * (d + 1) ^ 3 * p ^ 4 * 2 ^ seedBits p d * (3 ^ k * 8 ^ d)) := by
            ring
        _ ≤ Nat.card Q * (2 ^ 10 * (2 ^ Nat.clog 2 (d + 1)) ^ 3 * (2 ^ Nat.clog 2 p) ^ 4 *
            2 ^ seedBits p d * (2 ^ (2 * k) * 2 ^ (3 * d))) := by
            have h10 : 1024 ≤ 2 ^ 10 := by norm_num
            have h3k : 3 ^ k ≤ 2 ^ (2 * k) := by
              calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) _
                _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
            have h8d : 8 ^ d ≤ 2 ^ (3 * d) := by
              rw [pow_mul]; norm_num
            gcongr
        _ = _ := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            ring_nf)
  -- the chain below the top layer
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hprimes : ∀ q ∈ m.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hKcard : Nat.card φ.ker ≤ 2 ^ Lg :=
    (Nat.card_le_card_of_injective (Subtype.val) Subtype.val_injective).trans hG
  obtain ⟨c', d'', hGood, hd'', hc'⟩ := good_elementary Lg m.primeFactorsList hprimes φ.ker
    (by
      intro y
      rw [hprod]
      apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
      exact hm3 y.1 (AddMonoidHom.mem_ker.1 y.2)) hKcard
  have hlen := list_len_le w m.primeFactorsList (fun q hq => (hprimes q hq).two_le)
    (by rw [hprod]; exact hm2)
  refine ⟨c' + (10 + 3 * Nat.clog 2 (d + 1) + 4 * Nat.clog 2 p + seedBits p d + 2 * k + 3 * d),
    d'' + 1, Good.step G Q φ hs T _ c' d'' hit hsz hGood, by omega, ?_⟩
  have hcl := costList_le Lg lam0 w hlam0.symm hLg m.primeFactorsList hprimes (by rw [hprod]; exact hm2)
  have hc1 : Nat.clog 2 (d + 1) ≤ lam0 := Nat.clog_mono_right 2 (by omega)
  have hc2 : Nat.clog 2 p ≤ w + 1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  have hseed : seedBits p d ≤ 4 * (20 + 5 * lam0 + 4 * w) ^ 2 * lam0 := by
    unfold seedBits ell
    have hl1 : Nat.log 2 d + 1 ≤ lam0 := by
      by_cases h0 : d = 0
      · rw [h0]; simp; omega
      · have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 h0
        have h2 : 2 ^ Nat.log 2 d < 2 ^ lam0 := by omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
        omega
    have hl2 : Nat.clog 2 (2 ^ 16 * (d + 1) ^ 5 * p ^ 4) ≤ 20 + 5 * lam0 + 4 * w := by
      apply Nat.clog_le_of_le_pow
      calc 2 ^ 16 * (d + 1) ^ 5 * p ^ 4
          ≤ 2 ^ 16 * (2 ^ lam0) ^ 5 * (2 ^ (w + 1)) ^ 4 := by
            gcongr
            · omega
            · rw [pow_succ]; omega
        _ = 2 ^ (20 + 5 * lam0 + 4 * w) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    gcongr
  unfold Ctot
  nlinarith [hcl, hc', hc1, hc2, hseed, hkw, hdw]

end RandomCayleyIndependence.ForbiddenSums
