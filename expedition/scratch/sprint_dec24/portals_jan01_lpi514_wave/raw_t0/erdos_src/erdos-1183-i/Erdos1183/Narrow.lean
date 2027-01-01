import Erdos1183.PrimeSupply
import Mathlib.Combinatorics.Pigeonhole

/-! Narrow pools of odd primes. The only large source of primes used here
is the support of the central binomial coefficient. -/
namespace Erdos1183.PrimePool
open Finset
open scoped Classical
noncomputable section


def binomPrimes (n : ℕ) := n.centralBinom.primeFactors

theorem upper_prime {n p : ℕ} (h : p ∈ binomPrimes n) :
    p.Prime ∧ p ≤ 2*n := by
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp h
  have e : 1 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization hz).mp (by simpa using hd)
  refine ⟨hp,?_⟩
  by_contra! hl
  rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hl] at e
  omega

theorem binom_count {n l : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ 2^l) :
    n ≤ l * (binomPrimes n).card := by
  have hi : 2^n ≤ n.centralBinom := by
    have h := Nat.four_pow_lt_mul_centralBinom n hn
    rw [show 4^n = 2^n * 2^n by rw [← mul_pow]; rfl] at h
    have h' := h.trans (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (n.centralBinom_pos))
    exact (Nat.lt_of_mul_lt_mul_left h').le
  have he : n.centralBinom ≤ 2^(l * (binomPrimes n).card) := by
    calc
      _ = ∏ p ∈ binomPrimes n, p^n.centralBinom.factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero n)
      _ ≤ ∏ _p ∈ binomPrimes n, 2^l := by
        apply prod_le_prod
        intro p _
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact (Nat.pow_factorization_choose_le (show 0 < 2*n by omega)).trans hl
      _ = _ := by rw [prod_const,pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans he)

theorem large_pool {u : ℕ} (hu : 512 ≤ u) :
    4 * u^100 ≤ (binomPrimes (u^102)).card := by
  have hi : 2*u^102 ≤ 2^(102*u+1) := by
    rw [pow_succ' 2 (102*u),mul_comm 102, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hn : 4 ≤ u^102 := le_trans (by omega) (Nat.le_self_pow (by decide) _)
  have he : 4*(102*u+1) ≤ u^2 := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 102*u+1 by omega)
  calc
    _ = (4*(102*u+1)) * u^100 := by ring
    _ ≤ u^2 * u^100 := Nat.mul_le_mul_right _ he
    _ = u^102 := by ring
    _ ≤ _ := binom_count hn hi

theorem narrow {u : ℕ} (hu : 512 ≤ u)
    (banned : Finset ℕ) (hb : banned.card ≤ u^100) :
    ∃ q : ℕ, u^100 ≤ q ∧ q ≤ 2*u^102 ∧
      ∃ s : Finset ℕ, u^95 ≤ s.card ∧ Disjoint s banned ∧
        ∀ p ∈ s, p.Prime ∧ q ≤ p ∧ p < q + u^98 := by
  let S := binomPrimes (u^102)
  let t := range (u^100) ∪ banned
  let T := S \ t
  have ht : t.card ≤ u^100 + banned.card := by
    simpa [t] using card_union_le (range (u^100)) banned
  have hT : 2*u^100 ≤ T.card := by
    have h := card_le_card_sdiff_add_card (s := S) (t := t)
    have he : 4*u^100 ≤ S.card := large_pool hu
    change 2*u^100 ≤ (S \ t).card
    omega
  let b := fun p : ℕ => p / u^98
  let U := range (2*u^4 + 1)
  have hf : ∀ p ∈ T, b p ∈ U := by
    intro p hp
    have hx : p ≤ 2*u^102 := (upper_prime (mem_sdiff.mp hp).1).2
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < u^98)).mpr
    have he : (2*u^4+1) * u^98 = 2*u^102 + u^98 := by ring
    rw [he]
    exact lt_of_le_of_lt hx (Nat.lt_add_of_pos_right (by positivity))
  have hvol : U.card * u^95 < T.card := by
    dsimp only [U]
    rw [card_range]
    have hh : 2*u^4 + 1 < 2*u^5 := by
      have hh := Nat.mul_le_mul_right (u^4) hu
      have hu' : 0 < u^4 := by positivity
      rw [show u^5 = u * u^4 by ring]
      omega
    exact (Nat.mul_lt_mul_of_pos_right hh (by positivity : 0 < u^95)).trans_le
      (by rw [mul_assoc,← pow_add]; exact hT)
  obtain ⟨k,_,hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hvol
  let R := T.filter (fun p => b p = k)
  have hne : R.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hk)
  let q := R.min' hne
  have hq : q ∈ R := min'_mem _ _
  obtain ⟨hqt,hbq⟩ := mem_filter.mp hq
  obtain ⟨hqs,hqo⟩ := mem_sdiff.mp hqt
  refine ⟨q,le_of_not_gt (fun h => hqo (mem_union_left _ (mem_range.mpr h))),
    (upper_prime hqs).2,R,hk.le,disjoint_left.mpr ?_,?_⟩
  · intro p hp he
    exact (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_union_right _ he)
  · intro p hp
    obtain ⟨hpt,hbp⟩ := mem_filter.mp hp
    refine ⟨(upper_prime (mem_sdiff.mp hpt).1).1, min'_le _ _ hp,?_⟩
    have he : p / u^98 = q / u^98 := hbp.trans hbq.symm
    have hl := Nat.lt_mul_div_succ p (by positivity : 0 < u^98)
    rw [he,mul_add,mul_one,mul_comm (u^98)] at hl
    exact hl.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

end
end Erdos1183.PrimePool
