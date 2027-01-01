import Erdos1183.PrimeLifts

/-! A supply of at least K/4 suitable fast primes below K^11. -/
namespace Erdos1183.PrimePool
open Finset
open scoped Classical
noncomputable section


variable {K n p : ℕ}

def block (K : ℕ) := ∏ n ∈ range K, sample K n

theorem sample_pos (K n : ℕ) : 0 < sample K n := by
  unfold sample
  omega

theorem sample_small (hK : 4 ≤ K) (hn : n < K) : sample K n ≤ K^11 := by
  have hx : value K n ≤ 4*K^4 := by
    unfold value
    have := Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) K
    omega
  have ha : 17 ≤ K^3 := (show 17 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hK _)
  have hb : 1 ≤ K^8 := Nat.one_le_pow 8 K (by omega)
  calc
    _ ≤ (4*K^4)^2 + K^8 := Nat.add_le_add (Nat.pow_le_pow_left hx _) hb
    _ = 17 * K^8 := by ring
    _ ≤ K^3 * K^8 := Nat.mul_le_mul_right _ ha
    _ = _ := by ring

theorem block_large (K : ℕ) : K^(8*K) ≤ block K := by
  calc
    _ = ∏ _n ∈ range K, K^8 := by simp [pow_mul]
    _ ≤ _ := by
      apply prod_le_prod
      intro n _
      calc
        K^8 = (K^4)^2 := by ring
        _ ≤ (value K n)^2 := Nat.pow_le_pow_left (by unfold value; omega) _
        _ ≤ sample K n := Nat.le_succ _

theorem block_pos (K : ℕ) : 0 < block K :=
  prod_pos (fun n _ => sample_pos K n)

theorem block_mult (hK : 4 ≤ K) (hp : p.Prime) :
    (block K).factorization p ≤ 2 * (K.factorial.factorization p + Nat.log p (K^11)) := by
  let b := Nat.log p (K^11) + 1
  have hb : Nat.log p K < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_self_pow (by decide : 11 ≠ 0) _))
  rw [block,Nat.factorization_prod_apply (g := sample K)
       (fun x _ => (sample_pos K x).ne'), Nat.factorization_factorial hp hb]
  calc
    _ = ∑ n ∈ range K, ∑ j ∈ Ico 1 b, if p^j ∣ sample K n then 1 else 0 := by
      apply sum_congr rfl
      intro n hn
      have hi : sample K n < p^b := lt_of_le_of_lt (sample_small hK (mem_range.mp hn))
        (Nat.lt_pow_succ_log_self hp.one_lt _)
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (sample_pos K n) hi,card_filter]
    _ ≤ ∑ j ∈ Ico 1 b, 2 * (K / p^j + 1) := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [← card_filter]
      exact count_lifts hp (mem_Ico.mp hj).1 K
    _ = _ := by rw [← mul_sum,sum_add_distrib]; simp [b]

def pool (K : ℕ) := (block K).primeFactors

theorem pool_spec (hK : 4 ≤ K) (hp : p ∈ pool K) :
    p.Prime ∧ p % 4 = 1 ∧ p ≤ K^11 := by
  obtain ⟨ht,hb,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨n,hn,hd⟩ := ((Nat.prime_iff.mp ht).dvd_finsetProd_iff (sample K)).mp hb
  exact ⟨ht,prime_residue ht hd,(Nat.le_of_dvd (sample_pos K n) hd).trans
    (sample_small hK (mem_range.mp hn))⟩

theorem partial_prod {N : ℕ} (hn : N ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p^N.factorization p) ≤ N := by
  let t := s ∩ N.primeFactors
  have he : (∏ p ∈ t, p^N.factorization p) = ∏ p ∈ s, p^N.factorization p := by
    refine prod_subset inter_subset_left ?_
    intro p hp ht
    have hd : ¬p ∣ N := fun h => ht (mem_inter.mpr
      ⟨hp,Nat.mem_primeFactors.mpr ⟨hs p hp,h,hn⟩⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]
  rw [← he]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ?_
  exact (prod_dvd_prod_of_subset t N.primeFactors (fun p => p^N.factorization p)
    inter_subset_right).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm)

theorem block_small (hK : 4 ≤ K) : block K ≤ K^(2*K+22*(pool K).card) := by
  have hs : ∀ p ∈ pool K, p.Prime := fun _ hp => (pool_spec hK hp).1
  calc
    _ = ∏ p ∈ pool K, p^(block K).factorization p :=
        Nat.prod_primeFactors_pow_factorization (block_pos K).ne'
    _ ≤ ∏ p ∈ pool K, (p^K.factorial.factorization p * K^11)^2 := by
      apply prod_le_prod
      intro p hp
      calc
        _ ≤ p^(2*(K.factorial.factorization p + Nat.log p (K^11))) :=
          Nat.pow_le_pow_right (hs p hp).pos (block_mult hK (hs p hp))
        _ ≤ _ := by
          rw [Nat.mul_comm 2,pow_mul,pow_add]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
            (Nat.pow_log_le_self _ (by positivity))) _
    _ = ((∏ p ∈ pool K, p^K.factorial.factorization p) *
          (K^11)^(pool K).card)^2 := by rw [prod_pow,prod_mul_distrib,prod_const]
    _ ≤ (K^K * (K^11)^(pool K).card)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _
        ((partial_prod K.factorial_ne_zero _ hs).trans (Nat.factorial_le_pow K))) _
    _ = _ := by rw [← pow_mul,← pow_add,← pow_mul]; congr 1; ring

theorem pool_card (hK : 4 ≤ K) : K ≤ 4 * (pool K).card := by
  have h := (Nat.pow_le_pow_iff_right (by omega : 1 < K)).mp
    ((block_large K).trans (block_small hK))
  omega

/-- Generate fresh primes with an explicit polynomial size bound, omitting
a finite set of earlier primes and everything below a threshold. -/
theorem supply (r lo : ℕ) (banned : Finset ℕ) :
    ∃ s : Finset ℕ, s.card = r ∧ Disjoint s banned ∧
      ∀ p ∈ s, p.Prime ∧ p % 4 = 1 ∧ lo ≤ p ∧ p ≤ (4*(r+lo+banned.card+1))^11 := by
  let K := 4 * (r+lo+banned.card+1)
  have hk : 4 ≤ K := by unfold K; omega
  let t := range lo ∪ banned
  have ht : t.card ≤ lo+banned.card := by
    simpa [t] using card_union_le (range lo) banned
  have hm : r ≤ (pool K \ t).card := by
    have h1 := pool_card hk
    have h2 := card_le_card_sdiff_add_card (s := pool K) (t := t)
    unfold K at *
    omega
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hm
  refine ⟨s,he,disjoint_left.mpr ?_,?_⟩
  · intro i hi hb
    exact (mem_sdiff.mp (hs hi)).2 (mem_union_right _ hb)
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hs hp)
    obtain ⟨h3,h4,h5⟩ := pool_spec hk h1
    have hlo : lo ≤ p := le_of_not_gt fun h => h2 (mem_union_left _ (mem_range.mpr h))
    exact ⟨h3,h4,hlo,h5⟩

end
end Erdos1183.PrimePool
