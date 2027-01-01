import Erdos1183.FastReserve
import Erdos1183.FastGrow

/-! A new batch of any prescribed size, with an easily projected
period and a polynomial cost per new prime. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}

structure Fresh (S : Finset ℕ) (r u : ℕ) (C : Channel) : Prop where
  valid : C.Valid
  primes : C.primes = r
  batches : C.batches = 1
  avoid : Disjoint C.period.primeFactors S
  small : C.period.primeFactors.card ≤ r+1
  low : ∀ p ∈ C.period.primeFactors, u^2 ≤ p
  upper : C.period ≤ u^(4096*(r+1))

theorem fresh (hr : r + S.card + 65 ≤ u) :
    ∃ C : Channel, Fresh S r u C := by
  have hu : 65 ≤ u := by omega
  have hu' : 65 ≤ u^2 := hu.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨T,hT,hs,h⟩ := few_new hr
  have hp : ∀ p ∈ T, p.Prime := fun p hp => (h p hp).1
  have hq : modulus T ≤ u^(33*r) := by
    unfold modulus
    refine (prod_le_prod (fun p hm => (h p hm).2.2.2)).trans ?_
    rw [prod_const,hT,← pow_mul]
  have ht : (T ∪ S).card+2 ≤ u :=
    (Nat.add_le_add_right (card_union_le T S) _).trans (by omega)
  obtain ⟨p,hP,hb,hl,h4,hc⟩ := denom hu ht hq
  rw [Nat.mul_comm (r+1) 4096] at hc
  have hn : p ∉ T := fun hv => hb (mem_union_left _ hv)
  have hm : batch p T := ⟨fun v hv => ⟨⟨hp _ hv, (by decide : 64 ≤ 65).trans
    (hu'.trans (h _ hv).2.2.1)⟩,(h _ hv).2.1⟩,by omega,h4,prime_coprime hp hP hn⟩
  have : Fact p.Prime := ⟨hP⟩
  have he : (single hm).period.primeFactors = insert p T := prime_period hp hP
  refine ⟨single hm,single_valid hm,hT,rfl,?_,?_,?_,hc⟩
  · rw [he,disjoint_insert_left]
    exact ⟨fun h' => hb (mem_union_right _ h'),hs⟩
  · rw [he,card_insert_of_notMem hn,hT]
  · rw [he]
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hl
    exact (h v hv).2.2.1

end
end Erdos1183.Fast
