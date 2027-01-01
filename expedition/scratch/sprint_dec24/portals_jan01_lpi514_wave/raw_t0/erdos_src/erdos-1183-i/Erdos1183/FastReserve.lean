import Erdos1183.CleanFast
import Erdos1183.PrimeSupply
import Mathlib.Data.Nat.PrimeFin

/-! Reserve a sparse set of primes for all fast periods. This permits
slow places to avoid even very late periods without a congruence
condition on the slow primes. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}

def Sparse (s : Finset ℕ) : Prop :=
  ∀ t : ℕ, (s.filter fun p => p ≤ t^2).card ≤ t

theorem sparse_empty : Sparse ∅ := by simp [Sparse]

theorem Sparse.append (hs : Sparse S)
    (ht : ∀ p ∈ T, (S.card+T.card)^2 ≤ p) : Sparse (S ∪ T) := by
  intro t
  by_cases h : S.card + T.card ≤ t
  · exact (card_filter_le ..).trans ((card_union_le ..).trans h)
  have he : (S ∪ T).filter (fun p => p ≤ t^2) ⊆ S.filter (fun p => p ≤ t^2) := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨(mem_union.mp hu).resolve_right ?_,hp⟩
    intro hT
    have h1 := (ht p hT).trans hp
    nlinarith
  exact (card_le_card he).trans (hs t)

theorem prime_modulus (hs : ∀ p ∈ S, p.Prime) : (modulus S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert a S h ih =>
    have hP := hs a (mem_insert_self _ _)
    have hf : ∀ p ∈ S, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hp : 0 < modulus S := mod_pos hf
    have he : modulus (insert a S) = a * modulus S := by unfold modulus; rw [prod_insert h]
    rw [he,Nat.primeFactors_mul hP.ne_zero hp.ne',hP.primeFactors,ih hf,singleton_union]

theorem prime_period (hs : ∀ p ∈ S, p.Prime) (hp : p.Prime) :
    (period p (modulus S)).primeFactors = insert p S := by
  have hq : 0 < modulus S := mod_pos hs
  rw [period,Nat.primeFactors_mul hq.ne' (pow_ne_zero _ hp.ne_zero),prime_modulus hs,
    Nat.primeFactors_prime_pow (by decide) hp,union_singleton]

theorem prime_coprime (hs : ∀ p ∈ S, p.Prime) (hp : p.Prime) (hd : p ∉ S) :
    (modulus S).Coprime p := by
  have hq : 0 < modulus S := mod_pos hs
  rw [← Nat.disjoint_primeFactors hq.ne' hp.ne_zero,prime_modulus hs,hp.primeFactors,
    disjoint_singleton_right]
  exact hd

end
end Erdos1183.Fast
