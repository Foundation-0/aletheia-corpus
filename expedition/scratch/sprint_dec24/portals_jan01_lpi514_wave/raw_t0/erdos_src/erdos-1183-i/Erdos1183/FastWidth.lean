import Erdos1183.FastChain

/-! A single prefix supports the coprimality tests at all earlier
heights. It is sparse enough to exclude before choosing slow slots. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}


namespace chain
variable (r : ℕ → ℕ)

theorem split (i : ℕ) : (chain r (i+1)).period =
    (chain r i).period * (nextBatch (chain r i).period (r (i+1))).period := by
  rw [chain]; rfl

theorem reserve (i : ℕ) : Sparse (chain r i).period.primeFactors ∧
    (chain r i).period.primeFactors.card ≤ (chain r i).primes + (chain r i).batches ∧
    Nat.Coprime 2 (chain r i).period := by
  induction i with
  | zero =>
    rw [chain]
    have f := next_spec 1 (r 0)
    have hs : Sparse (1:ℕ).primeFactors := by simp [Sparse]
    have ht := f.sparse hs le_rfl
    rw [f.primes,f.batches]
    exact ⟨by simpa using ht,f.small,f.odd (by unfold sizeBase; omega)⟩
  | succ i ih =>
    have f := next_spec (chain r i).period (r (i+1))
    have hp := (valid r i).positive
    rw [split,Nat.primeFactors_mul hp.ne' f.valid.positive.ne']
    refine ⟨f.sparse ih.1 le_rfl,?_,ih.2.2.mul_right (f.odd (by unfold sizeBase; omega))⟩
    apply le_trans (card_union_le ..)
    rw [primes,sum_range_succ,batches]
    have ht := ih.2.1
    rw [primes,batches] at ht
    have := f.small
    omega

def level (C : Channel) := C.primes+C.batches+65

theorem increment (i : ℕ) :
    (chain r (i+1)).period ≤ (chain r i).period *
    (level (chain r (i+1)))^(4096*(r (i+1)+1)) := by
  rw [split]
  apply Nat.mul_le_mul_left
  refine (next_spec _ _).upper.trans (Nat.pow_le_pow_left ?_ _)
  unfold level sizeBase
  have ht := (reserve r i).2.1
  rw [primes,batches] at ht
  rw [primes,batches,sum_range_succ]
  omega

theorem width (i : ℕ) :
    (chain r i).period ≤ (level (chain r i))^(4096*((chain r i).primes+(chain r i).batches)) := by
  induction i with
  | zero =>
    rw [chain]
    have f := next_spec 1 (r 0)
    rw [f.primes,f.batches]
    refine f.upper.trans (Nat.pow_le_pow_left ?_ _)
    rw [level,f.primes,f.batches,sizeBase]
    simp
  | succ i ih =>
    have ht : level (chain r i) ≤ level (chain r (i+1)) := by
      unfold level
      rw [primes,primes,batches,batches,sum_range_succ (f := r) (i+1)]
      omega
    refine (increment r i).trans ?_
    refine (Nat.mul_le_mul_right _ (ih.trans (Nat.pow_le_pow_left ht _))).trans ?_
    rw [← pow_add,primes,primes,batches,batches,sum_range_succ (f := r) (i+1)]
    exact Nat.pow_le_pow_right (by unfold level; omega) (by omega)

end chain
end
end Erdos1183.Fast
