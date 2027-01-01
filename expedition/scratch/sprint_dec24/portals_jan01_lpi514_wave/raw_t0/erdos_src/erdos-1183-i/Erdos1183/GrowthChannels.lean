import Erdos1183.GrowthLate
import Erdos1183.FastWidth

/-! Realize the sampled budget by deterministic, nested fast channels. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


def channels := Fast.chain batch

theorem valid (j : ℕ) : (channels j).Valid := Fast.chain.valid _ _

theorem divides (h : i ≤ j) : (channels i).period ∣ (channels j).period :=
  Fast.chain.divides _ h

theorem symbols (h : i ≤ j) (he : (channels j).symbol n = (channels j).symbol m) :
    (channels i).symbol n = (channels i).symbol m := Fast.chain.symbols _ h he

theorem batches (j : ℕ) : (channels j).batches = j+1 := Fast.chain.batches _ _

theorem primes (j : ℕ) : (channels j).primes = target j :=
  (Fast.chain.primes _ _).trans (total j)

theorem sampled_primes (i : ℕ) : (channels (group i)).primes = budget i :=
  primes (group i)

theorem batch_ratio : ∀ᶠ i in atTop,
    16*(channels (group i)).batches ≤ (channels (group i)).primes := by
  filter_upwards [budget_strong 16 1,eventually_gt_atTop 0] with i h hi
  rw [batches,sampled_primes]
  rw [pow_one] at h
  have := group_le hi
  omega

theorem budget_upper (hi : 0 < i) : budget i ≤ 2^(rank i+1) :=
  (mass_mono (base_le_self hi)).trans (mass_size i).2.le

theorem level_bound : ∀ᶠ i in atTop,
    Fast.chain.level (channels (group i)) ≤ 2^(rank i+2) := by
  filter_upwards [budget_strong 66 1,eventually_gt_atTop 0] with i h hi
  unfold Fast.chain.level
  rw [batches,sampled_primes,pow_succ _ (rank i+1)]
  rw [pow_one] at h
  have := group_le hi
  have := budget_upper hi
  omega

def width (i : ℕ) := 8192*(rank i+2)*budget i

theorem period : ∀ᶠ i in atTop, (channels (group i)).period ≤ 2^width i := by
  filter_upwards [level_bound,batch_ratio] with i hl hb
  have h := Fast.chain.width batch (group i)
  refine h.trans ((Nat.pow_le_pow_left hl _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change (rank i+2)*(4096*((channels (group i)).primes+(channels (group i)).batches)) ≤ _
  rw [sampled_primes] at hb ⊢
  unfold width
  rw [mul_comm 8192, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
end
end Erdos1183.Growth
