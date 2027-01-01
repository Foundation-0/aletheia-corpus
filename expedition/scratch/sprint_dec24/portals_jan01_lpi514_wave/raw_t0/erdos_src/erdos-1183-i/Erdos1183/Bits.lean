import Erdos1183.GrowthBasics

/-! Integer bounds on finite reading costs measured in bits. -/
namespace Erdos1183
open Finset
open scoped Classical
noncomputable section

variable {a b c d e i k m n p q r s u v x y : ℕ}

def Bits (n k : ℕ) : Prop := n ≤ 2^k

namespace Bits

theorem le (h : Bits n k) : n ≤ 2^k := h
theorem refl (k : ℕ) : Bits (2^k) k := le_rfl
theorem one (k : ℕ) : Bits 1 k := Nat.pow_pos (by decide)
theorem nat (n : ℕ) : Bits n n := Nat.lt_two_pow_self.le

theorem mono (h : Bits n k) (hk : k ≤ m) : Bits n m :=
  h.le.trans (Nat.pow_le_pow_right (by decide) hk)

theorem sub (h : Bits n k) (ht : m ≤ n) : Bits m k := ht.trans h

theorem mul (h : Bits n k) (g : Bits m p) : Bits (n*m) (k+p) := by
  unfold Bits
  rw [pow_add]
  exact Nat.mul_le_mul h g

theorem pow (h : Bits n k) (m : ℕ) : Bits (n^m) (k*m) := by
  unfold Bits
  rw [pow_mul]
  exact Nat.pow_le_pow_left h m

theorem pow_le (h : Bits n k) (g : m ≤ p) : Bits (n^m) (k*p) :=
  (h.pow _).mono (Nat.mul_le_mul_left _ g)

theorem add (h : Bits n k) (g : Bits m k) : Bits (n+m) (k+1) := by
  unfold Bits at *
  rw [pow_succ]; omega

theorem succ (h : Bits n k) : Bits (n+1) (k+1) := h.add (one _)
theorem max (h : Bits n k) (g : Bits m k) : Bits (n ⊔ m) k := max_le h g

theorem div (h : Bits n k) (m : ℕ) : Bits (n/m) k := h.sub (Nat.div_le_self ..)


theorem prod {α : Type*} {S : Finset α} {f b : α → ℕ}
    (h : ∀ x ∈ S, Bits (f x) (b x)) :
    Bits (∏ x ∈ S, f x) (∑ x ∈ S, b x) := by
  unfold Bits
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod h

theorem uniform {α : Type*} {S : Finset α} {f : α → ℕ}
    (h : ∀ x ∈ S, Bits (f x) k) :
    Bits (∏ x ∈ S, f x) (k*S.card) := by
  have := prod (b := fun _ => k) h
  simpa [mul_comm] using this

end Bits
end
end Erdos1183
