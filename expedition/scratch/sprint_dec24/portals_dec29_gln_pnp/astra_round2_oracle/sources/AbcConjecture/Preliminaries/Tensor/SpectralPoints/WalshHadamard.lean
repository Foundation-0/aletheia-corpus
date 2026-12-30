module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.OnePointExtension
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace SpectralPoints
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def sg (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma walshHadamard_add_left (x x' y : Bits n) : WalshHadamardMatrix K n (x + x') y = WalshHadamardMatrix K n x y * WalshHadamardMatrix K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [WalshHadamardMatrix, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma walshHadamard_comm (x y : Bits n) : WalshHadamardMatrix K n x y = WalshHadamardMatrix K n y x := by simp only [WalshHadamardMatrix, mul_comm]
lemma walshHadamard_add_right (x y y' : Bits n) : WalshHadamardMatrix K n x (y + y') = WalshHadamardMatrix K n x y * WalshHadamardMatrix K n x y' := by
  simp only [walshHadamard_comm x, walshHadamard_add_left]
lemma exists_walshHadamard_eq_sg (x y : Bits n) : ∃ b, WalshHadamardMatrix K n x y = sg K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma walshHadamard_mul_self (x y : Bits n) : WalshHadamardMatrix K n x y * WalshHadamardMatrix K n x y = 1 := by
  obtain ⟨b, h⟩ := exists_walshHadamard_eq_sg (K := K) x y; cases b <;> simp [h, sg]
lemma walshHadamard_orthogonality (h2 : (2:K) ≠ 0) (x y : Bits n) :
    ∑ t, (2 ^ n)⁻¹ * WalshHadamardMatrix K n x t * WalshHadamardMatrix K n t y = ind (x = y) := by
  simp only [mul_assoc, ← mul_sum, walshHadamard_comm _ y]
  by_cases h : x = y
  · simp [h, walshHadamard_mul_self, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : WalshHadamardMatrix K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [WalshHadamardMatrix, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => WalshHadamardMatrix K n (x + y) t
  simp only [Equiv.coe_addRight, walshHadamard_add_right, e, ← sum_mul] at this
  simp only [← walshHadamard_add_left, h, ind_false]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, WalshHadamardMatrix K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end SpectralPoints
