module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure Sizes (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  heavy : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_two_pow (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma sizes {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    Sizes c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have zI : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact p2 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (pow_le_two_pow c I).trans (p2 (by omega))
  have z2 : 2 ≤ z := le_trans (p2 hI : 2 ^ 1 ≤ _) (zI.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨z2⟩
  have zz : z ≤ z ^ 1 := (pow_one z).ge
  have zi : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans zI
  have zd : d * 2 ≤ z ^ (d + 2) := zmul (exponent_le_pow _) (exponent_le_pow _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (base_pow_le_pow_of_le h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact p2 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨z2, fun α hα => ?_, zI.trans_eq (pow_one z), top (zmul (zmul (zmul (exponent_le_pow c) zi) zd) zz) (by omega),
    top (zmul (zmul (zmul zc (exponent_le_pow c)) zd) (add_le_pow_add_succ zz le_rfl)) (by omega),
    top (zmul (zmul (exponent_le_pow c) zI) zz) (by omega), top (zmul (zmul (exponent_le_pow d) zd) zz) (by omega),
    top (add_le_pow_add_succ (add_le_pow_add_succ (add_le_pow_add_succ (zmul zc (add_le_pow_add_succ zz le_rfl)) (exponent_le_pow 1)) (zmul (exponent_le_pow d) (zmul (exponent_le_pow 2) zz))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (pow_le_two_pow c I) (le_trans ?_ (p2 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma room {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (p2 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (pow_le_two_pow c I)
    (by positivity)

end
end AbcFoundations.Diagonal.Splitting
