import Ising.Shared.Lattice.Coefficients.CoeffModelDefs

/-!
# The tree operations of the coefficient model, on tables of functions
-/

namespace Ising3D

/-- A table only depends on the values at masks below `2 ^ n`. -/
theorem treeTab_congr (n : ℕ) {g g' : ℕ → ℕ} (h : ∀ s < 2 ^ n, g s = g' s) :
    treeTab n g = treeTab n g' := by
  induction n generalizing g g' with
  | zero =>
    simp only [treeTab]
    rw [h 0 (by simp)]
  | succ n ih =>
    simp only [treeTab]
    rw [ih (g := fun s ↦ g (2 * s)) (g' := fun s ↦ g' (2 * s))
        fun s hs ↦ h _ (by rw [pow_succ]; omega),
      ih (g := fun s ↦ g (2 * s + 1)) (g' := fun s ↦ g' (2 * s + 1))
        fun s hs ↦ h _ (by rw [pow_succ]; omega)]

/-- The head of a table is the value at the empty mask. -/
theorem treeHead_treeTab (n : ℕ) (g : ℕ → ℕ) : treeHead (treeTab n g) = g 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [treeTab, treeHead, ih, mul_zero]

/-- `treeZero` is the table of the zero function. -/
theorem treeZero_eq_treeTab (n : ℕ) : treeZero n = treeTab n fun _ ↦ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [treeZero, treeTab, ih]

/-- `treeDelta` is the table of the indicator of the empty mask. -/
theorem treeDelta_eq_treeTab (n : ℕ) :
    treeDelta n = treeTab n fun s ↦ if s = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [treeDelta, treeTab, ih, treeZero_eq_treeTab]

/-- Entrywise addition of tables. -/
theorem treeAdd_treeTab (n : ℕ) (g h : ℕ → ℕ) :
    treeAdd (treeTab n g) (treeTab n h) = treeTab n fun s ↦ g s + h s := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih => simp only [treeTab, treeAdd, ih]

/-- Scalar multiplication of a table. -/
theorem treeSmul_treeTab (w n : ℕ) (g : ℕ → ℕ) :
    treeSmul w (treeTab n g) = treeTab n fun s ↦ w * g s := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [treeTab, treeSmul, ih]

/-- Xor of two numbers written as twice a number plus a bit. -/
theorem two_mul_add_toNat_xor (a b : Bool) (m k : ℕ) :
    (2 * m + a.toNat) ^^^ (2 * k + b.toNat) = 2 * (m ^^^ k) + (a != b).toNat := by
  rw [← Nat.bit_val, ← Nat.bit_val, Nat.xor_bit, Nat.bit_val]

/-- Flipping bit `i` of the index. -/
theorem treeFlip_treeTab {i n : ℕ} (hi : i < n) (g : ℕ → ℕ) :
    treeFlip i (treeTab n g) = treeTab n fun s ↦ g (s ^^^ 2 ^ i) := by
  induction n generalizing i g with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have h0 : ∀ s : ℕ, 2 * s ^^^ 2 ^ 0 = 2 * s + 1 := fun s ↦ by
        simp
      have h1 : ∀ s : ℕ, (2 * s + 1) ^^^ 2 ^ 0 = 2 * s := fun s ↦ by
        simpa using two_mul_add_toNat_xor true true s 0
      simp only [treeTab, treeFlip, h0, h1]
    | succ i =>
      have h0 : ∀ s : ℕ, 2 * s ^^^ 2 ^ (i + 1) = 2 * (s ^^^ 2 ^ i) := fun s ↦ by
        simpa [pow_succ, mul_comm] using two_mul_add_toNat_xor false false s (2 ^ i)
      have h1 : ∀ s : ℕ, (2 * s + 1) ^^^ 2 ^ (i + 1) = 2 * (s ^^^ 2 ^ i) + 1 := fun s ↦ by
        simpa [pow_succ, mul_comm] using two_mul_add_toNat_xor true false s (2 ^ i)
      simp only [treeTab, treeFlip, ih (by omega : i < n), h0, h1]

/-- Counting the set bits below `n + 1` of twice a number plus a bit. -/
theorem card_filter_testBit_two_mul_add (n s : ℕ) (b : Bool) :
    ((Finset.range (n + 1)).filter fun i ↦ (2 * s + b.toNat).testBit i).card =
      ((Finset.range n).filter fun i ↦ s.testBit i).card + b.toNat := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', ← Nat.bit_val]
  simp only [Nat.testBit_bit_succ, Nat.testBit_bit_zero]
  cases b <;> rfl

/-- Multiplying the entry at `s` by `B` to the number of set bits of `s`. -/
theorem treeMulPop_treeTab (B n : ℕ) (g : ℕ → ℕ) :
    treeMulPop B (treeTab n g) =
      treeTab n fun s ↦ B ^ ((Finset.range n).filter fun i ↦ s.testBit i).card * g s := by
  induction n generalizing g with
  | zero => simp [treeTab, treeMulPop]
  | succ n ih =>
    have h0 := fun s ↦ card_filter_testBit_two_mul_add n s false
    have h1 := fun s ↦ card_filter_testBit_two_mul_add n s true
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h0 h1
    simp only [treeTab, treeMulPop, ih, treeSmul_treeTab, h0, h1, pow_succ]
    congr 2
    funext s
    ring

/-- Adding a bond joining sites `i` and `i'`. -/
theorem treeBond_treeTab {i i' n : ℕ} (hi : i < n) (hi' : i' < n) (w : ℕ) (g : ℕ → ℕ) :
    treeBond w i i' (treeTab n g) = treeTab n fun s ↦ g s + w * g (s ^^^ 2 ^ i ^^^ 2 ^ i') := by
  rw [treeBond, treeFlip_treeTab hi', treeFlip_treeTab hi, treeSmul_treeTab, treeAdd_treeTab]

end Ising3D
