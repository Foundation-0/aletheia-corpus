import Init

def decode {k : Nat} (n : Nat) : Fin k → Bool :=
  fun i => Nat.testBit n i.val

def encode {k : Nat} (f : Fin k → Bool) : Nat :=
  match k with
  | 0 => 0
  | k+1 => 
    (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 
    2 * encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

-- Helper: (b + 2*m) % 2 = b % 2
lemma add_two_mul_mod_two (b m : Nat) : (b + 2 * m) % 2 = b % 2 := by
  rw [Nat.add_mod]
  have h : (2 * m) % 2 = 0 := by
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (by decide : 0 < 2)]
    -- wait, (2*m) % 2 = 0 because 2*m = 2*m, and 2*m % 2 = 0
    sorry
  sorry

-- Helper: if b < 2 then (b + 2*m) / 2 = m
lemma add_two_mul_div_two (b m : Nat) (hb : b < 2) : (b + 2 * m) / 2 = m := by
  sorry

-- Helper: testBit (b + 2*m) 0 = decide (b = 1) when b < 2
lemma testBit_add_two_mul_zero (b m : Nat) (hb : b < 2) : Nat.testBit (b + 2 * m) 0 = decide (b = 1) := by
  rw [Nat.testBit_zero]
  rw [add_two_mul_mod_two b m]
  rw [Nat.mod_eq_of_lt hb]
  rfl

-- Helper: testBit (b + 2*m) (j+1) = testBit m j when b < 2
lemma testBit_add_two_mul_succ (b m j : Nat) (hb : b < 2) : Nat.testBit (b + 2 * m) (j+1) = Nat.testBit m j := by
  rw [Nat.testBit_succ]
  rw [add_two_mul_div_two b m hb]

theorem decode_encode {k : Nat} (f : Fin k → Bool) : decode (encode f) = f := by
  induction k with
  | zero =>
      funext i; exact Fin.elim0 i
  | succ k ih =>
      funext i
      unfold decode
      rw [encode]
      -- goal: Nat.testBit ((if f ⟨0, _⟩ then 1 else 0) + 2 * encode (fun i => f ⟨i.val+1, _⟩)) i.val = f i
      by_cases hi : i.val = 0
      · -- i.val = 0
        subst hi
        rw [testBit_add_two_mul_zero (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) _ (by
          split <;> decide)]
        -- goal: decide ((if f ⟨0, _⟩ then 1 else 0) = 1) = f i
        -- But i.val = 0, so i = ⟨0, ...⟩
        have hi' : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (by simp)
        subst hi'
        split <;> rfl
      · -- i.val > 0, so i.val = j+1 for some j
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
        -- get j such that i.val = j+1
        let j := i.val - 1
        have hj : i.val = j + 1 := by
          rw [Nat.sub_add_cancel hpos]
        -- Actually, use Nat.exists_eq_succ_of_ne_zero
        sorry
