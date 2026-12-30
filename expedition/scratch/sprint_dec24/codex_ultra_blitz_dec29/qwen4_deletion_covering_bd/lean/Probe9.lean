import Init

def decode {k : Nat} (n : Nat) : Fin k → Bool :=
  fun i => Nat.testBit n i.val

def encode {k : Nat} (f : Fin k → Bool) : Nat :=
  match k with
  | 0 => 0
  | k+1 => 
    (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 
    2 * encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem mod_two_add_two_mul (b m : Nat) (hb : b < 2) : (b + 2 * m) % 2 = b := by
  rw [Nat.add_mod]
  have h2m : (2 * m) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h2 : 2 % 2 = 0 := by decide
    rw [h2]
    simp
  rw [h2m, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))]
  rw [Nat.mod_eq_of_lt hb]

theorem div_two_add_two_mul (b m : Nat) (hb : b < 2) : (b + 2 * m) / 2 = m := by
  have hmod : (b + 2 * m) % 2 = b := mod_two_add_two_mul b m hb
  have hdivmod := Nat.div_add_mod (b + 2 * m) 2
  rw [hmod] at hdivmod
  have hcancel : 2 * ((b + 2 * m) / 2) = 2 * m := by
    apply Nat.add_right_cancel (m := b)
    rw [Nat.add_comm (2*m) b]
    exact hdivmod
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcancel

theorem testBit_add_two_mul_zero (b m : Nat) (hb : b < 2) : Nat.testBit (b + 2 * m) 0 = decide (b = 1) := by
  rw [Nat.testBit_zero, mod_two_add_two_mul b m hb]

theorem testBit_add_two_mul_succ (b m j : Nat) (hb : b < 2) : Nat.testBit (b + 2 * m) (j+1) = Nat.testBit m j := by
  rw [Nat.testBit_succ, div_two_add_two_mul b m hb]

theorem decode_encode {k : Nat} (f : Fin k → Bool) : decode (encode f) = f := by
  induction k with
  | zero =>
      funext i; exact Fin.elim0 i
  | succ k ih =>
      funext i
      unfold decode
      rw [encode]
      let b := (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0)
      let m := encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
      have hb_lt : b < 2 := by
        unfold b; split <;> decide
      by_cases hi : i.val = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (by simpa using hi)
        subst hi_eq
        rw [testBit_add_two_mul_zero b m hb_lt]
        unfold b
        split
        · rename_i h
          rw [h]
          rfl
        · rename_i h
          rw [Bool.not_eq_true] at h
          rw [h]
          rfl
      · cases Nat.exists_eq_succ_of_ne_zero hi with
        | intro j hj =>
          have hj' : i.val = j + 1 := by simpa [Nat.succ_eq_add_one] using hj
          rw [hj']
          rw [testBit_add_two_mul_succ b m j hb_lt]
          unfold m
          have hj_lt : j < k := by
            have := i.isLt
            rw [hj'] at this
            exact Nat.lt_of_succ_lt_succ this
          have ih' := ih (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
          unfold decode at ih'
          have hpoint := congrFun ih' ⟨j, hj_lt⟩
          -- hpoint : Nat.testBit (encode ...) j = f ⟨j+1, Nat.add_lt_add_right hj_lt 1⟩
          -- goal : Nat.testBit (encode ...) j = f i
          have hfin : (⟨j + 1, Nat.add_lt_add_right hj_lt 1⟩ : Fin (k+1)) = i :=
            Fin.ext hj'.symm
          rw [← hfin]
          exact hpoint
