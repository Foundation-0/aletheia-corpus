import Init

abbrev CyclicWord (p : Nat) := Fin p → Bool

def window {p : Nat} (w : CyclicWord p) (a : Fin p) (k : Nat) : Fin (k+1) → Bool :=
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  fun i => w ⟨(a.val + i.val) % p, Nat.mod_lt _ hp⟩

def delAt {k : Nat} (x : Fin (k+1) → Bool) (d : Fin (k+1)) : Fin k → Bool :=
  fun i =>
    if h : i.val < d.val then
      x ⟨i.val, Nat.lt_trans h d.isLt⟩
    else
      x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩

def CoversByDeletion (k : Nat) {p : Nat} (w : CyclicWord p) : Prop :=
  ∀ y : Fin k → Bool, ∃ (a : Fin p) (d : Fin (k+1)), delAt (window w a k) d = y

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
        · rename_i h; rw [h]; rfl
        · rename_i h; rw [Bool.not_eq_true] at h; rw [h]; rfl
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
          have hfin : (⟨j + 1, Nat.add_lt_add_right hj_lt 1⟩ : Fin (k+1)) = i :=
            Fin.ext hj'.symm
          rw [← hfin]
          exact hpoint

theorem encode_lt {k : Nat} (f : Fin k → Bool) : encode f < 2 ^ k := by
  induction k with
  | zero =>
      unfold encode; decide
  | succ k ih =>
      rw [encode, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      have hb : (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) < 2 := by split <;> decide
      have hm : encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) < 2 ^ k :=
        ih (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
      calc
        (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
            ≤ 1 + 2 * encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) :=
          Nat.add_le_add_right (Nat.le_of_lt_succ hb) _
        _ < 2 + 2 * encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) :=
          Nat.add_lt_add_right (by decide : 1 < 2) _
        _ = 2 * (1 + encode (fun (i : Fin k) => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)) := by
          rw [Nat.mul_add 2 1 _, Nat.mul_one]
        _ ≤ 2 * (2 ^ k) :=
          Nat.mul_le_mul_left 2 (by
            simpa [Nat.succ_eq_add_one, Nat.add_comm] using Nat.succ_le_of_lt hm)

instance decEqFinFun (k : Nat) : DecidableEq (Fin k → Bool) :=
  fun f g =>
    if h : ∀ i : Fin k, f i = g i then
      isTrue (funext h)
    else
      isFalse (fun heq => h (fun i => congrFun heq i))

instance decidableCovers (k : Nat) {p : Nat} (w : CyclicWord p) : Decidable (CoversByDeletion k w) :=
  let innerDec : Decidable (∀ j : Fin (2^k), ∃ (a : Fin p) (d : Fin (k+1)),
      delAt (window w a k) d = decode j.val) := inferInstance
  match innerDec with
  | isTrue h =>
      isTrue (fun y =>
        let j : Fin (2^k) := ⟨encode y, encode_lt y⟩
        match h j with
        | ⟨a, d, heq⟩ =>
          have hdecode : decode j.val = y := by
            simpa using decode_encode y
          ⟨a, d, heq.trans hdecode⟩)
  | isFalse h =>
      isFalse (fun hcover =>
        h (fun j =>
          match hcover (decode j.val) with
          | ⟨a, d, heq⟩ => ⟨a, d, heq⟩))

-- Word from bitmask
def wordFromMask {p : Nat} (mask : Nat) : CyclicWord p :=
  fun i => Nat.testBit mask i.val

-- Witness words
def w2 : CyclicWord 2 := wordFromMask 2
def w3 : CyclicWord 2 := wordFromMask 2
def w4 : CyclicWord 6 := wordFromMask 52
def w5 : CyclicWord 10 := wordFromMask 728
def w6 : CyclicWord 16 := wordFromMask 39848
def w7 : CyclicWord 24 := wordFromMask 14591624
def w8 : CyclicWord 44 := wordFromMask 7003649990166

set_option maxHeartbeats 2000000

-- Time each decide
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  pure ()

theorem cover_n2 : CoversByDeletion 1 w2 := by decide
theorem cover_n3 : CoversByDeletion 2 w3 := by decide
theorem cover_n4 : CoversByDeletion 3 w4 := by decide
theorem cover_n5 : CoversByDeletion 4 w5 := by decide
theorem cover_n6 : CoversByDeletion 5 w6 := by decide
