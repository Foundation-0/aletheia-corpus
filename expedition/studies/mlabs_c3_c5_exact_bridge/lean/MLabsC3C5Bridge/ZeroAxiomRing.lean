/-
  MLabsC3C5Bridge/ZeroAxiomRing.lean

  Strictly 0-axiom (`[]`: zero `Classical.choice`, zero `propext`, zero `Quot.sound`,
  zero `sorryAx`) constructive arithmetic foundation over `Nat`, Grothendieck integers `Z`,
  Gaussian integers `GZ`, and cross-multiplied rationals `Q`.
  Pure-`Init` Lean 4.36.0 (`packages = []`).
-/

namespace MLabsC3C5Bridge

/-! ## 1. Strictly Zero-Axiom `Nat` Arithmetic & Order Lemmas -/

theorem nat_add_zero (a : Nat) : a + 0 = a := rfl

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_add_assoc : ∀ a b c : Nat, a + b + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => Eq.symm (nat_zero_add a)
  | a, b + 1 => Eq.trans (congrArg Nat.succ (nat_add_comm a b)) (Eq.symm (nat_succ_add b a))

theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← nat_add_assoc, nat_add_comm a b, nat_add_assoc]

theorem nat_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [nat_add_assoc, nat_add_comm b c, ← nat_add_assoc]

theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nat_add_assoc, nat_add_left_comm b c d, ← nat_add_assoc]

theorem nat_add4_cross (a b c d : Nat) : (a + b) + (c + d) = (a + d) + (c + b) := by
  rw [nat_add_comm c d, nat_add4_swap a b d c, nat_add_comm b c]

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => nat_zero_mul a

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_one_mul : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul a)

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    rw [nat_add_right_comm (a * b) b a]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => Eq.symm (nat_zero_mul a)
  | a, b + 1 => by
    rw [nat_mul_succ, nat_mul_comm a b, ← nat_succ_mul]

theorem nat_mul_add : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, nat_mul_comm a b, nat_mul_assoc]

theorem nat_succ_inj {a b : Nat} (h : a + 1 = b + 1) : a = b :=
  Nat.succ.inj h

theorem nat_eq_of_add_eq_add_right {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0, h => h
  | _ + 1, h => nat_eq_of_add_eq_add_right (nat_succ_inj h)

theorem nat_eq_of_add_eq_add_left {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_eq_of_add_eq_add_right h

theorem nat_le_refl (a : Nat) : a ≤ a := Nat.le.refl

theorem nat_le_step {a b : Nat} (h : a ≤ b) : a ≤ b + 1 := Nat.le.step h

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

theorem nat_zero_le : ∀ a : Nat, 0 ≤ a
  | 0 => Nat.le.refl
  | a + 1 => Nat.le.step (nat_zero_le a)

theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  Nat.le_of_succ_le_succ h

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => nat_succ_le_succ (nat_add_le_add_right h c)

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_le_of_add_le_add_right {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | _ + 1, h => nat_le_of_add_le_add_right (nat_le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_le_add_right (a b : Nat) : a ≤ a + b :=
  nat_add_le_add_left (nat_zero_le b) a

theorem nat_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [nat_add_comm]
  exact nat_le_add_right a b

theorem nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

theorem nat_not_succ_le_zero : ∀ {a : Nat}, ¬ (a + 1 ≤ 0) := by
  intro a h
  cases h

theorem nat_not_succ_le_self : ∀ a : Nat, ¬ (a + 1 ≤ a)
  | 0, h => nat_not_succ_le_zero h
  | a + 1, h => nat_not_succ_le_self a (nat_le_of_succ_le_succ h)

theorem nat_not_le_of_lt {a b : Nat} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => nat_not_succ_le_self a (nat_le_trans h hba)

theorem nat_lt_irrefl (a : Nat) : ¬ (a < a) := nat_not_succ_le_self a

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (nat_succ_le_succ h1) h2

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  change (a + c) + 1 ≤ b + c
  rw [← nat_succ_add]
  exact nat_add_le_add_right h c

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_lt_add_right h c

theorem nat_add_lt_add_of_le_of_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  nat_lt_of_le_of_lt (nat_add_le_add_right h1 c) (nat_add_lt_add_left h2 b)

theorem nat_add_lt_add_of_lt_of_le {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  nat_lt_of_lt_of_le (nat_add_lt_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.le.refl
  | c + 1 => nat_add_le_add (nat_mul_le_mul_right h c) h

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  cases c with
  | zero => exact False.elim (nat_lt_irrefl 0 hc)
  | succ k =>
    rw [nat_succ_mul, nat_succ_mul]
    exact nat_add_lt_add_of_le_of_lt (nat_mul_le_mul_left (nat_le_of_succ_le_succ (nat_le_step h)) k) h

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]
  exact nat_mul_lt_mul_of_pos_left h hc

theorem nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, b => Or.inl (nat_zero_le b)
  | a + 1, 0 => Or.inr (nat_zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_le_total a b with
    | Or.inl h => Or.inl (nat_succ_le_succ h)
    | Or.inr h => Or.inr (nat_succ_le_succ h)

theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (nat_zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl h => Or.inl (nat_succ_le_succ h)
    | Or.inr h => Or.inr (nat_succ_le_succ h)

theorem nat_le_of_mul_le_mul_left {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  match nat_lt_or_ge b a with
  | Or.inr hab => hab
  | Or.inl hba => False.elim (nat_not_le_of_lt (nat_mul_lt_mul_of_pos_left hba hc) h)

theorem nat_eq_of_mul_eq_mul_left {a b c : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  nat_le_antisymm
    (nat_le_of_mul_le_mul_left hc (h ▸ Nat.le.refl))
    (nat_le_of_mul_le_mul_left hc (Eq.symm h ▸ Nat.le.refl))

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem nat_pow_zero (a : Nat) : a ^ 0 = 1 := rfl
theorem nat_pow_succ (a n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => Eq.symm (nat_mul_one (a ^ m))
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [nat_pow_add a m n, nat_mul_assoc]

theorem nat_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    change a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [nat_pow_add, nat_pow_mul a m n]

theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => Nat.le.refl
  | n + 1 => by
    rw [nat_pow_succ]
    exact nat_mul_le_mul (nat_pow_pos ha n) ha

theorem nat_pow_le_pow_left {a b : Nat} (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_le_pow_left hab n) hab

theorem nat_pow_lt_pow_left {a b : Nat} (hab : a < b) : ∀ n : Nat, 0 < n → a ^ n < b ^ n
  | 0, h => False.elim (nat_lt_irrefl 0 h)
  | 1, _ => by
    change 1 * a < 1 * b
    rw [nat_one_mul, nat_one_mul]
    exact hab
  | n + 2, _ => by
    have ih := nat_pow_lt_pow_left hab (n + 1) (Nat.zero_lt_succ n)
    have hb : 0 < b := nat_lt_of_le_of_lt (nat_zero_le a) hab
    have h1 : a ^ (n + 1) * a ≤ a ^ (n + 1) * b :=
      nat_mul_le_mul_left (nat_le_of_succ_le_succ (nat_le_step hab)) (a ^ (n + 1))
    have h2 : a ^ (n + 1) * b < b ^ (n + 1) * b :=
      nat_mul_lt_mul_of_pos_right ih hb
    exact nat_lt_of_le_of_lt h1 h2

theorem nat_two_mul (a : Nat) : 2 * a = a + a := by
  change (1 + 1) * a = a + a
  rw [nat_add_mul, nat_one_mul]

theorem nat_beq_refl : ∀ m : Nat, Nat.beq m m = true
  | 0 => rfl
  | m + 1 => nat_beq_refl m

theorem bool_true_ne_false (h : true = false) : False :=
  Eq.subst (motive := fun b => Bool.casesOn b False True) h True.intro

theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq =>
    have h1 : Nat.beq b b = false := Eq.subst (motive := fun x => Nat.beq x b = false) heq h
    bool_true_ne_false (Eq.trans (Eq.symm (nat_beq_refl b)) h1)

/-! ## 2. Strictly Zero-Axiom Constructive Integer Ring `Z` (Grothendieck Pairs) -/

/-- Exact constructive signed integer `p - n` (no quotient axiom, no `propext`). -/
structure Z where
  p : Nat
  n : Nat

def zZero : Z := ⟨0, 0⟩
def zOne  : Z := ⟨1, 0⟩
def zOfNat (k : Nat) : Z := ⟨k, 0⟩
def zNegNat (k : Nat) : Z := ⟨0, k⟩
def zNeg (a : Z) : Z := ⟨a.n, a.p⟩
def zAdd (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def zSub (a b : Z) : Z := zAdd a (zNeg b)
def zMul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def zSq  (a : Z) : Z := zMul a a

/-- Exact integer equality `a.p + b.n = b.p + a.n` (lives in `Nat` equality: 0 axioms). -/
def zEq (a b : Z) : Prop := a.p + b.n = b.p + a.n

/-- Exact integer order `a ≤ b` (`a.p + b.n ≤ b.p + a.n`). -/
def zLe (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n

/-- Exact strict integer order `a < b` (`a.p + b.n < b.p + a.n`). -/
def zLt (a b : Z) : Prop := a.p + b.n < b.p + a.n

def zNonneg (a : Z) : Prop := zLe zZero a
def zPos    (a : Z) : Prop := zLt zZero a

theorem zEq_refl (a : Z) : zEq a a := rfl

theorem zEq_symm {a b : Z} (h : zEq a b) : zEq b a := Eq.symm h

theorem zEq_trans {a b c : Z} (h1 : zEq a b) (h2 : zEq b c) : zEq a c := by
  unfold zEq at h1 h2 ⊢
  apply nat_eq_of_add_eq_add_right (c := b.p + b.n)
  rw [nat_add4_cross a.p c.n b.p b.n]
  rw [nat_add4_swap c.p a.n b.p b.n]
  rw [nat_add_comm c.p b.p, nat_add_comm a.n b.n]
  rw [nat_add4_cross b.p c.p b.n a.n]
  rw [nat_add_comm b.n c.p]
  rw [h1, h2]

theorem zLe_refl (a : Z) : zLe a a := Nat.le.refl

theorem zLe_of_zEq {a b : Z} (h : zEq a b) : zLe a b := by
  unfold zLe
  unfold zEq at h
  rw [h]
  exact Nat.le.refl

theorem zLe_trans {a b c : Z} (h1 : zLe a b) (h2 : zLe b c) : zLe a c := by
  unfold zLe at h1 h2 ⊢
  apply nat_le_of_add_le_add_right (c := b.p + b.n)
  rw [nat_add4_cross a.p c.n b.p b.n]
  rw [nat_add4_swap c.p a.n b.p b.n]
  rw [nat_add_comm c.p b.p, nat_add_comm a.n b.n]
  rw [nat_add4_cross b.p c.p b.n a.n]
  rw [nat_add_comm b.n c.p]
  exact nat_add_le_add h1 h2

theorem zLt_of_zEq_left {a a' b : Z} (he : zEq a a') (hlt : zLt a b) : zLt a' b := by
  unfold zEq at he
  unfold zLt at hlt ⊢
  have h1 : (a'.p + b.n) + (a.p + a.n) < (b.p + a'.n) + (a.p + a.n) := by
    rw [nat_add4_cross a'.p b.n a.p a.n]
    rw [nat_add4_swap b.p a'.n a.p a.n]
    rw [nat_add_comm b.p a.p, nat_add_comm a'.n a.n]
    rw [nat_add4_cross a.p b.p a.n a'.n]
    rw [nat_add_comm a.n b.p, nat_add_comm a.p a'.n]
    rw [nat_add_comm a'.n a.p, ← he]
    exact nat_add_lt_add_left hlt (a.p + a'.n)
  change (a'.p + b.n) + 1 ≤ b.p + a'.n
  apply nat_le_of_add_le_add_right (c := a.p + a.n)
  rw [nat_add_right_comm (a'.p + b.n) 1 (a.p + a.n)]
  exact h1

theorem zLt_of_zEq_right {a b b' : Z} (he : zEq b b') (hlt : zLt a b) : zLt a b' := by
  unfold zEq at he
  unfold zLt at hlt ⊢
  have h1 : (a.p + b'.n) + (b.p + b.n) < (b'.p + a.n) + (b.p + b.n) := by
    rw [nat_add4_cross a.p b'.n b.p b.n]
    rw [nat_add4_swap b'.p a.n b.p b.n]
    rw [nat_add_comm b'.p b.p, nat_add_comm a.n b.n]
    rw [nat_add4_cross b.p b'.p b.n a.n]
    rw [nat_add_comm b.n b'.p, ← he]
    exact nat_add_lt_add_right hlt (b.p + b'.n)
  change (a.p + b'.n) + 1 ≤ b'.p + a.n
  apply nat_le_of_add_le_add_right (c := b.p + b.n)
  rw [nat_add_right_comm (a.p + b'.n) 1 (b.p + b.n)]
  exact h1

theorem zLe_of_zEq_left {a a' b : Z} (he : zEq a a') (hle : zLe a b) : zLe a' b :=
  zLe_trans (zLe_of_zEq (zEq_symm he)) hle

theorem zLe_of_zEq_right {a b b' : Z} (he : zEq b b') (hle : zLe a b) : zLe a b' :=
  zLe_trans hle (zLe_of_zEq he)

theorem zNot_lt_and_le {a b : Z} (hlt : zLt a b) (hle : zLe b a) : False :=
  nat_not_le_of_lt hlt hle

theorem zLe_of_lt {a b : Z} (hlt : zLt a b) : zLe a b :=
  nat_le_of_succ_le_succ (nat_le_step hlt)

theorem zLt_of_lt_of_le {a b c : Z} (h1 : zLt a b) (h2 : zLe b c) : zLt a c := by
  unfold zLt at h1 ⊢
  unfold zLe at h2
  have hsum : (a.p + c.n) + (b.p + b.n) < (c.p + a.n) + (b.p + b.n) := by
    rw [nat_add4_cross a.p c.n b.p b.n]
    rw [nat_add4_swap c.p a.n b.p b.n]
    rw [nat_add_comm c.p b.p, nat_add_comm a.n b.n]
    rw [nat_add4_cross b.p c.p b.n a.n]
    rw [nat_add_comm b.n c.p]
    exact nat_add_lt_add_of_lt_of_le h1 h2
  change (a.p + c.n) + 1 ≤ c.p + a.n
  apply nat_le_of_add_le_add_right (c := b.p + b.n)
  rw [nat_add_right_comm (a.p + c.n) 1 (b.p + b.n)]
  exact hsum

theorem zLt_of_le_of_lt {a b c : Z} (h1 : zLe a b) (h2 : zLt b c) : zLt a c := by
  unfold zLe at h1
  unfold zLt at h2 ⊢
  have hsum : (a.p + c.n) + (b.p + b.n) < (c.p + a.n) + (b.p + b.n) := by
    rw [nat_add4_cross a.p c.n b.p b.n]
    rw [nat_add4_swap c.p a.n b.p b.n]
    rw [nat_add_comm c.p b.p, nat_add_comm a.n b.n]
    rw [nat_add4_cross b.p c.p b.n a.n]
    rw [nat_add_comm b.n c.p]
    exact nat_add_lt_add_of_le_of_lt h1 h2
  change (a.p + c.n) + 1 ≤ c.p + a.n
  apply nat_le_of_add_le_add_right (c := b.p + b.n)
  rw [nat_add_right_comm (a.p + c.n) 1 (b.p + b.n)]
  exact hsum

theorem zAdd_comm (a b : Z) : zEq (zAdd a b) (zAdd b a) := by
  unfold zEq zAdd
  rw [nat_add_comm a.p b.p, nat_add_comm b.n a.n]

theorem zAdd_assoc (a b c : Z) : zEq (zAdd (zAdd a b) c) (zAdd a (zAdd b c)) := by
  unfold zEq zAdd
  rw [nat_add_assoc a.p b.p c.p, nat_add_assoc a.n b.n c.n]

theorem zAdd_zero (a : Z) : zEq (zAdd a zZero) a := by
  unfold zEq zAdd zZero
  rw [nat_add_zero, nat_add_zero]

theorem zZero_add (a : Z) : zEq (zAdd zZero a) a := by
  unfold zEq zAdd zZero
  rw [nat_zero_add, nat_zero_add]

theorem zAdd_neg_self (a : Z) : zEq (zAdd a (zNeg a)) zZero := by
  unfold zEq zAdd zNeg zZero
  rw [nat_add_zero, nat_zero_add, nat_add_comm]

theorem zAdd_congr {a a' b b' : Z} (ha : zEq a a') (hb : zEq b b') :
    zEq (zAdd a b) (zAdd a' b') := by
  unfold zEq at ha hb
  unfold zEq zAdd
  rw [nat_add4_swap a.p b.p a'.n b'.n, nat_add4_swap a'.p b'.p a.n b.n, ha, hb]

theorem zNeg_congr {a a' : Z} (ha : zEq a a') : zEq (zNeg a) (zNeg a') := by
  unfold zEq at ha
  unfold zEq zNeg
  rw [nat_add_comm a.n a'.p, nat_add_comm a'.n a.p]
  exact Eq.symm ha

theorem zSub_congr {a a' b b' : Z} (ha : zEq a a') (hb : zEq b b') :
    zEq (zSub a b) (zSub a' b') :=
  zAdd_congr ha (zNeg_congr hb)

theorem zLe_add {a b c d : Z} (h1 : zLe a b) (h2 : zLe c d) :
    zLe (zAdd a c) (zAdd b d) := by
  unfold zLe at h1 h2
  unfold zLe zAdd
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact nat_add_le_add h1 h2

theorem zMul_comm (a b : Z) : zEq (zMul a b) (zMul b a) := by
  unfold zEq zMul
  rw [nat_mul_comm a.p b.p, nat_mul_comm a.n b.n, nat_mul_comm b.p a.n, nat_mul_comm b.n a.p]
  rw [nat_add_comm (a.n * b.p) (a.p * b.n)]

theorem zMul_zero (a : Z) : zEq (zMul a zZero) zZero := by
  unfold zEq zMul zZero
  rw [nat_mul_zero, nat_mul_zero, nat_add_zero]

theorem zZero_mul (a : Z) : zEq (zMul zZero a) zZero :=
  zEq_trans (zMul_comm zZero a) (zMul_zero a)

theorem zMul_one (a : Z) : zEq (zMul a zOne) a := by
  unfold zEq zMul zOne
  rw [nat_mul_one, nat_mul_zero, nat_mul_zero, nat_mul_one, nat_add_zero, nat_zero_add]

theorem zOne_mul (a : Z) : zEq (zMul zOne a) a :=
  zEq_trans (zMul_comm zOne a) (zMul_one a)

theorem zMul_add (a b c : Z) : zEq (zMul a (zAdd b c)) (zAdd (zMul a b) (zMul a c)) := by
  unfold zEq zMul zAdd
  rw [nat_mul_add a.p b.p c.p, nat_mul_add a.n b.n c.n,
      nat_mul_add a.p b.n c.n, nat_mul_add a.n b.p c.p]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem zAdd_mul (a b c : Z) : zEq (zMul (zAdd a b) c) (zAdd (zMul a c) (zMul b c)) :=
  zEq_trans (zMul_comm (zAdd a b) c)
    (zEq_trans (zMul_add c a b) (zAdd_congr (zMul_comm c a) (zMul_comm c b)))

theorem zMul_neg (a b : Z) : zEq (zMul a (zNeg b)) (zNeg (zMul a b)) := by
  unfold zEq zMul zNeg
  rw [nat_add_comm (a.p * b.n) (a.n * b.p), nat_add_comm (a.p * b.p) (a.n * b.n)]

theorem zNeg_mul (a b : Z) : zEq (zMul (zNeg a) b) (zNeg (zMul a b)) :=
  zEq_trans (zMul_comm (zNeg a) b) (zEq_trans (zMul_neg b a) (zNeg_congr (zMul_comm b a)))

theorem zNeg_neg (a : Z) : zEq (zNeg (zNeg a)) a := rfl

theorem zMul_congr_left {a a' : Z} (ha : zEq a a') (b : Z) : zEq (zMul a b) (zMul a' b) := by
  unfold zEq at ha
  unfold zEq zMul
  have hbp : a.p * b.p + a'.n * b.p = a'.p * b.p + a.n * b.p := by
    rw [← nat_add_mul, ← nat_add_mul, ha]
  have hbn : a'.p * b.n + a.n * b.n = a.p * b.n + a'.n * b.n := by
    rw [← nat_add_mul, ← nat_add_mul, Eq.symm ha]
  rw [nat_add4_cross (a.p * b.p) (a.n * b.n) (a'.p * b.n) (a'.n * b.p)]
  rw [nat_add4_cross (a'.p * b.p) (a'.n * b.n) (a.p * b.n) (a.n * b.p)]
  rw [hbp, hbn]

theorem zMul_congr {a a' b b' : Z} (ha : zEq a a') (hb : zEq b b') :
    zEq (zMul a b) (zMul a' b') :=
  zEq_trans (zMul_congr_left ha b)
    (zEq_trans (zMul_comm a' b) (zEq_trans (zMul_congr_left hb a') (zMul_comm b' a')))

theorem zMul_assoc (a b c : Z) : zEq (zMul (zMul a b) c) (zMul a (zMul b c)) := by
  unfold zEq zMul
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  rw [nat_mul_assoc a.p b.p c.p, nat_mul_assoc a.n b.n c.p,
      nat_mul_assoc a.p b.n c.n, nat_mul_assoc a.n b.p c.n,
      nat_mul_assoc a.p b.p c.n, nat_mul_assoc a.n b.n c.n,
      nat_mul_assoc a.p b.n c.p, nat_mul_assoc a.n b.p c.p]
  rw [nat_add4_swap (a.p * (b.p * c.p)) (a.n * (b.n * c.p)) (a.p * (b.n * c.n)) (a.n * (b.p * c.n))]
  rw [nat_add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  rw [nat_add4_swap (a.p * (b.p * c.n)) (a.n * (b.n * c.n)) (a.p * (b.n * c.p)) (a.n * (b.p * c.p))]
  rw [nat_add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]

theorem zNonneg_iff (a : Z) : zNonneg a ↔ a.n ≤ a.p := by
  unfold zNonneg zLe zZero
  rw [nat_zero_add, nat_add_zero]

theorem zPos_iff (a : Z) : zPos a ↔ a.n < a.p := by
  unfold zPos zLt zZero
  rw [nat_zero_add, nat_add_zero]

theorem zMul_nonneg {a b : Z} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zMul a b) := by
  have ha' : a.n ≤ a.p := (zNonneg_iff a).mp ha
  have hb' : b.n ≤ b.p := (zNonneg_iff b).mp hb
  rcases nat_exists_add_of_le ha' with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb' with ⟨kb, hkb⟩
  apply (zNonneg_iff (zMul a b)).mpr
  change a.p * b.n + a.n * b.p ≤ a.p * b.p + a.n * b.n
  rw [hka, hkb]
  rw [nat_add_mul a.n ka b.n, nat_mul_add a.n b.n kb]
  rw [nat_add_mul a.n ka (b.n + kb), nat_mul_add a.n b.n kb, nat_mul_add ka b.n kb]
  have hl : (a.n * b.n + ka * b.n) + (a.n * b.n + a.n * kb) =
            (a.n * b.n + a.n * kb + (ka * b.n + 0)) + a.n * b.n := by
    rw [nat_add_zero, nat_add4_cross (a.n * b.n) (ka * b.n) (a.n * b.n) (a.n * kb)]
    rw [nat_add_comm (a.n * b.n) (ka * b.n)]
    rw [← nat_add_assoc (a.n * b.n + a.n * kb) (ka * b.n) (a.n * b.n)]
  rw [hl]
  exact nat_add_le_add_right
    (nat_add_le_add_left (nat_add_le_add_left (nat_zero_le (ka * kb)) (ka * b.n)) (a.n * b.n + a.n * kb))
    (a.n * b.n)

theorem zSq_nonneg (a : Z) : zNonneg (zSq a) := by
  match nat_le_total a.n a.p with
  | Or.inl h =>
    have ha : zNonneg a := (zNonneg_iff a).mpr h
    exact zMul_nonneg ha ha
  | Or.inr h =>
    have hna : zNonneg (zNeg a) := (zNonneg_iff (zNeg a)).mpr h
    have hsq : zNonneg (zMul (zNeg a) (zNeg a)) := zMul_nonneg hna hna
    have heq : zEq (zMul (zNeg a) (zNeg a)) (zSq a) :=
      zEq_trans (zNeg_mul a (zNeg a)) (zEq_trans (zNeg_congr (zMul_neg a a)) (zNeg_neg (zMul a a)))
    exact zLe_of_zEq_right heq hsq

theorem zPos_mul_pos {a b : Z} (ha : zPos a) (hb : zPos b) : zPos (zMul a b) := by
  have ha' : a.n < a.p := (zPos_iff a).mp ha
  have hb' : b.n < b.p := (zPos_iff b).mp hb
  rcases nat_exists_add_of_le ha' with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb' with ⟨kb, hkb⟩
  have hka2 : a.p = a.n + (ka + 1) := Eq.trans hka (nat_succ_add a.n ka)
  have hkb2 : b.p = b.n + (kb + 1) := Eq.trans hkb (nat_succ_add b.n kb)
  apply (zPos_iff (zMul a b)).mpr
  change a.p * b.n + a.n * b.p < a.p * b.p + a.n * b.n
  rw [hka2, hkb2]
  rw [nat_add_mul a.n (ka + 1) b.n, nat_mul_add a.n b.n (kb + 1)]
  rw [nat_add_mul a.n (ka + 1) (b.n + (kb + 1)), nat_mul_add a.n b.n (kb + 1), nat_mul_add (ka + 1) b.n (kb + 1)]
  have hl : (a.n * b.n + (ka + 1) * b.n) + (a.n * b.n + a.n * (kb + 1)) =
            (a.n * b.n + a.n * (kb + 1) + ((ka + 1) * b.n + 0)) + a.n * b.n := by
    rw [nat_add4_cross (a.n * b.n) ((ka + 1) * b.n) (a.n * b.n) (a.n * (kb + 1))]
    rw [nat_add_comm (a.n * b.n) ((ka + 1) * b.n)]
    rw [← nat_add_assoc (a.n * b.n + a.n * (kb + 1)) ((ka + 1) * b.n) (a.n * b.n)]
    rfl
  rw [hl]
  have hkpos : 0 < (ka + 1) * (kb + 1) := nat_mul_le_mul (Nat.zero_lt_succ ka) (Nat.zero_lt_succ kb)
  exact nat_add_lt_add_right
    (nat_add_lt_add_left (nat_add_lt_add_left hkpos ((ka + 1) * b.n)) (a.n * b.n + a.n * (kb + 1)))
    (a.n * b.n)

theorem zSq_pos_of_ne_zero {a : Z} (hne : ¬ zEq a zZero) : zPos (zSq a) := by
  match nat_lt_or_ge a.n a.p with
  | Or.inl hlt =>
    have ha : zPos a := (zPos_iff a).mpr hlt
    exact zPos_mul_pos ha ha
  | Or.inr hge =>
    match nat_lt_or_ge a.p a.n with
    | Or.inl hlt2 =>
      have hna : zPos (zNeg a) := (zPos_iff (zNeg a)).mpr hlt2
      have hsq : zPos (zMul (zNeg a) (zNeg a)) := zPos_mul_pos hna hna
      have heq : zEq (zMul (zNeg a) (zNeg a)) (zSq a) :=
        zEq_trans (zNeg_mul a (zNeg a)) (zEq_trans (zNeg_congr (zMul_neg a a)) (zNeg_neg (zMul a a)))
      exact zLt_of_zEq_right heq hsq
    | Or.inr hge2 =>
      have heq : a.p = a.n := nat_le_antisymm hge hge2
      have hz : zEq a zZero := by
        unfold zEq zZero
        rw [nat_add_zero, nat_zero_add]
        exact heq
      exact False.elim (hne hz)

theorem zNonneg_of_pos_mul_nonneg {d x : Z} (hd : zPos d) (hdx : zNonneg (zMul d x)) : zNonneg x := by
  have hd' : d.n < d.p := (zPos_iff d).mp hd
  rcases nat_exists_add_of_le hd' with ⟨kd, hkd⟩
  have hkd2 : d.p = d.n + (kd + 1) := Eq.trans hkd (nat_succ_add d.n kd)
  have hdx' : d.p * x.n + d.n * x.p ≤ d.p * x.p + d.n * x.n := (zNonneg_iff (zMul d x)).mp hdx
  rw [hkd2, nat_add_mul d.n (kd + 1) x.n, nat_add_mul d.n (kd + 1) x.p] at hdx'
  rw [nat_add_right_comm (d.n * x.n) ((kd + 1) * x.n) (d.n * x.p)] at hdx'
  rw [nat_add_right_comm (d.n * x.p) ((kd + 1) * x.p) (d.n * x.n),
      nat_add_comm (d.n * x.p) (d.n * x.n)] at hdx'
  have hmul : (kd + 1) * x.n ≤ (kd + 1) * x.p := nat_le_of_add_le_add_left hdx'
  exact (zNonneg_iff x).mpr (nat_le_of_mul_le_mul_left (Nat.zero_lt_succ kd) hmul)

theorem zPos_mul_neg_lt_zero {d x : Z} (hd : zPos d) (hx : zLt x zZero) : zLt (zMul d x) zZero := by
  have hd' : d.n < d.p := (zPos_iff d).mp hd
  have hx' : x.p < x.n := by
    unfold zLt zZero at hx
    rw [nat_add_zero, nat_zero_add] at hx
    exact hx
  rcases nat_exists_add_of_le hd' with ⟨kd, hkd⟩
  have hkd2 : d.p = d.n + (kd + 1) := Eq.trans hkd (nat_succ_add d.n kd)
  unfold zLt zZero
  rw [nat_add_zero, nat_zero_add]
  change d.p * x.p + d.n * x.n < d.p * x.n + d.n * x.p
  rw [hkd2, nat_add_mul d.n (kd + 1) x.p, nat_add_mul d.n (kd + 1) x.n]
  rw [nat_add_right_comm (d.n * x.p) ((kd + 1) * x.p) (d.n * x.n),
      nat_add_comm (d.n * x.p) (d.n * x.n)]
  rw [nat_add_right_comm (d.n * x.n) ((kd + 1) * x.n) (d.n * x.p)]
  exact nat_add_lt_add_left (nat_mul_lt_mul_of_pos_left hx' (Nat.zero_lt_succ kd)) (d.n * x.n + d.n * x.p)

theorem zAdd_nonneg {a b : Z} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zAdd a b) := by
  have h := zLe_add ha hb
  exact zLe_of_zEq_left (zAdd_zero zZero) h

theorem zNeg_lt_zero_of_pos {a : Z} (ha : zPos a) : zLt (zNeg a) zZero := by
  have h : a.n < a.p := (zPos_iff a).mp ha
  unfold zLt zNeg zZero
  rw [nat_add_zero, nat_zero_add]
  exact h

theorem zMul_le_mul_of_nonneg_left {c a b : Z} (hc : zNonneg c) (hab : zLe a b) :
    zLe (zMul c a) (zMul c b) := by
  have hdiff : zNonneg (zSub b a) := by
    apply (zNonneg_iff (zSub b a)).mpr
    change b.n + a.p ≤ b.p + a.n
    unfold zLe at hab
    rw [nat_add_comm b.n a.p]
    exact hab
  have hm := zMul_nonneg hc hdiff
  have heq : zEq (zMul c (zSub b a)) (zSub (zMul c b) (zMul c a)) :=
    zEq_trans (zMul_add c b (zNeg a)) (zAdd_congr (zEq_refl (zMul c b)) (zMul_neg c a))
  have hm2 : zNonneg (zSub (zMul c b) (zMul c a)) := zLe_of_zEq_right heq hm
  have hm3 : (zMul c b).n + (zMul c a).p ≤ (zMul c b).p + (zMul c a).n :=
    (zNonneg_iff (zSub (zMul c b) (zMul c a))).mp hm2
  unfold zLe
  rw [nat_add_comm (zMul c a).p (zMul c b).n]
  exact hm3

/-! ## 3. Strictly Zero-Axiom Gaussian Integers `GZ` & Exact Rationals `Q` -/

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  nat_mul_le_mul ha hb

theorem zOfNat_nonneg (n : Nat) : zNonneg (zOfNat n) :=
  (zNonneg_iff (zOfNat n)).mpr (nat_zero_le n)

theorem zOfNat_pos {n : Nat} (hn : 0 < n) : zPos (zOfNat n) :=
  (zPos_iff (zOfNat n)).mpr hn

theorem zOfNat_add (a b : Nat) : zEq (zOfNat (a + b)) (zAdd (zOfNat a) (zOfNat b)) := rfl

theorem zOfNat_mul (a b : Nat) : zEq (zOfNat (a * b)) (zMul (zOfNat a) (zOfNat b)) := by
  change a * b + (a * 0 + 0 * b) = (a * b + 0 * 0) + 0
  rw [nat_mul_zero, nat_zero_mul, nat_add_zero]

theorem zLe_antisymm {a b : Z} (h1 : zLe a b) (h2 : zLe b a) : zEq a b :=
  nat_le_antisymm h1 h2

theorem zNeg_add (a b : Z) : zEq (zNeg (zAdd a b)) (zAdd (zNeg a) (zNeg b)) := rfl

theorem zAdd4_swap (a b c d : Z) :
    zEq (zAdd (zAdd a b) (zAdd c d)) (zAdd (zAdd a c) (zAdd b d)) := by
  unfold zEq zAdd
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem zMul_left_comm (a b c : Z) : zEq (zMul a (zMul b c)) (zMul b (zMul a c)) :=
  zEq_trans (zEq_symm (zMul_assoc a b c))
    (zEq_trans (zMul_congr_left (zMul_comm a b) c) (zMul_assoc b a c))

theorem zMul_right_comm (a b c : Z) : zEq (zMul (zMul a b) c) (zMul (zMul a c) b) :=
  zEq_trans (zMul_assoc a b c)
    (zEq_trans (zMul_congr (zEq_refl a) (zMul_comm b c)) (zEq_symm (zMul_assoc a c b)))

theorem zLe_of_mul_pos_right {a b d : Z} (hd : zPos d) (h : zLe (zMul a d) (zMul b d)) :
    zLe a b := by
  have hdiff : zNonneg (zSub (zMul b d) (zMul a d)) := by
    apply (zNonneg_iff (zSub (zMul b d) (zMul a d))).mpr
    change (zMul b d).n + (zMul a d).p ≤ (zMul b d).p + (zMul a d).n
    unfold zLe at h
    rw [nat_add_comm (zMul b d).n (zMul a d).p]
    exact h
  have hfac : zEq (zSub (zMul b d) (zMul a d)) (zMul d (zSub b a)) :=
    zEq_trans (zSub_congr (zMul_comm b d) (zMul_comm a d))
      (zEq_trans (zAdd_congr (zEq_refl (zMul d b)) (zEq_symm (zMul_neg d a)))
        (zEq_symm (zMul_add d b (zNeg a))))
  have hsub : zNonneg (zSub b a) :=
    zNonneg_of_pos_mul_nonneg hd (zLe_of_zEq_right hfac hdiff)
  have hsub' : b.n + a.p ≤ b.p + a.n := (zNonneg_iff (zSub b a)).mp hsub
  unfold zLe
  rw [nat_add_comm a.p b.n]
  exact hsub'

theorem zEq_of_mul_pos_right {a b d : Z} (hd : zPos d) (h : zEq (zMul a d) (zMul b d)) :
    zEq a b :=
  zLe_antisymm
    (zLe_of_mul_pos_right hd (zLe_of_zEq h))
    (zLe_of_mul_pos_right hd (zLe_of_zEq (zEq_symm h)))

theorem zMul_le_mul_of_nonneg_right {a b c : Z} (hc : zNonneg c) (hab : zLe a b) :
    zLe (zMul a c) (zMul b c) :=
  zLe_of_zEq_left (zMul_comm c a)
    (zLe_of_zEq_right (zMul_comm c b) (zMul_le_mul_of_nonneg_left hc hab))

/-- Exact Gaussian integer `re + i * im` over constructive `Z` (0 axioms). -/
structure GZ where
  re : Z
  im : Z

def gzZero : GZ := ⟨zZero, zZero⟩
def gzOne  : GZ := ⟨zOne, zZero⟩
def gzAdd (a b : GZ) : GZ := ⟨zAdd a.re b.re, zAdd a.im b.im⟩
def gzNeg (a : GZ) : GZ := ⟨zNeg a.re, zNeg a.im⟩
def gzSub (a b : GZ) : GZ := gzAdd a (gzNeg b)
def gzConj (a : GZ) : GZ := ⟨a.re, zNeg a.im⟩
def gzMul (a b : GZ) : GZ :=
  ⟨zSub (zMul a.re b.re) (zMul a.im b.im), zAdd (zMul a.re b.im) (zMul a.im b.re)⟩
def gzNormSq (a : GZ) : Z := zAdd (zSq a.re) (zSq a.im)
def gzEq (a b : GZ) : Prop := zEq a.re b.re ∧ zEq a.im b.im

theorem gzEq_refl (a : GZ) : gzEq a a := ⟨rfl, rfl⟩
theorem gzEq_symm {a b : GZ} (h : gzEq a b) : gzEq b a := ⟨zEq_symm h.1, zEq_symm h.2⟩
theorem gzEq_trans {a b c : GZ} (h1 : gzEq a b) (h2 : gzEq b c) : gzEq a c :=
  ⟨zEq_trans h1.1 h2.1, zEq_trans h1.2 h2.2⟩

theorem gzAdd_congr {a a' b b' : GZ} (ha : gzEq a a') (hb : gzEq b b') :
    gzEq (gzAdd a b) (gzAdd a' b') :=
  ⟨zAdd_congr ha.1 hb.1, zAdd_congr ha.2 hb.2⟩

theorem gzNeg_congr {a a' : GZ} (ha : gzEq a a') : gzEq (gzNeg a) (gzNeg a') :=
  ⟨zNeg_congr ha.1, zNeg_congr ha.2⟩

theorem gzSub_congr {a a' b b' : GZ} (ha : gzEq a a') (hb : gzEq b b') :
    gzEq (gzSub a b) (gzSub a' b') :=
  gzAdd_congr ha (gzNeg_congr hb)

theorem gzConj_congr {a a' : GZ} (ha : gzEq a a') : gzEq (gzConj a) (gzConj a') :=
  ⟨ha.1, zNeg_congr ha.2⟩

theorem gzMul_congr {a a' b b' : GZ} (ha : gzEq a a') (hb : gzEq b b') :
    gzEq (gzMul a b) (gzMul a' b') :=
  ⟨zSub_congr (zMul_congr ha.1 hb.1) (zMul_congr ha.2 hb.2),
   zAdd_congr (zMul_congr ha.1 hb.2) (zMul_congr ha.2 hb.1)⟩

theorem gzAdd_comm (a b : GZ) : gzEq (gzAdd a b) (gzAdd b a) :=
  ⟨zAdd_comm a.re b.re, zAdd_comm a.im b.im⟩

theorem gzAdd_assoc (a b c : GZ) : gzEq (gzAdd (gzAdd a b) c) (gzAdd a (gzAdd b c)) :=
  ⟨zAdd_assoc a.re b.re c.re, zAdd_assoc a.im b.im c.im⟩

theorem gzAdd_zero (a : GZ) : gzEq (gzAdd a gzZero) a :=
  ⟨zAdd_zero a.re, zAdd_zero a.im⟩

theorem gzZero_add (a : GZ) : gzEq (gzAdd gzZero a) a :=
  ⟨zZero_add a.re, zZero_add a.im⟩

theorem gzAdd_neg_self (a : GZ) : gzEq (gzAdd a (gzNeg a)) gzZero :=
  ⟨zAdd_neg_self a.re, zAdd_neg_self a.im⟩

theorem gzMul_comm (a b : GZ) : gzEq (gzMul a b) (gzMul b a) :=
  ⟨zSub_congr (zMul_comm a.re b.re) (zMul_comm a.im b.im),
   zEq_trans (zAdd_comm (zMul a.re b.im) (zMul a.im b.re))
     (zAdd_congr (zMul_comm a.im b.re) (zMul_comm a.re b.im))⟩

theorem gzMul_one (a : GZ) : gzEq (gzMul a gzOne) a :=
  ⟨zEq_trans (zSub_congr (zMul_one a.re) (zMul_zero a.im)) (zAdd_zero a.re),
   zEq_trans (zAdd_congr (zMul_zero a.re) (zMul_one a.im)) (zZero_add a.im)⟩

theorem gzOne_mul (a : GZ) : gzEq (gzMul gzOne a) a :=
  gzEq_trans (gzMul_comm gzOne a) (gzMul_one a)

theorem gzMul_zero (a : GZ) : gzEq (gzMul a gzZero) gzZero :=
  ⟨zEq_trans (zSub_congr (zMul_zero a.re) (zMul_zero a.im)) (zAdd_zero zZero),
   zEq_trans (zAdd_congr (zMul_zero a.re) (zMul_zero a.im)) (zAdd_zero zZero)⟩

theorem gzZero_mul (a : GZ) : gzEq (gzMul gzZero a) gzZero :=
  gzEq_trans (gzMul_comm gzZero a) (gzMul_zero a)

theorem gzMul_add (a b c : GZ) : gzEq (gzMul a (gzAdd b c)) (gzAdd (gzMul a b) (gzMul a c)) := by
  constructor
  · exact zEq_trans
      (zAdd_congr (zMul_add a.re b.re c.re)
        (zEq_trans (zNeg_congr (zMul_add a.im b.im c.im)) (zNeg_add (zMul a.im b.im) (zMul a.im c.im))))
      (zAdd4_swap (zMul a.re b.re) (zMul a.re c.re) (zNeg (zMul a.im b.im)) (zNeg (zMul a.im c.im)))
  · exact zEq_trans
      (zAdd_congr (zMul_add a.re b.im c.im) (zMul_add a.im b.re c.re))
      (zAdd4_swap (zMul a.re b.im) (zMul a.re c.im) (zMul a.im b.re) (zMul a.im c.re))

theorem gzAdd_mul (a b c : GZ) : gzEq (gzMul (gzAdd a b) c) (gzAdd (gzMul a c) (gzMul b c)) :=
  gzEq_trans (gzMul_comm (gzAdd a b) c)
    (gzEq_trans (gzMul_add c a b) (gzAdd_congr (gzMul_comm c a) (gzMul_comm c b)))

theorem gzMul_assoc (a b c : GZ) : gzEq (gzMul (gzMul a b) c) (gzMul a (gzMul b c)) := by
  constructor
  · -- ((ar*br - ai*bi)*cr - (ar*bi + ai*br)*ci) = (ar*(br*cr - bi*ci) - ai*(br*ci + bi*cr))
    have hl1 : zEq (zMul (zSub (zMul a.re b.re) (zMul a.im b.im)) c.re)
        (zAdd (zMul a.re (zMul b.re c.re)) (zNeg (zMul a.im (zMul b.im c.re)))) :=
      zEq_trans (zAdd_mul (zMul a.re b.re) (zNeg (zMul a.im b.im)) c.re)
        (zAdd_congr (zMul_assoc a.re b.re c.re)
          (zEq_trans (zNeg_mul (zMul a.im b.im) c.re) (zNeg_congr (zMul_assoc a.im b.im c.re))))
    have hl2 : zEq (zNeg (zMul (zAdd (zMul a.re b.im) (zMul a.im b.re)) c.im))
        (zAdd (zNeg (zMul a.re (zMul b.im c.im))) (zNeg (zMul a.im (zMul b.re c.im)))) :=
      zEq_trans (zNeg_congr (zAdd_mul (zMul a.re b.im) (zMul a.im b.re) c.im))
        (zEq_trans (zNeg_add _ _)
          (zAdd_congr (zNeg_congr (zMul_assoc a.re b.im c.im)) (zNeg_congr (zMul_assoc a.im b.re c.im))))
    have hr1 : zEq (zMul a.re (zSub (zMul b.re c.re) (zMul b.im c.im)))
        (zAdd (zMul a.re (zMul b.re c.re)) (zNeg (zMul a.re (zMul b.im c.im)))) :=
      zEq_trans (zMul_add a.re (zMul b.re c.re) (zNeg (zMul b.im c.im)))
        (zAdd_congr (zEq_refl _) (zMul_neg a.re (zMul b.im c.im)))
    have hr2 : zEq (zNeg (zMul a.im (zAdd (zMul b.re c.im) (zMul b.im c.re))))
        (zAdd (zNeg (zMul a.im (zMul b.im c.re))) (zNeg (zMul a.im (zMul b.re c.im)))) :=
      zEq_trans (zNeg_congr (zMul_add a.im (zMul b.re c.im) (zMul b.im c.re)))
        (zEq_trans (zNeg_add _ _) (zAdd_comm _ _))
    exact zEq_trans (zAdd_congr hl1 hl2)
      (zEq_trans (zAdd4_swap _ _ _ _) (zEq_symm (zAdd_congr hr1 hr2)))
  · -- ((ar*br - ai*bi)*ci + (ar*bi + ai*br)*cr) = (ar*(br*ci + bi*cr) + ai*(br*cr - bi*ci))
    have hl1 : zEq (zMul (zSub (zMul a.re b.re) (zMul a.im b.im)) c.im)
        (zAdd (zMul a.re (zMul b.re c.im)) (zNeg (zMul a.im (zMul b.im c.im)))) :=
      zEq_trans (zAdd_mul (zMul a.re b.re) (zNeg (zMul a.im b.im)) c.im)
        (zAdd_congr (zMul_assoc a.re b.re c.im)
          (zEq_trans (zNeg_mul (zMul a.im b.im) c.im) (zNeg_congr (zMul_assoc a.im b.im c.im))))
    have hl2 : zEq (zMul (zAdd (zMul a.re b.im) (zMul a.im b.re)) c.re)
        (zAdd (zMul a.re (zMul b.im c.re)) (zMul a.im (zMul b.re c.re))) :=
      zEq_trans (zAdd_mul (zMul a.re b.im) (zMul a.im b.re) c.re)
        (zAdd_congr (zMul_assoc a.re b.im c.re) (zMul_assoc a.im b.re c.re))
    have hr1 : zEq (zMul a.re (zAdd (zMul b.re c.im) (zMul b.im c.re)))
        (zAdd (zMul a.re (zMul b.re c.im)) (zMul a.re (zMul b.im c.re))) :=
      zMul_add a.re (zMul b.re c.im) (zMul b.im c.re)
    have hr2 : zEq (zMul a.im (zSub (zMul b.re c.re) (zMul b.im c.im)))
        (zAdd (zNeg (zMul a.im (zMul b.im c.im))) (zMul a.im (zMul b.re c.re))) :=
      zEq_trans (zMul_add a.im (zMul b.re c.re) (zNeg (zMul b.im c.im)))
        (zEq_trans (zAdd_congr (zEq_refl _) (zMul_neg a.im (zMul b.im c.im))) (zAdd_comm _ _))
    exact zEq_trans (zAdd_congr hl1 hl2)
      (zEq_trans (zAdd4_swap _ _ _ _) (zEq_symm (zAdd_congr hr1 hr2)))

theorem gzConj_conj (a : GZ) : gzEq (gzConj (gzConj a)) a := ⟨rfl, rfl⟩

theorem gzConj_add (a b : GZ) : gzEq (gzConj (gzAdd a b)) (gzAdd (gzConj a) (gzConj b)) :=
  ⟨rfl, rfl⟩

theorem gzConj_mul (a b : GZ) : gzEq (gzConj (gzMul a b)) (gzMul (gzConj a) (gzConj b)) := by
  constructor
  · have hnn : zEq (zMul (zNeg a.im) (zNeg b.im)) (zMul a.im b.im) :=
      zEq_trans (zNeg_mul a.im (zNeg b.im))
        (zEq_trans (zNeg_congr (zMul_neg a.im b.im)) (zNeg_neg (zMul a.im b.im)))
    exact zSub_congr (zEq_refl _) (zEq_symm hnn)
  · exact zEq_trans (zNeg_add (zMul a.re b.im) (zMul a.im b.re))
      (zAdd_congr (zEq_symm (zMul_neg a.re b.im)) (zEq_symm (zNeg_mul a.im b.re)))

theorem gzMul_conj_eq_normSq (a : GZ) : gzEq (gzMul a (gzConj a)) ⟨gzNormSq a, zZero⟩ := by
  constructor
  · have h1 : zEq (zNeg (zMul a.im (zNeg a.im))) (zSq a.im) :=
      zEq_trans (zNeg_congr (zMul_neg a.im a.im)) (zNeg_neg (zSq a.im))
    exact zAdd_congr (zEq_refl (zSq a.re)) h1
  · exact zEq_trans
      (zAdd_congr (zMul_neg a.re a.im) (zMul_comm a.im a.re))
      (zEq_trans (zAdd_comm (zNeg (zMul a.re a.im)) (zMul a.re a.im))
        (zAdd_neg_self (zMul a.re a.im)))

theorem gzNormSq_nonneg (a : GZ) : zNonneg (gzNormSq a) :=
  zAdd_nonneg (zSq_nonneg a.re) (zSq_nonneg a.im)

theorem gzNormSq_mul (a b : GZ) : zEq (gzNormSq (gzMul a b)) (zMul (gzNormSq a) (gzNormSq b)) := by
  have h1 : gzEq (gzMul (gzMul a b) (gzConj (gzMul a b)))
      (gzMul (gzMul a (gzConj a)) (gzMul b (gzConj b))) :=
    gzEq_trans (gzMul_congr (gzEq_refl (gzMul a b)) (gzConj_mul a b))
      (gzEq_trans (gzMul_assoc a b (gzMul (gzConj a) (gzConj b)))
        (gzEq_trans
          (gzMul_congr (gzEq_refl a)
            (gzEq_trans (gzEq_symm (gzMul_assoc b (gzConj a) (gzConj b)))
              (gzEq_trans (gzMul_congr (gzMul_comm b (gzConj a)) (gzEq_refl (gzConj b)))
                (gzMul_assoc (gzConj a) b (gzConj b)))))
          (gzEq_symm (gzMul_assoc a (gzConj a) (gzMul b (gzConj b))))))
  have h2 : gzEq (gzMul (gzMul a (gzConj a)) (gzMul b (gzConj b)))
      (gzMul ⟨gzNormSq a, zZero⟩ ⟨gzNormSq b, zZero⟩) :=
    gzMul_congr (gzMul_conj_eq_normSq a) (gzMul_conj_eq_normSq b)
  have h3 := gzEq_trans (gzEq_symm (gzMul_conj_eq_normSq (gzMul a b))) (gzEq_trans h1 h2)
  exact zEq_trans h3.1 (zEq_trans (zSub_congr (zEq_refl _) (zMul_zero zZero)) (zAdd_zero _))

/-- Exact rational `num / den` with strictly positive natural denominator (0 axioms). -/
structure Q where
  num : Z
  den : Nat
  den_pos : 0 < den

def qZero : Q := ⟨zZero, 1, Nat.zero_lt_succ 0⟩
def qOne  : Q := ⟨zOne, 1, Nat.zero_lt_succ 0⟩
def qOfZ (z : Z) : Q := ⟨z, 1, Nat.zero_lt_succ 0⟩
def qNeg (x : Q) : Q := ⟨zNeg x.num, x.den, x.den_pos⟩
def qAdd (x y : Q) : Q :=
  ⟨zAdd (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den)),
   x.den * y.den, nat_mul_pos x.den_pos y.den_pos⟩
def qSub (x y : Q) : Q := qAdd x (qNeg y)
def qMul (x y : Q) : Q :=
  ⟨zMul x.num y.num, x.den * y.den, nat_mul_pos x.den_pos y.den_pos⟩

def qEq (x y : Q) : Prop := zEq (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))
def qLe (x y : Q) : Prop := zLe (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))
def qLt (x y : Q) : Prop := zLt (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))

theorem qEq_refl (x : Q) : qEq x x := zEq_refl _

theorem qEq_symm {x y : Q} (h : qEq x y) : qEq y x := zEq_symm h

theorem qEq_trans {x y z : Q} (h1 : qEq x y) (h2 : qEq y z) : qEq x z := by
  have hm1 : zEq (zMul (zMul x.num (zOfNat z.den)) (zOfNat y.den))
      (zMul (zMul y.num (zOfNat z.den)) (zOfNat x.den)) :=
    zEq_trans (zMul_right_comm x.num (zOfNat z.den) (zOfNat y.den))
      (zEq_trans (zMul_congr_left h1 (zOfNat z.den))
        (zMul_right_comm y.num (zOfNat x.den) (zOfNat z.den)))
  have hm2 : zEq (zMul (zMul y.num (zOfNat z.den)) (zOfNat x.den))
      (zMul (zMul z.num (zOfNat x.den)) (zOfNat y.den)) :=
    zEq_trans (zMul_congr_left h2 (zOfNat x.den))
      (zMul_right_comm z.num (zOfNat y.den) (zOfNat x.den))
  exact zEq_of_mul_pos_right (zOfNat_pos y.den_pos) (zEq_trans hm1 hm2)

theorem qNeg_congr {x x' : Q} (hx : qEq x x') : qEq (qNeg x) (qNeg x') :=
  zEq_trans (zNeg_mul x.num (zOfNat x'.den))
    (zEq_trans (zNeg_congr hx) (zEq_symm (zNeg_mul x'.num (zOfNat x.den))))

theorem qAdd_congr {x x' y y' : Q} (hx : qEq x x') (hy : qEq y y') :
    qEq (qAdd x y) (qAdd x' y') := by
  unfold qEq qAdd
  have hl := zEq_trans
    (zAdd_mul (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den)) (zOfNat (x'.den * y'.den)))
    (zAdd_congr
      (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x'.den y'.den))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm x.num (zOfNat y.den) (zOfNat x'.den)) (zOfNat y'.den))
            (zEq_trans (zMul_congr_left (zMul_congr_left hx (zOfNat y.den)) (zOfNat y'.den))
              (zEq_trans (zMul_assoc _ _ _)
                (zMul_congr (zEq_refl _) (zMul_comm (zOfNat y.den) (zOfNat y'.den))))))))
      (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x'.den y'.den))
        (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (zOfNat x'.den) (zOfNat y'.den)))
          (zEq_trans (zEq_symm (zMul_assoc _ _ _))
            (zEq_trans (zMul_congr_left (zMul_right_comm y.num (zOfNat x.den) (zOfNat y'.den)) (zOfNat x'.den))
              (zEq_trans (zMul_congr_left (zMul_congr_left hy (zOfNat x.den)) (zOfNat x'.den))
                (zEq_trans (zMul_assoc _ _ _)
                  (zMul_congr (zEq_refl _) (zMul_comm (zOfNat x.den) (zOfNat x'.den))))))))))
  have hr := zEq_trans
    (zAdd_mul (zMul x'.num (zOfNat y'.den)) (zMul y'.num (zOfNat x'.den)) (zOfNat (x.den * y.den)))
    (zAdd_congr
      (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den y.den))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm x'.num (zOfNat y'.den) (zOfNat x.den)) (zOfNat y.den))
            (zMul_assoc _ _ _))))
      (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den y.den))
        (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm (zOfNat x.den) (zOfNat y.den)))
          (zEq_trans (zEq_symm (zMul_assoc _ _ _))
            (zEq_trans (zMul_congr_left (zMul_right_comm y'.num (zOfNat x'.den) (zOfNat y.den)) (zOfNat x.den))
              (zMul_assoc _ _ _))))))
  exact zEq_trans hl (zEq_symm hr)

theorem qSub_congr {x x' y y' : Q} (hx : qEq x x') (hy : qEq y y') :
    qEq (qSub x y) (qSub x' y') :=
  qAdd_congr hx (qNeg_congr hy)

theorem qMul_congr {x x' y y' : Q} (hx : qEq x x') (hy : qEq y y') :
    qEq (qMul x y) (qMul x' y') := by
  unfold qEq qMul
  have h1 : zEq (zMul (zMul x.num y.num) (zOfNat (x'.den * y'.den)))
      (zMul (zMul x.num (zOfNat x'.den)) (zMul y.num (zOfNat y'.den))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x'.den y'.den))
      (zEq_trans (zEq_symm (zMul_assoc _ _ _))
        (zEq_trans (zMul_congr_left (zMul_assoc x.num y.num (zOfNat x'.den)) (zOfNat y'.den))
          (zEq_trans (zMul_congr_left (zMul_congr (zEq_refl x.num) (zMul_comm y.num (zOfNat x'.den))) (zOfNat y'.den))
            (zEq_trans (zMul_congr_left (zEq_symm (zMul_assoc x.num (zOfNat x'.den) y.num)) (zOfNat y'.den))
              (zMul_assoc (zMul x.num (zOfNat x'.den)) y.num (zOfNat y'.den))))))
  have h2 : zEq (zMul (zMul x'.num y'.num) (zOfNat (x.den * y.den)))
      (zMul (zMul x'.num (zOfNat x.den)) (zMul y'.num (zOfNat y.den))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den y.den))
      (zEq_trans (zEq_symm (zMul_assoc _ _ _))
        (zEq_trans (zMul_congr_left (zMul_assoc x'.num y'.num (zOfNat x.den)) (zOfNat y.den))
          (zEq_trans (zMul_congr_left (zMul_congr (zEq_refl x'.num) (zMul_comm y'.num (zOfNat x.den))) (zOfNat y.den))
            (zEq_trans (zMul_congr_left (zEq_symm (zMul_assoc x'.num (zOfNat x.den) y'.num)) (zOfNat y.den))
              (zMul_assoc (zMul x'.num (zOfNat x.den)) y'.num (zOfNat y.den))))))
  exact zEq_trans h1 (zEq_trans (zMul_congr hx hy) (zEq_symm h2))

theorem qAdd_comm (x y : Q) : qEq (qAdd x y) (qAdd y x) := by
  change zEq (zMul (zAdd (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))) (zOfNat (y.den * x.den)))
             (zMul (zAdd (zMul y.num (zOfNat x.den)) (zMul x.num (zOfNat y.den))) (zOfNat (x.den * y.den)))
  rw [nat_mul_comm y.den x.den]
  exact zMul_congr_left (zAdd_comm _ _) (zOfNat (x.den * y.den))

theorem qAdd_assoc (x y z : Q) : qEq (qAdd (qAdd x y) z) (qAdd x (qAdd y z)) := by
  change zEq
    (zMul (zAdd (zMul (zAdd (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))) (zOfNat z.den))
                (zMul z.num (zOfNat (x.den * y.den)))) (zOfNat (x.den * (y.den * z.den))))
    (zMul (zAdd (zMul x.num (zOfNat (y.den * z.den)))
                (zMul (zAdd (zMul y.num (zOfNat z.den)) (zMul z.num (zOfNat y.den))) (zOfNat x.den)))
          (zOfNat ((x.den * y.den) * z.den)))
  rw [nat_mul_assoc x.den y.den z.den]
  apply zMul_congr_left _ (zOfNat (x.den * (y.den * z.den)))
  have hl : zEq (zAdd (zMul (zAdd (zMul x.num (zOfNat y.den)) (zMul y.num (zOfNat x.den))) (zOfNat z.den))
                      (zMul z.num (zOfNat (x.den * y.den))))
      (zAdd (zAdd (zMul x.num (zMul (zOfNat y.den) (zOfNat z.den)))
                  (zMul y.num (zMul (zOfNat x.den) (zOfNat z.den))))
            (zMul z.num (zMul (zOfNat x.den) (zOfNat y.den)))) :=
    zAdd_congr
      (zEq_trans (zAdd_mul _ _ _) (zAdd_congr (zMul_assoc _ _ _) (zMul_assoc _ _ _)))
      (zMul_congr (zEq_refl z.num) (zOfNat_mul x.den y.den))
  have hr : zEq (zAdd (zMul x.num (zOfNat (y.den * z.den)))
                      (zMul (zAdd (zMul y.num (zOfNat z.den)) (zMul z.num (zOfNat y.den))) (zOfNat x.den)))
      (zAdd (zMul x.num (zMul (zOfNat y.den) (zOfNat z.den)))
            (zAdd (zMul y.num (zMul (zOfNat x.den) (zOfNat z.den)))
                  (zMul z.num (zMul (zOfNat x.den) (zOfNat y.den))))) :=
    zAdd_congr
      (zMul_congr (zEq_refl x.num) (zOfNat_mul y.den z.den))
      (zEq_trans (zAdd_mul _ _ _)
        (zAdd_congr
          (zEq_trans (zMul_assoc _ _ _) (zMul_congr (zEq_refl _) (zMul_comm _ _)))
          (zEq_trans (zMul_assoc _ _ _) (zMul_congr (zEq_refl _) (zMul_comm _ _)))))
  exact zEq_trans hl (zEq_trans (zAdd_assoc _ _ _) (zEq_symm hr))

theorem qAdd_zero (x : Q) : qEq (qAdd x qZero) x := by
  change zEq (zMul (zAdd (zMul x.num (zOfNat 1)) (zMul zZero (zOfNat x.den))) (zOfNat x.den))
             (zMul x.num (zOfNat (x.den * 1)))
  rw [nat_mul_one]
  exact zMul_congr_left
    (zEq_trans (zAdd_congr (zMul_one x.num) (zZero_mul (zOfNat x.den))) (zAdd_zero x.num))
    (zOfNat x.den)

theorem qZero_add (x : Q) : qEq (qAdd qZero x) x :=
  qEq_trans (qAdd_comm qZero x) (qAdd_zero x)

theorem qAdd_neg_self (x : Q) : qEq (qAdd x (qNeg x)) qZero := by
  change zEq (zMul (zAdd (zMul x.num (zOfNat x.den)) (zMul (zNeg x.num) (zOfNat x.den))) (zOfNat 1))
             (zMul zZero (zOfNat (x.den * x.den)))
  have hz : zEq (zAdd (zMul x.num (zOfNat x.den)) (zMul (zNeg x.num) (zOfNat x.den))) zZero :=
    zEq_trans (zAdd_congr (zEq_refl _) (zNeg_mul x.num (zOfNat x.den))) (zAdd_neg_self _)
  exact zEq_trans (zMul_one _) (zEq_trans hz (zEq_symm (zZero_mul _)))

theorem qMul_comm (x y : Q) : qEq (qMul x y) (qMul y x) := by
  change zEq (zMul (zMul x.num y.num) (zOfNat (y.den * x.den)))
             (zMul (zMul y.num x.num) (zOfNat (x.den * y.den)))
  rw [nat_mul_comm y.den x.den]
  exact zMul_congr_left (zMul_comm x.num y.num) (zOfNat (x.den * y.den))

theorem qMul_assoc (x y z : Q) : qEq (qMul (qMul x y) z) (qMul x (qMul y z)) := by
  change zEq (zMul (zMul (zMul x.num y.num) z.num) (zOfNat (x.den * (y.den * z.den))))
             (zMul (zMul x.num (zMul y.num z.num)) (zOfNat ((x.den * y.den) * z.den)))
  rw [nat_mul_assoc x.den y.den z.den]
  exact zMul_congr_left (zMul_assoc x.num y.num z.num) (zOfNat (x.den * (y.den * z.den)))

theorem qMul_one (x : Q) : qEq (qMul x qOne) x := by
  change zEq (zMul (zMul x.num zOne) (zOfNat x.den)) (zMul x.num (zOfNat (x.den * 1)))
  rw [nat_mul_one]
  exact zMul_congr_left (zMul_one x.num) (zOfNat x.den)

theorem qOne_mul (x : Q) : qEq (qMul qOne x) x :=
  qEq_trans (qMul_comm qOne x) (qMul_one x)

theorem qMul_zero (x : Q) : qEq (qMul x qZero) qZero := by
  unfold qEq qMul qZero
  exact zEq_trans (zMul_one _) (zEq_trans (zMul_zero x.num) (zEq_symm (zZero_mul _)))

theorem qZero_mul (x : Q) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

theorem qMul_add (x y z : Q) : qEq (qMul x (qAdd y z)) (qAdd (qMul x y) (qMul x z)) := by
  unfold qEq qMul qAdd
  have hl : zEq (zMul (zMul x.num (zAdd (zMul y.num (zOfNat z.den)) (zMul z.num (zOfNat y.den))))
                      (zOfNat ((x.den * y.den) * (x.den * z.den))))
      (zMul (zAdd (zMul (zMul x.num y.num) (zOfNat z.den))
                  (zMul (zMul x.num z.num) (zOfNat y.den)))
            (zMul (zOfNat x.den) (zOfNat (x.den * (y.den * z.den))))) := by
    have ha : zEq (zMul x.num (zAdd (zMul y.num (zOfNat z.den)) (zMul z.num (zOfNat y.den))))
        (zAdd (zMul (zMul x.num y.num) (zOfNat z.den)) (zMul (zMul x.num z.num) (zOfNat y.den))) :=
      zEq_trans (zMul_add _ _ _) (zAdd_congr (zEq_symm (zMul_assoc _ _ _)) (zEq_symm (zMul_assoc _ _ _)))
    have hden : (x.den * y.den) * (x.den * z.den) = x.den * (x.den * (y.den * z.den)) := by
      rw [nat_mul_assoc x.den y.den (x.den * z.den), nat_mul_left_comm y.den x.den z.den]
    rw [hden]
    exact zMul_congr ha (zOfNat_mul x.den (x.den * (y.den * z.den)))
  have hr : zEq (zMul (zAdd (zMul (zMul x.num y.num) (zOfNat (x.den * z.den)))
                            (zMul (zMul x.num z.num) (zOfNat (x.den * y.den))))
                      (zOfNat (x.den * (y.den * z.den))))
      (zMul (zAdd (zMul (zMul x.num y.num) (zOfNat z.den))
                  (zMul (zMul x.num z.num) (zOfNat y.den)))
            (zMul (zOfNat x.den) (zOfNat (x.den * (y.den * z.den))))) := by
    have hpull : zEq (zAdd (zMul (zMul x.num y.num) (zOfNat (x.den * z.den)))
                           (zMul (zMul x.num z.num) (zOfNat (x.den * y.den))))
        (zMul (zAdd (zMul (zMul x.num y.num) (zOfNat z.den))
                    (zMul (zMul x.num z.num) (zOfNat y.den))) (zOfNat x.den)) :=
      zEq_trans
        (zAdd_congr
          (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den z.den))
            (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_assoc _ _ _))))
          (zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den y.den))
            (zEq_trans (zMul_congr (zEq_refl _) (zMul_comm _ _)) (zEq_symm (zMul_assoc _ _ _)))))
        (zEq_symm (zAdd_mul _ _ (zOfNat x.den)))
    exact zEq_trans (zMul_congr_left hpull _) (zMul_assoc _ _ _)
  exact zEq_trans hl (zEq_symm hr)

theorem qAdd_mul (x y z : Q) : qEq (qMul (qAdd x y) z) (qAdd (qMul x z) (qMul y z)) :=
  qEq_trans (qMul_comm (qAdd x y) z)
    (qEq_trans (qMul_add z x y) (qAdd_congr (qMul_comm z x) (qMul_comm z y)))

/-- Every nonzero exact rational `x` admits a constructive multiplicative inverse `inv : Q` (`0` axioms). -/
theorem qInv_exists_of_ne_zero (x : Q) (hne : ¬ qEq x qZero) :
    ∃ inv : Q, qEq (qMul x inv) qOne := by
  have hnum : ¬ zEq x.num zZero := by
    intro hz
    apply hne
    unfold qEq qZero
    exact zEq_trans (zMul_one x.num) (zEq_trans hz (zEq_symm (zZero_mul _)))
  match nat_lt_or_ge x.num.n x.num.p with
  | Or.inl hlt =>
    rcases nat_exists_add_of_le hlt with ⟨k, hk⟩
    have hkp : x.num.p = x.num.n + (k + 1) := Eq.trans hk (nat_succ_add x.num.n k)
    have hnum_eq : zEq x.num (zOfNat (k + 1)) := by
      unfold zEq zOfNat
      rw [nat_add_zero, hkp, nat_add_comm]
    refine ⟨⟨zOfNat x.den, k + 1, Nat.zero_lt_succ k⟩, ?_⟩
    unfold qEq qMul qOne
    exact zEq_trans (zMul_one _)
      (zEq_trans (zMul_congr_left hnum_eq (zOfNat x.den))
        (zEq_trans (zMul_comm (zOfNat (k + 1)) (zOfNat x.den))
          (zEq_trans (zEq_symm (zOfNat_mul x.den (k + 1))) (zEq_symm (zOne_mul _)))))
  | Or.inr hge =>
    match nat_lt_or_ge x.num.p x.num.n with
    | Or.inl hlt2 =>
      rcases nat_exists_add_of_le hlt2 with ⟨k, hk⟩
      have hkn : x.num.n = x.num.p + (k + 1) := Eq.trans hk (nat_succ_add x.num.p k)
      have hnum_eq : zEq x.num (zNeg (zOfNat (k + 1))) := by
        change x.num.p + (k + 1) = 0 + x.num.n
        rw [nat_zero_add, hkn]
      refine ⟨⟨zNeg (zOfNat x.den), k + 1, Nat.zero_lt_succ k⟩, ?_⟩
      unfold qEq qMul qOne
      have hnn : zEq (zMul (zNeg (zOfNat (k + 1))) (zNeg (zOfNat x.den)))
          (zMul (zOfNat (k + 1)) (zOfNat x.den)) :=
        zEq_trans (zNeg_mul _ _) (zEq_trans (zNeg_congr (zMul_neg _ _)) (zNeg_neg _))
      exact zEq_trans (zMul_one _)
        (zEq_trans (zMul_congr_left hnum_eq (zNeg (zOfNat x.den)))
          (zEq_trans hnn
            (zEq_trans (zMul_comm (zOfNat (k + 1)) (zOfNat x.den))
              (zEq_trans (zEq_symm (zOfNat_mul x.den (k + 1))) (zEq_symm (zOne_mul _))))))
    | Or.inr hge2 =>
      have heq : x.num.p = x.num.n := nat_le_antisymm hge hge2
      have hz : zEq x.num zZero := by
        unfold zEq zZero
        rw [nat_add_zero, nat_zero_add]
        exact heq
      exact False.elim (hnum hz)

theorem qLe_refl (x : Q) : qLe x x := zLe_refl _

theorem qLe_of_qEq {x y : Q} (h : qEq x y) : qLe x y := zLe_of_zEq h

theorem qLe_antisymm {x y : Q} (h1 : qLe x y) (h2 : qLe y x) : qEq x y := zLe_antisymm h1 h2

theorem qNot_lt_and_le {x y : Q} (hlt : qLt x y) (hle : qLe y x) : False :=
  zNot_lt_and_le hlt hle

theorem qLe_trans {x y z : Q} (h1 : qLe x y) (h2 : qLe y z) : qLe x z := by
  have hm1 : zLe (zMul (zMul x.num (zOfNat z.den)) (zOfNat y.den))
      (zMul (zMul y.num (zOfNat z.den)) (zOfNat x.den)) :=
    zLe_of_zEq_left (zEq_symm (zMul_right_comm x.num (zOfNat z.den) (zOfNat y.den)))
      (zLe_of_zEq_right (zMul_right_comm y.num (zOfNat x.den) (zOfNat z.den))
        (zMul_le_mul_of_nonneg_right (zOfNat_nonneg z.den) h1))
  have hm2 : zLe (zMul (zMul y.num (zOfNat z.den)) (zOfNat x.den))
      (zMul (zMul z.num (zOfNat x.den)) (zOfNat y.den)) :=
    zLe_of_zEq_right (zMul_right_comm z.num (zOfNat y.den) (zOfNat x.den))
      (zMul_le_mul_of_nonneg_right (zOfNat_nonneg x.den) h2)
  exact zLe_of_mul_pos_right (zOfNat_pos y.den_pos) (zLe_trans hm1 hm2)

theorem qLe_of_qEq_left {x x' y : Q} (hx : qEq x x') (h : qLe x y) : qLe x' y :=
  qLe_trans (qLe_of_qEq (qEq_symm hx)) h

theorem qLe_of_qEq_right {x y y' : Q} (hy : qEq y y') (h : qLe x y) : qLe x y' :=
  qLe_trans h (qLe_of_qEq hy)

theorem qLe_add {x y z w : Q} (h1 : qLe x y) (h2 : qLe z w) : qLe (qAdd x z) (qAdd y w) := by
  unfold qLe qAdd
  have ht1 : zLe (zMul (zMul x.num (zOfNat z.den)) (zOfNat (y.den * w.den)))
      (zMul (zMul y.num (zOfNat w.den)) (zOfNat (x.den * z.den))) := by
    have hl : zEq (zMul (zMul x.num (zOfNat z.den)) (zOfNat (y.den * w.den)))
        (zMul (zMul x.num (zOfNat y.den)) (zOfNat (z.den * w.den))) :=
      zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul y.den w.den))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm x.num (zOfNat z.den) (zOfNat y.den)) (zOfNat w.den))
            (zEq_trans (zMul_assoc _ _ _)
              (zMul_congr (zEq_refl _) (zEq_symm (zOfNat_mul z.den w.den))))))
    have hr : zEq (zMul (zMul y.num (zOfNat w.den)) (zOfNat (x.den * z.den)))
        (zMul (zMul y.num (zOfNat x.den)) (zOfNat (z.den * w.den))) :=
      zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul x.den z.den))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm y.num (zOfNat w.den) (zOfNat x.den)) (zOfNat z.den))
            (zEq_trans (zMul_assoc _ _ _)
              (zMul_congr (zEq_refl _)
                (zEq_trans (zMul_comm (zOfNat w.den) (zOfNat z.den))
                  (zEq_symm (zOfNat_mul z.den w.den)))))))
    exact zLe_of_zEq_left (zEq_symm hl)
      (zLe_of_zEq_right (zEq_symm hr) (zMul_le_mul_of_nonneg_right (zOfNat_nonneg (z.den * w.den)) h1))
  have ht2 : zLe (zMul (zMul z.num (zOfNat x.den)) (zOfNat (y.den * w.den)))
      (zMul (zMul w.num (zOfNat y.den)) (zOfNat (x.den * z.den))) := by
    have hl : zEq (zMul (zMul z.num (zOfNat x.den)) (zOfNat (y.den * w.den)))
        (zMul (zMul z.num (zOfNat w.den)) (zOfNat (x.den * y.den))) :=
      zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zOfNat_mul y.den w.den) (zMul_comm _ _)))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm z.num (zOfNat x.den) (zOfNat w.den)) (zOfNat y.den))
            (zEq_trans (zMul_assoc _ _ _)
              (zMul_congr (zEq_refl _) (zEq_symm (zOfNat_mul x.den y.den))))))
    have hr : zEq (zMul (zMul w.num (zOfNat y.den)) (zOfNat (x.den * z.den)))
        (zMul (zMul w.num (zOfNat z.den)) (zOfNat (x.den * y.den))) :=
      zEq_trans (zMul_congr (zEq_refl _) (zEq_trans (zOfNat_mul x.den z.den) (zMul_comm _ _)))
        (zEq_trans (zEq_symm (zMul_assoc _ _ _))
          (zEq_trans (zMul_congr_left (zMul_right_comm w.num (zOfNat y.den) (zOfNat z.den)) (zOfNat x.den))
            (zEq_trans (zMul_assoc _ _ _)
              (zMul_congr (zEq_refl _)
                (zEq_trans (zMul_comm (zOfNat y.den) (zOfNat x.den))
                  (zEq_symm (zOfNat_mul x.den y.den)))))))
    exact zLe_of_zEq_left (zEq_symm hl)
      (zLe_of_zEq_right (zEq_symm hr) (zMul_le_mul_of_nonneg_right (zOfNat_nonneg (x.den * y.den)) h2))
  exact zLe_of_zEq_left (zEq_symm (zAdd_mul _ _ _))
    (zLe_of_zEq_right (zEq_symm (zAdd_mul _ _ _)) (zLe_add ht1 ht2))

theorem qMul_le_mul_of_nonneg_left {c x y : Q} (hc : qLe qZero c) (hxy : qLe x y) :
    qLe (qMul c x) (qMul c y) := by
  have hc_num : zNonneg c.num := by
    unfold qLe qZero at hc
    exact zLe_of_zEq_left (zZero_mul (zOfNat c.den)) (zLe_of_zEq_right (zMul_one c.num) hc)
  unfold qLe qMul
  have hl : zEq (zMul (zMul c.num x.num) (zOfNat (c.den * y.den)))
      (zMul (zMul c.num (zOfNat c.den)) (zMul x.num (zOfNat y.den))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul c.den y.den))
      (zEq_trans (zEq_symm (zMul_assoc _ _ _))
        (zEq_trans (zMul_congr_left (zMul_assoc c.num x.num (zOfNat c.den)) (zOfNat y.den))
          (zEq_trans (zMul_congr_left (zMul_congr (zEq_refl c.num) (zMul_comm x.num (zOfNat c.den))) (zOfNat y.den))
            (zEq_trans (zMul_congr_left (zEq_symm (zMul_assoc c.num (zOfNat c.den) x.num)) (zOfNat y.den))
              (zMul_assoc _ _ _)))))
  have hr : zEq (zMul (zMul c.num y.num) (zOfNat (c.den * x.den)))
      (zMul (zMul c.num (zOfNat c.den)) (zMul y.num (zOfNat x.den))) :=
    zEq_trans (zMul_congr (zEq_refl _) (zOfNat_mul c.den x.den))
      (zEq_trans (zEq_symm (zMul_assoc _ _ _))
        (zEq_trans (zMul_congr_left (zMul_assoc c.num y.num (zOfNat c.den)) (zOfNat x.den))
          (zEq_trans (zMul_congr_left (zMul_congr (zEq_refl c.num) (zMul_comm y.num (zOfNat c.den))) (zOfNat x.den))
            (zEq_trans (zMul_congr_left (zEq_symm (zMul_assoc c.num (zOfNat c.den) y.num)) (zOfNat x.den))
              (zMul_assoc _ _ _)))))
  have hcd_nn : zNonneg (zMul c.num (zOfNat c.den)) := zMul_nonneg hc_num (zOfNat_nonneg c.den)
  exact zLe_of_zEq_left (zEq_symm hl)
    (zLe_of_zEq_right (zEq_symm hr) (zMul_le_mul_of_nonneg_left hcd_nn hxy))

end MLabsC3C5Bridge
