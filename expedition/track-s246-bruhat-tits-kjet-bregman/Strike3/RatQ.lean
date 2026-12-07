-- SPDX-License-Identifier: MIT
/-
Clean-room pure-Init constructive ordered field RatQ (Lean 4.36.0).
Axioms strictly within [propext, Quot.sound] — zero Mathlib, zero Classical.choice.
-/

namespace Strike3

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreRat

def eqv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem den_int_pos (a : PreRat) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem den_int_ne_zero (a : PreRat) : (a.den : Int) ≠ 0 := by
  have h := a.den_pos
  omega

theorem eqv_refl (a : PreRat) : eqv a a := rfl

theorem eqv_symm {a b : PreRat} (h : eqv a b) : eqv b a := h.symm

private theorem int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x - y) * z = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hxy | hz0
  · omega
  · exact absurd hz0 hz

theorem eqv_trans {a b c : PreRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact int_mul_right_cancel b.den_int_ne_zero h1

def ofInt (n : Int) : PreRat := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : PreRat := ofInt (n : Int)
def zero : PreRat := ofInt 0
def one : PreRat := ofInt 1

def add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : PreRat) : PreRat := add a (neg b)

def mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : PreRat) : PreRat :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

/-- Totalized rational inverse: inv a is the genuine reciprocal for a != 0, and
    inv 0 = 0 BY CONVENTION (the `else zero` branch). This makes division a total
    operation on RatQ; every substantive division/inverse theorem carries an explicit
    nonzero hypothesis, and statements quantified over all p : Nat (e.g. in BruhatTitsRG)
    document their degenerate p = 0 behavior under this convention. -/
def inv (a : PreRat) : PreRat :=
  if _ : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if _ : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : PreRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : PreRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : PreRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem add_resp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  calc (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.add_mul]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.add_mul]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem neg_resp {a a' : PreRat} (ha : eqv a a') : eqv (neg a) (neg a') := by
  unfold eqv neg at *
  simp only [Int.neg_mul, ha]

theorem mul_resp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem abs_resp {a a' : PreRat} (ha : eqv a a') : eqv (abs a) (abs a') := by
  unfold eqv abs at *
  have h1 : (a.num * (a'.den : Int)).natAbs = (a'.num * (a.den : Int)).natAbs := by rw [ha]
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 : ((a.num.natAbs * a'.den : Nat) : Int) = ((a'.num.natAbs * a.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa only [Int.natCast_mul] using h2

private theorem sign_eq_of_eqv {a b : PreRat} (h : eqv a b) :
    (0 < a.num ↔ 0 < b.num) ∧ (a.num < 0 ↔ b.num < 0) := by
  have ha := a.den_int_pos
  have hb := b.den_int_pos
  unfold eqv at h
  constructor
  · constructor <;> intro hpos
    · have : 0 < a.num * (b.den : Int) := Int.mul_pos hpos hb
      rw [h] at this
      by_cases hbn : b.num ≤ 0
      · have hle : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hbn (by omega)
        omega
      · omega
    · have : 0 < b.num * (a.den : Int) := Int.mul_pos hpos ha
      rw [← h] at this
      by_cases han : a.num ≤ 0
      · have hle : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg han (by omega)
        omega
      · omega
  · constructor <;> intro hneg
    · have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg hb
      rw [h] at this
      by_cases hbp : 0 ≤ b.num
      · have hge : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hbp (by omega)
        omega
      · omega
    · have : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg ha
      rw [← h] at this
      by_cases hap : 0 ≤ a.num
      · have hge : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg hap (by omega)
        omega
      · omega

theorem inv_resp {a b : PreRat} (h : eqv a b) : eqv (inv a) (inv b) := by
  have hs := sign_eq_of_eqv h
  unfold inv
  by_cases hp : 0 < a.num
  · have hpb : 0 < b.num := hs.1.mp hp
    simp only [hp, hpb, dite_true, eqv]
    have ha : (a.num.toNat : Int) = a.num := by omega
    have hb : (b.num.toNat : Int) = b.num := by omega
    rw [ha, hb]
    unfold eqv at h
    calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      _ = a.num * (b.den : Int) := h.symm
      _ = (b.den : Int) * a.num := Int.mul_comm _ _
  · have hpb : ¬ 0 < b.num := fun x => hp (hs.1.mpr x)
    simp only [hp, hpb, dite_false]
    by_cases hn : a.num < 0
    · have hnb : b.num < 0 := hs.2.mp hn
      simp only [hn, hnb, dite_true, eqv]
      have ha : ((-a.num).toNat : Int) = -a.num := by omega
      have hb : ((-b.num).toNat : Int) = -b.num := by omega
      rw [ha, hb]
      unfold eqv at h
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (b.den : Int) := h.symm
        _ = (b.den : Int) * a.num := Int.mul_comm _ _
    · have hnb : ¬ b.num < 0 := fun x => hn (hs.2.mpr x)
      simp only [hn, hnb, dite_false]
      exact eqv_refl zero

private theorem le_of_mul_pos {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have hmul : y * z < x * z := Int.mul_lt_mul_of_pos_right hlt hz
    omega

private theorem lt_of_mul_pos {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hle : y ≤ x := by omega
    have hmul : y * z ≤ x * z := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

theorem le_resp_imp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') (h : le a b) :
    le a' b' := by
  unfold eqv le at *
  have hz : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos a.den_int_pos b.den_int_pos
  have hmul : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
              (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have lhs_eq : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [← ha]
        _ = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
    have rhs_eq : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [← hb]
        _ = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [lhs_eq, rhs_eq]
    have hp : (0 : Int) ≤ (a'.den : Int) * (b'.den : Int) :=
      Int.le_of_lt (Int.mul_pos a'.den_int_pos b'.den_int_pos)
    exact Int.mul_le_mul_of_nonneg_right h hp
  exact le_of_mul_pos hz hmul

theorem lt_resp_imp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') (h : lt a b) :
    lt a' b' := by
  unfold eqv lt at *
  have hz : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos a.den_int_pos b.den_int_pos
  have hmul : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) <
              (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have lhs_eq : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [← ha]
        _ = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
    have rhs_eq : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [← hb]
        _ = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [lhs_eq, rhs_eq]
    have hp : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
      Int.mul_pos a'.den_int_pos b'.den_int_pos
    exact Int.mul_lt_mul_of_pos_right h hp
  exact lt_of_mul_pos hz hmul

end PreRat

def RatQ : Type := Quot PreRat.eqv

namespace RatQ

private def lift₂ {β : Sort u} (f : PreRat → PreRat → β)
    (h1 : ∀ a b1 b2, PreRat.eqv b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, PreRat.eqv a1 a2 → f a1 b = f a2 b) : RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with | _ b => exact h2 a1 a2 b ha)

def mk (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  Quot.mk PreRat.eqv ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := Quot.mk PreRat.eqv (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := Quot.mk PreRat.eqv (PreRat.ofNat n)
def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1

theorem sound {a b : PreRat} (h : PreRat.eqv a b) :
    Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b :=
  Quot.sound h

def add : RatQ → RatQ → RatQ :=
  lift₂ (fun a b => Quot.mk PreRat.eqv (PreRat.add a b))
    (fun a _ _ hb => sound (PreRat.add_resp (PreRat.eqv_refl a) hb))
    (fun _ _ b ha => sound (PreRat.add_resp ha (PreRat.eqv_refl b)))

def neg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.neg a))
    (fun _ _ ha => sound (PreRat.neg_resp ha))

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul : RatQ → RatQ → RatQ :=
  lift₂ (fun a b => Quot.mk PreRat.eqv (PreRat.mul a b))
    (fun a _ _ hb => sound (PreRat.mul_resp (PreRat.eqv_refl a) hb))
    (fun _ _ b ha => sound (PreRat.mul_resp ha (PreRat.eqv_refl b)))

def abs : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.abs a))
    (fun _ _ ha => sound (PreRat.abs_resp ha))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.inv a))
    (fun _ _ ha => sound (PreRat.inv_resp ha))

def div (a b : RatQ) : RatQ := mul a (inv b)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow a n) a

def le : RatQ → RatQ → Prop :=
  lift₂ PreRat.le
    (fun a _ _ hb => propext ⟨PreRat.le_resp_imp (PreRat.eqv_refl a) hb,
                               PreRat.le_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩)
    (fun _ _ b ha => propext ⟨PreRat.le_resp_imp ha (PreRat.eqv_refl b),
                               PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩)

def lt : RatQ → RatQ → Prop :=
  lift₂ PreRat.lt
    (fun a _ _ hb => propext ⟨PreRat.lt_resp_imp (PreRat.eqv_refl a) hb,
                               PreRat.lt_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩)
    (fun _ _ b ha => propext ⟨PreRat.lt_resp_imp ha (PreRat.eqv_refl b),
                               PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : HPow RatQ Nat RatQ := ⟨pow⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

-- Exact quotient equality characterization
theorem mk_eq_mk_iff {a b : PreRat} :
    Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b ↔ PreRat.eqv a b := by
  constructor
  · intro h
    have h1 : le (Quot.mk PreRat.eqv a) (Quot.mk PreRat.eqv b) := by
      rw [h]; exact Int.le_refl _
    have h2 : le (Quot.mk PreRat.eqv b) (Quot.mk PreRat.eqv a) := by
      rw [h]; exact Int.le_refl _
    change PreRat.le a b at h1
    change PreRat.le b a at h2
    unfold PreRat.le at h1 h2
    unfold PreRat.eqv
    omega
  · exact sound

-- Constructive decidable equality and order via Bool lifts (zero Classical.choice!)
private def eqBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.eqv a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.eqv a b1 ↔ PreRat.eqv a b2 :=
        ⟨fun h => PreRat.eqv_trans h hb, fun h => PreRat.eqv_trans h (PreRat.eqv_symm hb)⟩
      by_cases h1 : PreRat.eqv a b1
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])
    (fun a1 a2 b ha => by
      have hiff : PreRat.eqv a1 b ↔ PreRat.eqv a2 b :=
        ⟨fun h => PreRat.eqv_trans (PreRat.eqv_symm ha) h, fun h => PreRat.eqv_trans ha h⟩
      by_cases h1 : PreRat.eqv a1 b
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])

private theorem eqBool_eq_true_iff (x y : RatQ) : eqBool x y = true ↔ x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.eqv a b) = true ↔ Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b
  rw [decide_eq_true_iff, mk_eq_mk_iff]

instance : DecidableEq RatQ := fun x y =>
  match h : eqBool x y with
  | true => isTrue ((eqBool_eq_true_iff x y).mp h)
  | false => isFalse (fun heq => by
      have ht := (eqBool_eq_true_iff x y).mpr heq
      rw [h] at ht; cases ht)

private def leBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.le a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.le a b1 ↔ PreRat.le a b2 :=
        ⟨PreRat.le_resp_imp (PreRat.eqv_refl a) hb,
         PreRat.le_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩
      by_cases h1 : PreRat.le a b1
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])
    (fun a1 a2 b ha => by
      have hiff : PreRat.le a1 b ↔ PreRat.le a2 b :=
        ⟨PreRat.le_resp_imp ha (PreRat.eqv_refl b),
         PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩
      by_cases h1 : PreRat.le a1 b
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])

private theorem leBool_eq_true_iff (x y : RatQ) : leBool x y = true ↔ x ≤ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.le a b) = true ↔ PreRat.le a b
  exact decide_eq_true_iff

instance (x y : RatQ) : Decidable (x ≤ y) :=
  match h : leBool x y with
  | true => isTrue ((leBool_eq_true_iff x y).mp h)
  | false => isFalse (fun hle => by
      have ht := (leBool_eq_true_iff x y).mpr hle
      rw [h] at ht; cases ht)

private def ltBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.lt a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.lt a b1 ↔ PreRat.lt a b2 :=
        ⟨PreRat.lt_resp_imp (PreRat.eqv_refl a) hb,
         PreRat.lt_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩
      by_cases h1 : PreRat.lt a b1
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])
    (fun a1 a2 b ha => by
      have hiff : PreRat.lt a1 b ↔ PreRat.lt a2 b :=
        ⟨PreRat.lt_resp_imp ha (PreRat.eqv_refl b),
         PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩
      by_cases h1 : PreRat.lt a1 b
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1])

private theorem ltBool_eq_true_iff (x y : RatQ) : ltBool x y = true ↔ x < y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.lt a b) = true ↔ PreRat.lt a b
  exact decide_eq_true_iff

instance (x y : RatQ) : Decidable (x < y) :=
  match h : ltBool x y with
  | true => isTrue ((ltBool_eq_true_iff x y).mp h)
  | false => isFalse (fun hlt => by
      have ht := (ltBool_eq_true_iff x y).mpr hlt
      rw [h] at ht; cases ht)

-- Ring & Field laws
theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.add
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_comm (b.num * (a.den : Int) * _)]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.add
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem zero_add (x : RatQ) : (0 : RatQ) + x = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  simp

theorem add_zero (x : RatQ) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofNat PreRat.ofInt
  simp only [Int.neg_mul, Int.ofNat_one, Int.mul_one, Int.ofNat_zero, Int.zero_mul]
  omega

theorem neg_add_cancel (x : RatQ) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem neg_neg (x : RatQ) : -(-x) = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.neg
  simp

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.mul
  simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.mul
  simp only [Int.natCast_mul, Int.mul_assoc]

instance : Std.Associative (α := RatQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := RatQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := RatQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := RatQ) (· * ·) := ⟨mul_comm⟩

theorem one_mul (x : RatQ) : (1 : RatQ) * x = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp

theorem mul_one (x : RatQ) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : (0 : RatQ) * x = 0 := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp

theorem mul_zero (x : RatQ) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.add
  simp only [Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem add_mul (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.neg
  simp only [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg
  simp only [Int.neg_add, Int.neg_mul, Int.add_mul]

theorem neg_zero : -(0 : RatQ) = 0 := by
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofNat PreRat.ofInt
  simp

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quot.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro h0
    apply hx
    apply sound
    unfold PreRat.eqv PreRat.ofNat PreRat.ofInt
    simp [h0]
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.inv PreRat.ofNat PreRat.ofInt
  by_cases hp : 0 < a.num
  · simp only [hp, dite_true, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have hto : (a.num.toNat : Int) = a.num := by omega
    rw [hto, Int.mul_comm]
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, dite_false, dite_true, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have hto : ((-a.num).toNat : Int) = -a.num := by omega
    rw [hto]
    simp only [Int.mul_neg]
    rw [Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_self {x : RatQ} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_one (x : RatQ) : x / 1 = x := by
  have h1 : (1 : RatQ) ≠ 0 := by decide
  have : (x * 1) / 1 = x := mul_div_cancel h1
  rwa [mul_one] at this

theorem zero_div (x : RatQ) : (0 : RatQ) / x = 0 := zero_mul (inv x)

theorem div_add_div_same (x y z : RatQ) : x / z + y / z = (x + y) / z := by
  change x * inv z + y * inv z = (x + y) * inv z
  rw [add_mul]

theorem div_sub_div_same (x y z : RatQ) : x / z - y / z = (x - y) / z := by
  change x * inv z - y * inv z = (x - y) * inv z
  rw [sub_mul]

theorem mul_div_assoc (x y z : RatQ) : x * (y / z) = (x * y) / z := by
  change x * (y * inv z) = (x * y) * inv z
  rw [mul_assoc]

theorem div_mul_eq_mul_div (x y z : RatQ) : (x / y) * z = (x * z) / y := by
  change (x * inv y) * z = (x * z) * inv y
  rw [mul_assoc, mul_comm (inv y) z, ← mul_assoc]

theorem inv_mul_rev (x y : RatQ) (hx : x ≠ 0) (hy : y ≠ 0) :
    inv (x * y) = inv x * inv y := by
  have hxy : x * y ≠ 0 := by
    intro h0
    have : x = 0 := by
      calc x = x * (y * inv y) := by rw [mul_inv_cancel hy, mul_one]
        _ = (x * y) * inv y := by rw [mul_assoc]
        _ = 0 * inv y := by rw [h0]
        _ = 0 := zero_mul _
    exact hx this
  calc inv (x * y) = inv (x * y) * ((x * y) * (inv x * inv y)) := by
        have h1 : (x * y) * (inv x * inv y) = 1 := by
          calc (x * y) * (inv x * inv y) = (x * inv x) * (y * inv y) := by
                rw [mul_assoc, ← mul_assoc y, mul_comm y (inv x), mul_assoc (inv x), ← mul_assoc]
            _ = 1 * 1 := by rw [mul_inv_cancel hx, mul_inv_cancel hy]
            _ = 1 := one_mul 1
        rw [h1, mul_one]
    _ = (inv (x * y) * (x * y)) * (inv x * inv y) := by rw [← mul_assoc]
    _ = 1 * (inv x * inv y) := by rw [inv_mul_cancel hxy]
    _ = inv x * inv y := one_mul _

theorem div_mul_div (a b c d : RatQ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  change (a * inv b) * (c * inv d) = (a * c) * inv (b * d)
  rw [inv_mul_rev b d hb hd]
  rw [mul_assoc, ← mul_assoc (inv b), mul_comm (inv b) c, mul_assoc c, ← mul_assoc]

theorem inv_eq_of_mul_eq_one {a b : RatQ} (h : a * b = 1) : inv a = b := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact (by decide : (0 : RatQ) ≠ 1) h
  calc inv a = inv a * 1 := (mul_one _).symm
    _ = inv a * (a * b) := by rw [h]
    _ = (inv a * a) * b := by rw [mul_assoc]
    _ = 1 * b := by rw [inv_mul_cancel ha]
    _ = b := one_mul b

theorem inv_div {a b : RatQ} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a / b) = b / a := by
  apply inv_eq_of_mul_eq_one
  rw [div_mul_div a b b a hb ha, mul_comm a b]
  have hba : b * a ≠ 0 := by
    intro h0
    have : b = 0 := by
      calc b = b * (a * inv a) := by rw [mul_inv_cancel ha, mul_one]
        _ = (b * a) * inv a := by rw [mul_assoc]
        _ = 0 * inv a := by rw [h0]
        _ = 0 := zero_mul _
    exact hb this
  exact div_self hba

theorem one_div_eq_inv (a : RatQ) : (1 : RatQ) / a = inv a := one_mul (inv a)

theorem one_div_div {a b : RatQ} (ha : a ≠ 0) (hb : b ≠ 0) : (1 : RatQ) / (a / b) = b / a := by
  rw [one_div_eq_inv, inv_div ha hb]

-- Powers
theorem pow_zero (x : RatQ) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = (x ^ n) * x := rfl
theorem pow_one (x : RatQ) : x ^ (1 : Nat) = x := one_mul x

theorem pow_add (x : RatQ) (m n : Nat) : x ^ (m + n) = (x ^ m) * (x ^ n) := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (x y : RatQ) (n : Nat) : (x * y) ^ n = (x ^ n) * (y ^ n) := by
  induction n with
  | zero => exact (one_mul 1).symm
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (y ^ k), mul_comm (y ^ k) x, mul_assoc x, ← mul_assoc]

theorem one_pow (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem div_pow (a b : RatQ) (hb : b ≠ 0) (n : Nat) : (a / b) ^ n = (a ^ n) / (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, div_one]
  | succ k ih =>
    have hbk : b ^ k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact (by decide : (1 : RatQ) ≠ 0)
      | succ j ihj =>
        intro h0
        rw [pow_succ] at h0
        have : b ^ j = 0 := by
          calc b ^ j = (b ^ j) * (b * inv b) := by rw [mul_inv_cancel hb, mul_one]
            _ = ((b ^ j) * b) * inv b := by rw [mul_assoc]
            _ = 0 * inv b := by rw [h0]
            _ = 0 := zero_mul _
        exact ihj this
    rw [pow_succ, ih, pow_succ, pow_succ, div_mul_div _ _ _ _ hbk hb]

-- Coercion homomorphisms
theorem ofNat_zero : ofNat 0 = (0 : RatQ) := rfl
theorem ofNat_one : ofNat 1 = (1 : RatQ) := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp [Int.natCast_mul]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofInt
  simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofInt
  simp

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one]
  omega

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofInt
  simp

-- Order properties
theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quot.ind with | _ a =>
  exact Int.le_refl _

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  change PreRat.le a b at h1
  change PreRat.le b a at h2
  unfold PreRat.le at h1 h2
  unfold PreRat.eqv
  omega

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  change PreRat.le a b at hxy
  change PreRat.le b c at hyz
  change PreRat.le a c
  unfold PreRat.le at *
  have hc : (0 : Int) < (c.den : Int) := c.den_int_pos
  have ha : (0 : Int) < (a.den : Int) := a.den_int_pos
  have hb : (0 : Int) < (b.den : Int) := b.den_int_pos
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := hmid
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  by_cases hle : a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  · exact hle
  · have hlt : c.num * (a.den : Int) < a.num * (c.den : Int) := by omega
    have hmul : c.num * (a.den : Int) * (b.den : Int) < a.num * (c.den : Int) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hb
    omega

theorem lt_iff_le_and_ne {x y : RatQ} : x < y ↔ x ≤ y ∧ x ≠ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.lt a b ↔ PreRat.le a b ∧ Quot.mk PreRat.eqv a ≠ Quot.mk PreRat.eqv b
  rw [ne_eq, mk_eq_mk_iff]
  unfold PreRat.lt PreRat.le PreRat.eqv
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    omega

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := (lt_iff_le_and_ne.mp h).1

theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y := (lt_iff_le_and_ne.mp h).2

theorem ne_of_gt {x y : RatQ} (h : y < x) : x ≠ y := fun heq => ne_of_lt h heq.symm

theorem lt_of_lt_of_le {x y z : RatQ} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [lt_iff_le_and_ne]
  refine ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro heq
  rw [heq] at h1
  exact ne_of_lt h1 (le_antisymm (le_of_lt h1) h2)

theorem lt_of_le_of_lt {x y z : RatQ} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [lt_iff_le_and_ne]
  refine ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro heq
  rw [← heq] at h2
  exact ne_of_lt h2 (le_antisymm (le_of_lt h2) h1)

theorem lt_trans {x y z : RatQ} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.le a b ∨ PreRat.le b a
  unfold PreRat.le
  omega

theorem not_lt_of_le {x y : RatQ} (h : x ≤ y) : ¬ y < x := by
  intro hlt
  have heq := le_antisymm h (le_of_lt hlt)
  exact ne_of_lt hlt heq.symm

theorem not_le_of_lt {x y : RatQ} (h : x < y) : ¬ y ≤ x := by
  intro hle
  exact not_lt_of_le hle h

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  change PreRat.le a b at h
  change PreRat.le (PreRat.add c a) (PreRat.add c b)
  unfold PreRat.le PreRat.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) ≤
            b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    have lhs_eq : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
        (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have rhs_eq : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
        (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [lhs_eq, rhs_eq]
    have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
      Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
    exact Int.mul_le_mul_of_nonneg_right h hc2
  omega

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left h z

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {x y : RatQ} (h : x < y) (z : RatQ) : z + x < z + y := by
  rw [lt_iff_le_and_ne]
  refine ⟨add_le_add_left (le_of_lt h) z, ?_⟩
  intro heq
  have hx : x = y := by
    calc x = (-z) + (z + x) := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = (-z) + (z + y) := by rw [heq]
      _ = y := by rw [← add_assoc, neg_add_cancel, zero_add]
  exact ne_of_lt h hx

theorem add_lt_add_right {x y : RatQ} (h : x < y) (z : RatQ) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left h z

theorem add_lt_add {a b c d : RatQ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_nonneg_iff {x y : RatQ} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this
  · intro h
    have := add_le_add_right h (-y)
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this

theorem sub_pos_iff {x y : RatQ} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have := add_lt_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this
  · intro h
    have := add_lt_add_right h (-y)
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.le PreRat.zero a at hx
  change PreRat.le PreRat.zero b at hy
  change PreRat.le PreRat.zero (PreRat.mul a b)
  unfold PreRat.le PreRat.zero PreRat.ofInt PreRat.mul at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_nonneg hx hy

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.lt PreRat.zero a at hx
  change PreRat.lt PreRat.zero b at hy
  change PreRat.lt PreRat.zero (PreRat.mul a b)
  unfold PreRat.lt PreRat.zero PreRat.ofInt PreRat.mul at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_pos hx hy

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rw [← sub_nonneg_iff, ← mul_sub]
  exact mul_nonneg hz (sub_nonneg_iff.mpr h)

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left h hz

theorem mul_lt_mul_of_pos_left {x y z : RatQ} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [← sub_pos_iff, ← mul_sub]
  exact mul_pos hz (sub_pos_iff.mpr h)

theorem mul_lt_mul_of_pos_right {x y z : RatQ} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_lt_mul_of_pos_left h hz

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  induction x using Quot.ind with | _ a =>
  change PreRat.lt PreRat.zero a at hx
  change PreRat.lt PreRat.zero (PreRat.inv a)
  unfold PreRat.lt PreRat.zero PreRat.ofInt at hx
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx
  unfold PreRat.inv
  simp only [hx, dite_true, PreRat.lt, PreRat.zero, PreRat.ofInt,
    Int.zero_mul, Int.ofNat_one, Int.mul_one]
  exact a.den_int_pos

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt (by decide : (0 : RatQ) < 1)
  | succ k ih => rw [pow_succ]; exact mul_nonneg ih hx

theorem pow_pos {x : RatQ} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact (by decide : (0 : RatQ) < 1)
  | succ k ih => rw [pow_succ]; exact mul_pos ih hx

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hneg : 0 ≤ -x := by
      have := add_le_add_right h (-x)
      rw [zero_add, add_neg_cancel] at this
      exact this
    have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_nonneg hneg hneg

theorem sq_pos {x : RatQ} (hx : x ≠ 0) : 0 < x * x := by
  rcases le_total 0 x with h | h
  · have hp : 0 < x := lt_iff_le_and_ne.mpr ⟨h, hx.symm⟩
    exact mul_pos hp hp
  · have hlt : x < 0 := lt_iff_le_and_ne.mpr ⟨h, hx⟩
    have hneg : 0 < -x := by
      have := add_lt_add_right hlt (-x)
      rw [zero_add, add_neg_cancel] at this
      exact this
    have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_pos hneg hneg

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change PreRat.le (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.le PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one]
  omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change PreRat.lt (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one]
  omega

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : RatQ) < ofNat n :=
  ofNat_lt_ofNat h

theorem le_div_iff {x y z : RatQ} (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    change (x * z) * inv z ≤ y / z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem div_le_iff {x y z : RatQ} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    change x / z ≤ (y * z) * inv z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem div_lt_iff {x y z : RatQ} (hz : 0 < z) : x / z < y ↔ x < y * z := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hz
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hz)
    change x / z < (y * z) * inv z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem lt_div_iff {x y z : RatQ} (hz : 0 < z) : x < y / z ↔ x * z < y := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hz
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hz)
    change (x * z) * inv z < y / z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem inv_le_inv {x y : RatQ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) : inv y ≤ inv x := by
  have h1 : (1 : RatQ) / y ≤ (1 : RatQ) / x := by
    rw [div_le_iff hy]
    have h2 : (1 : RatQ) * x ≤ y := by rw [one_mul]; exact h
    have h3 : (1 : RatQ) ≤ y / x := (le_div_iff hx).mpr h2
    rwa [div_mul_eq_mul_div, one_mul]
  change (1 : RatQ) * inv y ≤ (1 : RatQ) * inv x at h1
  rwa [one_mul, one_mul] at h1

theorem inv_lt_inv {x y : RatQ} (hx : 0 < x) (hy : 0 < y) (h : x < y) : inv y < inv x := by
  have h1 : (1 : RatQ) / y < (1 : RatQ) / x := by
    rw [div_lt_iff hy]
    have h2 : (1 : RatQ) * x < y := by rw [one_mul]; exact h
    have h3 : (1 : RatQ) < y / x := (lt_div_iff hx).mpr h2
    rwa [div_mul_eq_mul_div, one_mul]
  change (1 : RatQ) * inv y < (1 : RatQ) * inv x at h1
  rwa [one_mul, one_mul] at h1

theorem abs_of_nonneg {x : RatQ} (hx : 0 ≤ x) : abs x = x := by
  induction x using Quot.ind with | _ a =>
  change PreRat.le PreRat.zero a at hx
  unfold PreRat.le PreRat.zero PreRat.ofInt at hx
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx
  apply sound
  unfold PreRat.eqv PreRat.abs
  have : (a.num.natAbs : Int) = a.num := by omega
  simp [this]

theorem abs_neg (x : RatQ) : abs (-x) = abs x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.abs PreRat.neg
  simp [Int.natAbs_neg]

theorem abs_sub_comm (x y : RatQ) : abs (x - y) = abs (y - x) := by
  have h : x - y = -(y - x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem archimedean_nat (x : RatQ) : ∃ N : Nat, x < ofNat N := by
  induction x using Quot.ind with | _ a =>
  refine ⟨a.num.natAbs + 1, ?_⟩
  change PreRat.lt a (PreRat.ofNat (a.num.natAbs + 1))
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  have hd : (1 : Int) ≤ (a.den : Int) := by
    have := a.den_pos
    omega
  have h1 : a.num ≤ (a.num.natAbs : Int) := by omega
  have h2 : (a.num.natAbs : Int) < ((a.num.natAbs + 1 : Nat) : Int) := by omega
  have h3 : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  simp only [Int.ofNat_one, Int.mul_one] at *
  omega

-- Finite summation over RatQ
def sumNat : Nat → (Nat → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (f : Nat → RatQ) : sumNat 0 f = 0 := rfl
theorem sumNat_succ (n : Nat) (f : Nat → RatQ) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → RatQ} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem sumNat_add (n : Nat) (f g : Nat → RatQ) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    rw [add_assoc, ← add_assoc (sumNat k g), add_comm (sumNat k g) (f k),
        add_assoc (f k), ← add_assoc]

theorem sumNat_mul_left (n : Nat) (c : RatQ) (f : Nat → RatQ) :
    sumNat n (fun k => c * f k) = c * sumNat n f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → RatQ) (c : RatQ) :
    sumNat n (fun k => f k * c) = sumNat n f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, add_mul]

theorem sumNat_nonneg {n : Nat} {f : Nat → RatQ} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [sumNat_succ]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    have := add_le_add h1 h2
    rwa [zero_add] at this

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → RatQ} (h : ∀ k, k < n → f k ≤ g k) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ]
    exact add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem sumNat_const (n : Nat) (c : RatQ) : sumNat n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [sumNat_succ, ih, ofNat_add, add_mul, ofNat_one, one_mul]

theorem sumNat_split (m n : Nat) (f : Nat → RatQ) :
    sumNat (m + n) f = sumNat m f + sumNat n (fun k => f (m + k)) := by
  induction n with
  | zero => simp [sumNat_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, sumNat_succ, sumNat_succ, ih, add_assoc]

end RatQ

end Strike3
