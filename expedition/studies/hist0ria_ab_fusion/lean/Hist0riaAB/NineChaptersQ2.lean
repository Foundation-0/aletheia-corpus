/-
  Hist0riaAB/NineChaptersQ2.lean

  Phase-A -> Phase-B Pure-Init Lean 4.36.0 Lift (`incentre-lattices#113` x `#114`).
  LITERAL ZERO AXIOMS (`[]`: zero Classical.choice, zero propext, zero Quot.sound,
  zero sorryAx, zero Lean.ofReduceBool).

  Contents:
    1. Constructive 2-adic descent proving irrationality of `sqrt(2)` over `Nat`, `Int`, `QFrac`.
    2. Constructive quotient-free `QFrac` and `OrderedFieldQ2` (`QS2 = Q(sqrt 2)` with exact
       field operations, nonzero inverse via norm, ring laws, and constructive strict order).
    3. Nine Chapters 9.16 (`Jiuzhang suanshu`, gougu incircle): concrete witness `(8, 15, 17 -> d = 6)`,
       universal integer & `QS2` right-triangle identity `(a+b-c)(a+b+c) = 2ab`, and the exact
       silver ratio threshold `t* = 2 - sqrt(2)` (`t*^2 - 4*t* + 2 = 0`), inradius `r = sqrt(2) - 1`,
       and `CaB6` minimax optimum `(sqrt(2) - 1)/2`.
    4. Universal Descartes-Soddy-Gosset tangent-sphere identity `(n + 1)(r + 1)^2 = 2n` for ALL `n`,
       both over `Int` and `QS2`, strict upper bound `r < sqrt(2) - 1` for all `n >= 1`,
       exact `n = 8` witness `r = 1/3`, cross-polytope limit `(qsSilverR + 1)^2 = 2`,
       and exact chemistry simplex brackets (`n = 2, 3, 4`).
-/

import Hist0riaAB.IntRingNorm

namespace Hist0riaAB

-- ============================================================================
-- 0. Zero-Axiom Integer Helper Lemmas
-- ============================================================================

theorem z_ne_zero_of_pos {a : Int} (ha : (0 : Int) < a) : a ≠ 0 := by
  intro h0
  rw [h0] at ha
  exact z_lt_irrefl 0 ha

theorem z_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have hid : a = (a - b) + b := by
    let ea := ZExpr.var 0; let eb := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [a, b] ea ((ea - eb) + eb) rfl
  rw [hid, h, z_zero_add]

theorem z_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [z_sub_mul, h, z_sub_eq_add_neg, z_add_right_neg]
  rcases z_mul_eq_zero hsub with hab | hc0
  · exact z_eq_of_sub_eq_zero hab
  · exact False.elim (hc hc0)

theorem z_trichotomy (x : Int) : (0 : Int) < x ∨ x = 0 ∨ x < 0 := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k => exact Or.inl (z_pos_ofNat_succ k)
  | negSucc k =>
    exact Or.inr (Or.inr (z_neg_lt_zero_of_pos (z_pos_ofNat_succ k)))

-- ============================================================================
-- 1. Zero-Axiom Constructive 2-Adic Irrationality of `sqrt(2)`
-- ============================================================================

private theorem nat_even_or_odd : ∀ n : Nat, (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_even_or_odd n with
    | Or.inl ⟨m, hm⟩ => Or.inr ⟨m, congrArg Nat.succ hm⟩
    | Or.inr ⟨m, hm⟩ =>
      Or.inl ⟨m + 1, by
        rw [hm]
        change 2 * m + 2 = 2 * (m + 1)
        exact (Nat.mul_succ 2 m).symm⟩

private theorem nat_two_mul_succ_ne_two_mul : ∀ x y : Nat, 2 * x + 1 ≠ 2 * y
  | 0, 0 => fun h => Nat.noConfusion h
  | 0, y + 1 => fun h => by
    have h1 : 1 = 2 * y + 2 := h
    have h0 : 0 = 2 * y + 1 := Nat.succ.inj h1
    exact Nat.noConfusion h0
  | x + 1, 0 => fun h => Nat.noConfusion h
  | x + 1, y + 1 => fun h => by
    have h' : 2 * x + 3 = 2 * y + 2 := h
    have h1 : 2 * x + 2 = 2 * y + 1 := Nat.succ.inj h'
    have h2 : 2 * x + 1 = 2 * y := Nat.succ.inj h1
    exact nat_two_mul_succ_ne_two_mul x y h2

private theorem nat_two_mul_eq_cancel : ∀ x y : Nat, 2 * x = 2 * y → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.noConfusion h)
  | _ + 1, 0, h => False.elim (Nat.noConfusion h)
  | x + 1, y + 1, h => by
    have h1 : 2 * x + 1 = 2 * y + 1 := Nat.succ.inj h
    have h2 : 2 * x = 2 * y := Nat.succ.inj h1
    exact congrArg Nat.succ (nat_two_mul_eq_cancel x y h2)

private theorem nat_two_mul_sq (m : Nat) : (2 * m) * (2 * m) = 2 * (2 * (m * m)) := by
  have h1 : Int.ofNat ((2 * m) * (2 * m)) = Int.ofNat (2 * (2 * (m * m))) := by
    let em := ZExpr.var 0
    exact zpoly_eq_of_znorm_eq [Int.ofNat m]
      ((2 * em) * (2 * em)) (2 * (2 * (em * em))) rfl
  exact Int.ofNat.inj h1

private theorem nat_odd_sq (m : Nat) : (2 * m + 1) * (2 * m + 1) = 2 * (2 * (m * m) + 2 * m) + 1 := by
  have h1 : Int.ofNat ((2 * m + 1) * (2 * m + 1)) = Int.ofNat (2 * (2 * (m * m) + 2 * m) + 1) := by
    let em := ZExpr.var 0
    exact zpoly_eq_of_znorm_eq [Int.ofNat m]
      ((2 * em + 1) * (2 * em + 1)) (2 * (2 * (em * em) + 2 * em) + 1) rfl
  exact Int.ofNat.inj h1

private theorem nat_add_le_of_two_mul {b a1 fuel : Nat} (ha1 : 0 < a1)
    (hfuel : 2 * a1 + b ≤ fuel + 1) : b + a1 ≤ fuel := by
  cases a1 with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha1)
  | succ k =>
    have hcomm : b + (k + 1) + 1 ≤ 2 * (k + 1) + b := by
      have h1 : 2 * (k + 1) + b = (b + (k + 1) + 1) + k := by
        have hz : Int.ofNat (2 * (k + 1) + b) = Int.ofNat ((b + (k + 1) + 1) + k) := by
          let ek := ZExpr.var 0; let eb := ZExpr.var 1
          exact zpoly_eq_of_znorm_eq [Int.ofNat k, Int.ofNat b]
            (2 * (ek + 1) + eb) ((eb + (ek + 1) + 1) + ek) rfl
        exact Int.ofNat.inj hz
      rw [h1]
      exact Nat.le_add_right _ _
    exact Nat.le_of_succ_le_succ (Nat.le_trans hcomm hfuel)

private theorem nat_sq_eq_two_sq_zero_aux :
    (fuel a b : Nat) → a + b ≤ fuel → a * a = 2 * (b * b) → a = 0 ∧ b = 0
  | 0, 0, 0, _, _ => ⟨rfl, rfl⟩
  | 0, _ + 1, _, hfuel, _ => False.elim (Nat.not_succ_le_zero _ (by
      rw [Nat.succ_add] at hfuel; exact hfuel))
  | 0, 0, _ + 1, hfuel, _ => False.elim (Nat.not_succ_le_zero _ (by
      rw [Nat.zero_add] at hfuel; exact hfuel))
  | _ + 1, 0, 0, _, _ => ⟨rfl, rfl⟩
  | _ + 1, 0, m + 1, _, hsq => by
    have h0 : 0 = 2 * ((m + 1) * (m + 1)) := hsq
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + m + 1 := rfl
    rw [hmul] at h0
    have hpos : 2 * ((m + 1) * m + m + 1) = 2 * ((m + 1) * m + m) + 2 := rfl
    rw [hpos] at h0
    exact False.elim (Nat.noConfusion h0)
  | fuel + 1, k + 1, b, hfuel, hsq =>
    match nat_even_or_odd (k + 1) with
    | Or.inr ⟨m, hm⟩ => by
      rw [hm, nat_odd_sq m] at hsq
      exact False.elim (nat_two_mul_succ_ne_two_mul (2 * (m * m) + 2 * m) (b * b) hsq)
    | Or.inl ⟨a1, ha1⟩ => by
      have ha1_pos : 0 < a1 := by
        cases a1 with
        | zero => exact False.elim (Nat.noConfusion ha1)
        | succ j => exact Nat.succ_pos j
      rw [ha1, nat_two_mul_sq a1] at hsq
      have hb_sq : b * b = 2 * (a1 * a1) := (nat_two_mul_eq_cancel (2 * (a1 * a1)) (b * b) hsq).symm
      rw [ha1] at hfuel
      have hnext : b + a1 ≤ fuel := nat_add_le_of_two_mul ha1_pos hfuel
      have ih := nat_sq_eq_two_sq_zero_aux fuel b a1 hnext hb_sq
      rcases ih with ⟨hb0, ha10⟩
      rw [ha10] at ha1
      exact ⟨ha1, hb0⟩

/-- Constructive 2-adic irrationality of `sqrt(2)` over `Nat` (literal `[]` axioms). -/
theorem nat_sq_eq_two_sq_zero (a b : Nat) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 :=
  nat_sq_eq_two_sq_zero_aux (a + b) a b (Nat.le_refl (a + b)) h

private theorem int_sq_eq_natAbs_sq : ∀ x : Int, x * x = Int.ofNat (x.natAbs * x.natAbs)
  | .ofNat _ => rfl
  | .negSucc n => by
    have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hns, z_neg_mul, z_mul_neg, z_neg_neg]
    rfl

private theorem int_eq_zero_of_natAbs_eq_zero : ∀ x : Int, x.natAbs = 0 → x = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => False.elim (Nat.noConfusion h)
  | .negSucc _, h => False.elim (Nat.noConfusion h)

/-- Constructive 2-adic irrationality of `sqrt(2)` over `Int` (literal `[]` axioms). -/
theorem int_sq_eq_two_sq_zero (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  rw [int_sq_eq_natAbs_sq a, int_sq_eq_natAbs_sq b] at h
  have h2 : (2 : Int) * Int.ofNat (b.natAbs * b.natAbs) = Int.ofNat (2 * (b.natAbs * b.natAbs)) := rfl
  rw [h2] at h
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := Int.ofNat.inj h
  rcases nat_sq_eq_two_sq_zero a.natAbs b.natAbs hnat with ⟨ha, hb⟩
  exact ⟨int_eq_zero_of_natAbs_eq_zero a ha, int_eq_zero_of_natAbs_eq_zero b hb⟩

-- ============================================================================
-- 2. Zero-Axiom Exact Rational Field `QFrac` (No `Quot`, No `propext`)
-- ============================================================================

/-- Exact rational fraction with strictly positive integer denominator. -/
structure QFrac where
  num : Int
  den : Int
  den_pos : (0 : Int) < den

namespace QFrac

def eqv (p q : QFrac) : Prop := p.num * q.den = q.num * p.den

def ofInt (n : Int) : QFrac := ⟨n, 1, z_pos_ofNat_succ 0⟩

def zero : QFrac := ofInt 0

def one : QFrac := ofInt 1

def neg (p : QFrac) : QFrac := ⟨-p.num, p.den, p.den_pos⟩

def add (p q : QFrac) : QFrac :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, z_mul_pos p.den_pos q.den_pos⟩

def sub (p q : QFrac) : QFrac := add p (neg q)

def mul (p q : QFrac) : QFrac :=
  ⟨p.num * q.num, p.den * q.den, z_mul_pos p.den_pos q.den_pos⟩

def sq (p : QFrac) : QFrac := mul p p

def lt (p q : QFrac) : Prop := p.num * q.den < q.num * p.den

def le (p q : QFrac) : Prop := p.num * q.den ≤ q.num * p.den

def pos (p : QFrac) : Prop := (0 : Int) < p.num

def inv : (p : QFrac) → p.num ≠ 0 → QFrac
  | ⟨.ofNat 0, _, _⟩, hp => False.elim (hp rfl)
  | ⟨.ofNat (k + 1), d, _⟩, _ => ⟨d, Int.ofNat (k + 1), z_pos_ofNat_succ k⟩
  | ⟨.negSucc k, d, _⟩, _ => ⟨-d, Int.ofNat (k + 1), z_pos_ofNat_succ k⟩

end QFrac

theorem qfrac_eqv_refl (p : QFrac) : QFrac.eqv p p := rfl

theorem qfrac_eqv_symm {p q : QFrac} (h : QFrac.eqv p q) : QFrac.eqv q p := h.symm

theorem qfrac_eqv_trans {p q r : QFrac} (hpq : QFrac.eqv p q) (hqr : QFrac.eqv q r) :
    QFrac.eqv p r := by
  have hmul : (p.num * r.den) * q.den = (r.num * p.den) * q.den := by
    calc (p.num * r.den) * q.den
        = (p.num * q.den) * r.den := by
            let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
            exact zpoly_eq_of_znorm_eq [p.num, r.den, q.den] ((a * b) * c) ((a * c) * b) rfl
      _ = (q.num * p.den) * r.den := congrArg (fun u => u * r.den) hpq
      _ = (q.num * r.den) * p.den := by
            let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
            exact zpoly_eq_of_znorm_eq [q.num, p.den, r.den] ((a * b) * c) ((a * c) * b) rfl
      _ = (r.num * q.den) * p.den := congrArg (fun u => u * p.den) hqr
      _ = (r.num * p.den) * q.den := by
            let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
            exact zpoly_eq_of_znorm_eq [r.num, q.den, p.den] ((a * b) * c) ((a * c) * b) rfl
  exact z_mul_right_cancel (z_ne_zero_of_pos q.den_pos) hmul

theorem qfrac_add_compat {p1 p2 q1 q2 : QFrac}
    (hp : QFrac.eqv p1 p2) (hq : QFrac.eqv q1 q2) :
    QFrac.eqv (QFrac.add p1 q1) (QFrac.add p2 q2) := by
  change (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
    (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den)
  have h1 : (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
      (p1.num * p2.den) * (q1.den * q2.den) + (q1.num * q2.den) * (p1.den * p2.den) := by
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
    let d := ZExpr.var 3; let e := ZExpr.var 4; let f := ZExpr.var 5
    exact zpoly_eq_of_znorm_eq [p1.num, p1.den, q1.num, q1.den, p2.den, q2.den]
      ((a * d + c * b) * (e * f)) ((a * e) * (d * f) + (c * f) * (b * e)) rfl
  have h2 : (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) =
      (p2.num * p1.den) * (q1.den * q2.den) + (q2.num * q1.den) * (p1.den * p2.den) := by
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
    let d := ZExpr.var 3; let e := ZExpr.var 4; let f := ZExpr.var 5
    exact zpoly_eq_of_znorm_eq [p2.num, p2.den, q2.num, q2.den, p1.den, q1.den]
      ((a * d + c * b) * (e * f)) ((a * e) * (f * d) + (c * f) * (e * b)) rfl
  rw [h1, h2, hp, hq]

theorem qfrac_neg_compat {p1 p2 : QFrac} (hp : QFrac.eqv p1 p2) :
    QFrac.eqv (QFrac.neg p1) (QFrac.neg p2) := by
  change (-p1.num) * p2.den = (-p2.num) * p1.den
  rw [z_neg_mul, z_neg_mul, hp]

theorem qfrac_sub_compat {p1 p2 q1 q2 : QFrac}
    (hp : QFrac.eqv p1 p2) (hq : QFrac.eqv q1 q2) :
    QFrac.eqv (QFrac.sub p1 q1) (QFrac.sub p2 q2) :=
  qfrac_add_compat hp (qfrac_neg_compat hq)

theorem qfrac_mul_compat {p1 p2 q1 q2 : QFrac}
    (hp : QFrac.eqv p1 p2) (hq : QFrac.eqv q1 q2) :
    QFrac.eqv (QFrac.mul p1 q1) (QFrac.mul p2 q2) := by
  change (p1.num * q1.num) * (p2.den * q2.den) = (p2.num * q2.num) * (p1.den * q1.den)
  have h1 : (p1.num * q1.num) * (p2.den * q2.den) = (p1.num * p2.den) * (q1.num * q2.den) := by
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [p1.num, q1.num, p2.den, q2.den] ((a * b) * (c * d)) ((a * c) * (b * d)) rfl
  have h2 : (p2.num * q2.num) * (p1.den * q1.den) = (p2.num * p1.den) * (q2.num * q1.den) := by
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [p2.num, q2.num, p1.den, q1.den] ((a * b) * (c * d)) ((a * c) * (b * d)) rfl
  rw [h1, h2, hp, hq]

theorem qfrac_add_comm (p q : QFrac) : QFrac.eqv (QFrac.add p q) (QFrac.add q p) := by
  change (p.num * q.den + q.num * p.den) * (q.den * p.den) =
    (q.num * p.den + p.num * q.den) * (p.den * q.den)
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  exact zpoly_eq_of_znorm_eq [p.num, p.den, q.num, q.den]
    ((a * d + c * b) * (d * b)) ((c * b + a * d) * (b * d)) rfl

theorem qfrac_mul_comm (p q : QFrac) : QFrac.eqv (QFrac.mul p q) (QFrac.mul q p) := by
  change (p.num * q.num) * (q.den * p.den) = (q.num * p.num) * (p.den * q.den)
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  exact zpoly_eq_of_znorm_eq [p.num, p.den, q.num, q.den]
    ((a * c) * (d * b)) ((c * a) * (b * d)) rfl

theorem qfrac_mul_inv_eqv_one : (p : QFrac) → (hp : p.num ≠ 0) →
    QFrac.eqv (QFrac.mul p (QFrac.inv p hp)) QFrac.one
  | ⟨.ofNat 0, _, _⟩, hp => False.elim (hp rfl)
  | ⟨.ofNat (k + 1), d, _⟩, _ => by
    change (Int.ofNat (k + 1) * d) * 1 = 1 * (d * Int.ofNat (k + 1))
    let a := ZExpr.var 0; let b := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [Int.ofNat (k + 1), d] ((a * b) * 1) (1 * (b * a)) rfl
  | ⟨.negSucc k, d, _⟩, _ => by
    change (Int.negSucc k * -d) * 1 = 1 * (d * Int.ofNat (k + 1))
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg]
    let a := ZExpr.var 0; let b := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [Int.ofNat (k + 1), d] (((-a) * (-b)) * 1) (1 * (b * a)) rfl

/-- Constructive irrationality of `sqrt(2)` over `QFrac` (literal `[]` axioms). -/
theorem qfrac_sq_eq_two_sq_zero (a b : QFrac)
    (h : QFrac.eqv (QFrac.sq a) (QFrac.mul (QFrac.ofInt 2) (QFrac.sq b))) :
    a.num = 0 ∧ b.num = 0 := by
  change (a.num * a.num) * (1 * (b.den * b.den)) = (2 * (b.num * b.num)) * (a.den * a.den) at h
  have hL : (a.num * a.num) * (1 * (b.den * b.den)) = (a.num * b.den) * (a.num * b.den) := by
    let u := ZExpr.var 0; let v := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [a.num, b.den] ((u * u) * (1 * (v * v))) ((u * v) * (u * v)) rfl
  have hR : (2 * (b.num * b.num)) * (a.den * a.den) = 2 * ((b.num * a.den) * (b.num * a.den)) := by
    let u := ZExpr.var 0; let v := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [b.num, a.den] ((2 * (u * u)) * (v * v)) (2 * ((u * v) * (u * v))) rfl
  rw [hL, hR] at h
  rcases int_sq_eq_two_sq_zero (a.num * b.den) (b.num * a.den) h with ⟨h1, h2⟩
  have ha0 : a.num = 0 := by
    rcases z_mul_eq_zero h1 with h0 | hd0
    · exact h0
    · exact False.elim (z_ne_zero_of_pos b.den_pos hd0)
  have hb0 : b.num = 0 := by
    rcases z_mul_eq_zero h2 with h0 | hd0
    · exact h0
    · exact False.elim (z_ne_zero_of_pos a.den_pos hd0)
  exact ⟨ha0, hb0⟩

-- ============================================================================
-- 3. Zero-Axiom Constructive `OrderedFieldQ2` (`QS2 = Q(sqrt 2)`)
-- ============================================================================

/-- Exact element `a + b * sqrt(2)` of the quadratic field `Q(sqrt 2)`. -/
structure QS2 where
  a : QFrac
  b : QFrac

namespace QS2

def eqv (x y : QS2) : Prop := QFrac.eqv x.a y.a ∧ QFrac.eqv x.b y.b

def ofQFrac (q : QFrac) : QS2 := ⟨q, QFrac.zero⟩

def ofInt (n : Int) : QS2 := ofQFrac (QFrac.ofInt n)

def zero : QS2 := ofInt 0

def one : QS2 := ofInt 1

def sqrt2 : QS2 := ⟨QFrac.zero, QFrac.one⟩

def neg (x : QS2) : QS2 := ⟨QFrac.neg x.a, QFrac.neg x.b⟩

def add (x y : QS2) : QS2 := ⟨QFrac.add x.a y.a, QFrac.add x.b y.b⟩

def sub (x y : QS2) : QS2 := add x (neg y)

def mul (x y : QS2) : QS2 :=
  ⟨QFrac.add (QFrac.mul x.a y.a) (QFrac.mul (QFrac.ofInt 2) (QFrac.mul x.b y.b)),
   QFrac.add (QFrac.mul x.a y.b) (QFrac.mul x.b y.a)⟩

def conj (x : QS2) : QS2 := ⟨x.a, QFrac.neg x.b⟩

def norm (x : QS2) : QFrac :=
  QFrac.sub (QFrac.sq x.a) (QFrac.mul (QFrac.ofInt 2) (QFrac.sq x.b))

/-- Exact cleared-denominator strict positivity `u + v * sqrt(2) > 0`. -/
def pos (x : QS2) : Prop :=
  let u := x.a.num * x.b.den
  let v := x.b.num * x.a.den
  ((0 : Int) ≤ u ∧ (0 : Int) ≤ v ∧ ((0 : Int) < u ∨ (0 : Int) < v)) ∨
  ((0 : Int) < u ∧ v < 0 ∧ 2 * (v * v) < u * u) ∨
  (u < 0 ∧ (0 : Int) < v ∧ u * u < 2 * (v * v))

def lt (x y : QS2) : Prop := pos (sub y x)

/-- Common-denominator representation `(u + v * sqrt(2)) / D`. -/
def ofCommon (u v D : Int) (hD : (0 : Int) < D) : QS2 :=
  ⟨⟨u, D, hD⟩, ⟨v, D, hD⟩⟩

end QS2

theorem qs2_eqv_refl (x : QS2) : QS2.eqv x x := ⟨rfl, rfl⟩

theorem qs2_eqv_symm {x y : QS2} (h : QS2.eqv x y) : QS2.eqv y x := ⟨h.1.symm, h.2.symm⟩

theorem qs2_eqv_trans {x y z : QS2} (hxy : QS2.eqv x y) (hyz : QS2.eqv y z) : QS2.eqv x z :=
  ⟨qfrac_eqv_trans hxy.1 hyz.1, qfrac_eqv_trans hxy.2 hyz.2⟩

theorem qs2_add_compat {x1 x2 y1 y2 : QS2} (hx : QS2.eqv x1 x2) (hy : QS2.eqv y1 y2) :
    QS2.eqv (QS2.add x1 y1) (QS2.add x2 y2) :=
  ⟨qfrac_add_compat hx.1 hy.1, qfrac_add_compat hx.2 hy.2⟩

theorem qs2_sub_compat {x1 x2 y1 y2 : QS2} (hx : QS2.eqv x1 x2) (hy : QS2.eqv y1 y2) :
    QS2.eqv (QS2.sub x1 y1) (QS2.sub x2 y2) :=
  ⟨qfrac_sub_compat hx.1 hy.1, qfrac_sub_compat hx.2 hy.2⟩

theorem qs2_mul_compat {x1 x2 y1 y2 : QS2} (hx : QS2.eqv x1 x2) (hy : QS2.eqv y1 y2) :
    QS2.eqv (QS2.mul x1 y1) (QS2.mul x2 y2) :=
  ⟨qfrac_add_compat (qfrac_mul_compat hx.1 hy.1)
      (qfrac_mul_compat (qfrac_eqv_refl (QFrac.ofInt 2)) (qfrac_mul_compat hx.2 hy.2)),
   qfrac_add_compat (qfrac_mul_compat hx.1 hy.2) (qfrac_mul_compat hx.2 hy.1)⟩

theorem qs2_sqrt2_sq : QS2.eqv (QS2.mul QS2.sqrt2 QS2.sqrt2) (QS2.ofInt 2) := ⟨rfl, rfl⟩

/-- Every `x : QS2` is equivalent to a single common-denominator element `(u + v * sqrt 2) / D`. -/
theorem qs2_eqv_common (x : QS2) :
    QS2.eqv x (QS2.ofCommon (x.a.num * x.b.den) (x.b.num * x.a.den)
      (x.a.den * x.b.den) (z_mul_pos x.a.den_pos x.b.den_pos)) := by
  constructor
  · change x.a.num * (x.a.den * x.b.den) = (x.a.num * x.b.den) * x.a.den
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.den] (a * (b * c)) ((a * c) * b) rfl
  · change x.b.num * (x.a.den * x.b.den) = (x.b.num * x.a.den) * x.b.den
    let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [x.b.num, x.a.den, x.b.den] (a * (b * c)) ((a * b) * c) rfl

/-- Nonzero elements of `Q(sqrt 2)` have strictly nonzero algebraic norm `a^2 - 2 b^2 != 0`. -/
theorem qs2_norm_ne_zero (x : QS2) (hx : ¬ QS2.eqv x QS2.zero) : (QS2.norm x).num ≠ 0 := by
  intro hzero
  have heqv : QFrac.eqv (QFrac.sq x.a) (QFrac.mul (QFrac.ofInt 2) (QFrac.sq x.b)) := by
    change (x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) +
        (-(2 * (x.b.num * x.b.num))) * (x.a.den * x.a.den) = 0 at hzero
    have hsub0 : (x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) -
        (2 * (x.b.num * x.b.num)) * (x.a.den * x.a.den) = 0 := by
      rw [z_sub_eq_add_neg, ← z_neg_mul]
      exact hzero
    exact z_eq_of_sub_eq_zero hsub0
  rcases qfrac_sq_eq_two_sq_zero x.a x.b heqv with ⟨ha0, hb0⟩
  apply hx
  constructor
  · change x.a.num * 1 = 0 * x.a.den
    rw [ha0, z_zero_mul, z_zero_mul]
  · change x.b.num * 1 = 0 * x.b.den
    rw [hb0, z_zero_mul, z_zero_mul]

/-- Constructive exact multiplicative inverse in `Q(sqrt 2)` (literal `[]` axioms). -/
def QS2.inv (x : QS2) (hx : ¬ QS2.eqv x QS2.zero) : QS2 :=
  let nInv := QFrac.inv (QS2.norm x) (qs2_norm_ne_zero x hx)
  ⟨QFrac.mul x.a nInv, QFrac.mul (QFrac.neg x.b) nInv⟩

theorem qs2_mul_conj_eqv_norm (x : QS2) :
    QS2.eqv (QS2.mul x (QS2.conj x)) (QS2.ofQFrac (QS2.norm x)) := by
  constructor
  · change ((x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) +
        (2 * (x.b.num * (-x.b.num))) * (x.a.den * x.a.den)) *
        ((x.a.den * x.a.den) * (1 * (x.b.den * x.b.den))) =
      ((x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) +
        (-(2 * (x.b.num * x.b.num))) * (x.a.den * x.a.den)) *
        ((x.a.den * x.a.den) * (1 * (x.b.den * x.b.den)))
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den]
      (((ea * ea) * (1 * (ed * ed)) + (2 * (ec * (-ec))) * (eb * eb)) *
        ((eb * eb) * (1 * (ed * ed))))
      (((ea * ea) * (1 * (ed * ed)) + (-(2 * (ec * ec))) * (eb * eb)) *
        ((eb * eb) * (1 * (ed * ed)))) rfl
  · change (x.a.num * (-x.b.num) * (x.b.den * x.a.den) +
        x.b.num * x.a.num * (x.a.den * x.b.den)) * 1 =
      0 * ((x.a.den * x.b.den) * (x.b.den * x.a.den))
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2; let ed := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den]
      ((ea * (-ec) * (ed * eb) + ec * ea * (eb * ed)) * 1)
      (0 * ((eb * ed) * (ed * eb))) rfl

/-- Exact constructive field inverse law `x * x^{-1} == 1` in `OrderedFieldQ2`. -/
theorem qs2_mul_inv_eqv_one (x : QS2) (hx : ¬ QS2.eqv x QS2.zero) :
    QS2.eqv (QS2.mul x (QS2.inv x hx)) QS2.one := by
  have hnorm_inv : QFrac.eqv (QFrac.mul (QS2.norm x) (QFrac.inv (QS2.norm x) (qs2_norm_ne_zero x hx))) QFrac.one :=
    qfrac_mul_inv_eqv_one (QS2.norm x) (qs2_norm_ne_zero x hx)
  let ni := QFrac.inv (QS2.norm x) (qs2_norm_ne_zero x hx)
  constructor
  · change (((x.a.num * (x.a.num * ni.num)) * (1 * (x.b.den * (x.b.den * ni.den))) +
        (2 * (x.b.num * ((-x.b.num) * ni.num))) * (x.a.den * (x.a.den * ni.den))) * 1) =
      1 * ((x.a.den * (x.a.den * ni.den)) * (1 * (x.b.den * (x.b.den * ni.den))))
    have hnorm_eq : ((x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) +
        (-(2 * (x.b.num * x.b.num))) * (x.a.den * x.a.den)) * ni.num =
        ((x.a.den * x.a.den) * (1 * (x.b.den * x.b.den))) * ni.den := by
      have h' : ((QS2.norm x).num * ni.num) * 1 = 1 * ((QS2.norm x).den * ni.den) := hnorm_inv
      rw [z_mul_one, z_one_mul] at h'
      exact h'
    have hfac : (((x.a.num * (x.a.num * ni.num)) * (1 * (x.b.den * (x.b.den * ni.den))) +
        (2 * (x.b.num * ((-x.b.num) * ni.num))) * (x.a.den * (x.a.den * ni.den))) * 1) =
        (((x.a.num * x.a.num) * (1 * (x.b.den * x.b.den)) +
          (-(2 * (x.b.num * x.b.num))) * (x.a.den * x.a.den)) * ni.num) * ni.den := by
      let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2
      let ed := ZExpr.var 3; let en := ZExpr.var 4; let ek := ZExpr.var 5
      exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den, ni.num, ni.den]
        (((ea * (ea * en)) * (1 * (ed * (ed * ek))) +
          (2 * (ec * ((-ec) * en))) * (eb * (eb * ek))) * 1)
        ((((ea * ea) * (1 * (ed * ed)) + (-(2 * (ec * ec))) * (eb * eb)) * en) * ek) rfl
    rw [hfac, hnorm_eq]
    let eb := ZExpr.var 0; let ed := ZExpr.var 1; let ek := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [x.a.den, x.b.den, ni.den]
      ((((eb * eb) * (1 * (ed * ed))) * ek) * ek)
      (1 * ((eb * (eb * ek)) * (1 * (ed * (ed * ek))))) rfl
  · change ((x.a.num * ((-x.b.num) * ni.num)) * (x.b.den * (x.a.den * ni.den)) +
        (x.b.num * (x.a.num * ni.num)) * (x.a.den * (x.b.den * ni.den))) * 1 =
      0 * ((x.a.den * (x.b.den * ni.den)) * (x.b.den * (x.a.den * ni.den)))
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2
    let ed := ZExpr.var 3; let en := ZExpr.var 4; let ek := ZExpr.var 5
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den, ni.num, ni.den]
      (((ea * ((-ec) * en)) * (ed * (eb * ek)) + (ec * (ea * en)) * (eb * (ed * ek))) * 1)
      (0 * ((eb * (ed * ek)) * (ed * (eb * ek)))) rfl

theorem qs2_add_comm (x y : QS2) : QS2.eqv (QS2.add x y) (QS2.add y x) :=
  ⟨qfrac_add_comm x.a y.a, qfrac_add_comm x.b y.b⟩

theorem qs2_mul_comm (x y : QS2) : QS2.eqv (QS2.mul x y) (QS2.mul y x) := by
  constructor
  · change ((x.a.num * y.a.num) * (1 * (x.b.den * y.b.den)) +
        (2 * (x.b.num * y.b.num)) * (x.a.den * y.a.den)) *
        ((y.a.den * x.a.den) * (1 * (y.b.den * x.b.den))) =
      ((y.a.num * x.a.num) * (1 * (y.b.den * x.b.den)) +
        (2 * (y.b.num * x.b.num)) * (y.a.den * x.a.den)) *
        ((x.a.den * y.a.den) * (1 * (x.b.den * y.b.den)))
    let a1 := ZExpr.var 0; let b1 := ZExpr.var 1; let c1 := ZExpr.var 2; let d1 := ZExpr.var 3
    let a2 := ZExpr.var 4; let b2 := ZExpr.var 5; let c2 := ZExpr.var 6; let d2 := ZExpr.var 7
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den, y.a.num, y.a.den, y.b.num, y.b.den]
      (((a1 * a2) * (1 * (d1 * d2)) + (2 * (c1 * c2)) * (b1 * b2)) * ((b2 * b1) * (1 * (d2 * d1))))
      (((a2 * a1) * (1 * (d2 * d1)) + (2 * (c2 * c1)) * (b2 * b1)) * ((b1 * b2) * (1 * (d1 * d2)))) rfl
  · change ((x.a.num * y.b.num) * (x.b.den * y.a.den) +
        (x.b.num * y.a.num) * (x.a.den * y.b.den)) *
        ((y.a.den * x.b.den) * (y.b.den * x.a.den)) =
      ((y.a.num * x.b.num) * (y.b.den * x.a.den) +
        (y.b.num * x.a.num) * (y.a.den * x.b.den)) *
        ((x.a.den * y.b.den) * (x.b.den * y.a.den))
    let a1 := ZExpr.var 0; let b1 := ZExpr.var 1; let c1 := ZExpr.var 2; let d1 := ZExpr.var 3
    let a2 := ZExpr.var 4; let b2 := ZExpr.var 5; let c2 := ZExpr.var 6; let d2 := ZExpr.var 7
    exact zpoly_eq_of_znorm_eq [x.a.num, x.a.den, x.b.num, x.b.den, y.a.num, y.a.den, y.b.num, y.b.den]
      (((a1 * c2) * (d1 * b2) + (c1 * a2) * (b1 * d2)) * ((b2 * d1) * (d2 * b1)))
      (((a2 * c1) * (d2 * b1) + (c2 * a1) * (b2 * d1)) * ((b1 * d2) * (d1 * b2))) rfl

/-- Constructive trichotomy on `OrderedFieldQ2` (`x > 0 ∨ x == 0 ∨ -x > 0`, zero Choice). -/
theorem qs2_trichotomy (x : QS2) : QS2.pos x ∨ QS2.eqv x QS2.zero ∨ QS2.pos (QS2.neg x) := by
  have hneg_u : (QS2.neg x).a.num * (QS2.neg x).b.den = -(x.a.num * x.b.den) := z_neg_mul x.a.num x.b.den
  have hneg_v : (QS2.neg x).b.num * (QS2.neg x).a.den = -(x.b.num * x.a.den) := z_neg_mul x.b.num x.a.den
  rcases z_trichotomy (x.a.num * x.b.den) with hu_pos | hu_zero | hu_neg
  · rcases z_trichotomy (x.b.num * x.a.den) with hv_pos | hv_zero | hv_neg
    · exact Or.inl (Or.inl ⟨z_le_of_lt hu_pos, z_le_of_lt hv_pos, Or.inl hu_pos⟩)
    · exact Or.inl (Or.inl ⟨z_le_of_lt hu_pos, by
        show (0 : Int) ≤ x.b.num * x.a.den; rw [hv_zero]; exact z_nonneg_ofNat 0, Or.inl hu_pos⟩)
    · rcases z_trichotomy ((x.a.num * x.b.den) * (x.a.num * x.b.den) -
          2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den))) with hd_pos | hd_zero | hd_neg
      · exact Or.inl (Or.inr (Or.inl ⟨hu_pos, hv_neg, z_lt_of_sub_pos hd_pos⟩))
      · have hsq := z_eq_of_sub_eq_zero hd_zero
        rcases int_sq_eq_two_sq_zero (x.a.num * x.b.den) (x.b.num * x.a.den) hsq with ⟨hu0, _⟩
        rw [hu0] at hu_pos
        exact False.elim (z_lt_irrefl 0 hu_pos)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        show (QS2.neg x).a.num * (QS2.neg x).b.den < 0 ∧
          (0 : Int) < (QS2.neg x).b.num * (QS2.neg x).a.den ∧
          ((QS2.neg x).a.num * (QS2.neg x).b.den) * ((QS2.neg x).a.num * (QS2.neg x).b.den) <
            2 * (((QS2.neg x).b.num * (QS2.neg x).a.den) * ((QS2.neg x).b.num * (QS2.neg x).a.den))
        rw [hneg_u, hneg_v]
        refine ⟨z_neg_lt_zero_of_pos hu_pos, z_neg_pos_of_neg hv_neg, ?_⟩
        have hsq_u : (-(x.a.num * x.b.den)) * (-(x.a.num * x.b.den)) =
            (x.a.num * x.b.den) * (x.a.num * x.b.den) := by rw [z_neg_mul, z_mul_neg, z_neg_neg]
        have hsq_v : (-(x.b.num * x.a.den)) * (-(x.b.num * x.a.den)) =
            (x.b.num * x.a.den) * (x.b.num * x.a.den) := by rw [z_neg_mul, z_mul_neg, z_neg_neg]
        rw [hsq_u, hsq_v]
        have hpos : (0 : Int) < 2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) -
            (x.a.num * x.b.den) * (x.a.num * x.b.den) := by
          have h1 : -((x.a.num * x.b.den) * (x.a.num * x.b.den) -
              2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den))) =
              2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) -
              (x.a.num * x.b.den) * (x.a.num * x.b.den) := by
            let ea := ZExpr.var 0; let eb := ZExpr.var 1
            exact zpoly_eq_of_znorm_eq
              [(x.a.num * x.b.den) * (x.a.num * x.b.den),
               2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den))]
              (-(ea - eb)) (eb - ea) rfl
          rw [← h1]
          exact z_neg_pos_of_neg hd_neg
        exact z_lt_of_sub_pos hpos
  · rcases z_trichotomy (x.b.num * x.a.den) with hv_pos | hv_zero | hv_neg
    · exact Or.inl (Or.inl ⟨by
        show (0 : Int) ≤ x.a.num * x.b.den; rw [hu_zero]; exact z_nonneg_ofNat 0,
        z_le_of_lt hv_pos, Or.inr hv_pos⟩)
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · have ha0 : x.a.num = 0 := by
          rcases z_mul_eq_zero hu_zero with h0 | hd0
          · exact h0
          · exact False.elim (z_ne_zero_of_pos x.b.den_pos hd0)
        change x.a.num * 1 = 0 * x.a.den
        rw [ha0, z_zero_mul, z_zero_mul]
      · have hb0 : x.b.num = 0 := by
          rcases z_mul_eq_zero hv_zero with h0 | hd0
          · exact h0
          · exact False.elim (z_ne_zero_of_pos x.a.den_pos hd0)
        change x.b.num * 1 = 0 * x.b.den
        rw [hb0, z_zero_mul, z_zero_mul]
    · refine Or.inr (Or.inr (Or.inl ?_))
      show (0 : Int) ≤ (QS2.neg x).a.num * (QS2.neg x).b.den ∧
        (0 : Int) ≤ (QS2.neg x).b.num * (QS2.neg x).a.den ∧
        ((0 : Int) < (QS2.neg x).a.num * (QS2.neg x).b.den ∨
         (0 : Int) < (QS2.neg x).b.num * (QS2.neg x).a.den)
      rw [hneg_u, hneg_v, hu_zero]
      exact ⟨z_nonneg_ofNat 0, z_le_of_lt (z_neg_pos_of_neg hv_neg), Or.inr (z_neg_pos_of_neg hv_neg)⟩
  · rcases z_trichotomy (x.b.num * x.a.den) with hv_pos | hv_zero | hv_neg
    · rcases z_trichotomy (2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) -
          (x.a.num * x.b.den) * (x.a.num * x.b.den)) with hd_pos | hd_zero | hd_neg
      · exact Or.inl (Or.inr (Or.inr ⟨hu_neg, hv_pos, z_lt_of_sub_pos hd_pos⟩))
      · have hsq := (z_eq_of_sub_eq_zero hd_zero).symm
        rcases int_sq_eq_two_sq_zero (x.a.num * x.b.den) (x.b.num * x.a.den) hsq with ⟨hu0, _⟩
        rw [hu0] at hu_neg
        exact False.elim (z_lt_irrefl 0 hu_neg)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        show (0 : Int) < (QS2.neg x).a.num * (QS2.neg x).b.den ∧
          (QS2.neg x).b.num * (QS2.neg x).a.den < 0 ∧
          2 * (((QS2.neg x).b.num * (QS2.neg x).a.den) * ((QS2.neg x).b.num * (QS2.neg x).a.den)) <
            ((QS2.neg x).a.num * (QS2.neg x).b.den) * ((QS2.neg x).a.num * (QS2.neg x).b.den)
        rw [hneg_u, hneg_v]
        refine ⟨z_neg_pos_of_neg hu_neg, z_neg_lt_zero_of_pos hv_pos, ?_⟩
        have hsq_u : (-(x.a.num * x.b.den)) * (-(x.a.num * x.b.den)) =
            (x.a.num * x.b.den) * (x.a.num * x.b.den) := by rw [z_neg_mul, z_mul_neg, z_neg_neg]
        have hsq_v : (-(x.b.num * x.a.den)) * (-(x.b.num * x.a.den)) =
            (x.b.num * x.a.den) * (x.b.num * x.a.den) := by rw [z_neg_mul, z_mul_neg, z_neg_neg]
        rw [hsq_u, hsq_v]
        have hpos : (0 : Int) < (x.a.num * x.b.den) * (x.a.num * x.b.den) -
            2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) := by
          have h1 : -(2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) -
              (x.a.num * x.b.den) * (x.a.num * x.b.den)) =
              (x.a.num * x.b.den) * (x.a.num * x.b.den) -
              2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)) := by
            let ea := ZExpr.var 0; let eb := ZExpr.var 1
            exact zpoly_eq_of_znorm_eq
              [2 * ((x.b.num * x.a.den) * (x.b.num * x.a.den)),
               (x.a.num * x.b.den) * (x.a.num * x.b.den)]
              (-(ea - eb)) (eb - ea) rfl
          rw [← h1]
          exact z_neg_pos_of_neg hd_neg
        exact z_lt_of_sub_pos hpos
    · refine Or.inr (Or.inr (Or.inl ?_))
      show (0 : Int) ≤ (QS2.neg x).a.num * (QS2.neg x).b.den ∧
        (0 : Int) ≤ (QS2.neg x).b.num * (QS2.neg x).a.den ∧
        ((0 : Int) < (QS2.neg x).a.num * (QS2.neg x).b.den ∨
         (0 : Int) < (QS2.neg x).b.num * (QS2.neg x).a.den)
      rw [hneg_u, hneg_v, hv_zero]
      exact ⟨z_le_of_lt (z_neg_pos_of_neg hu_neg), z_nonneg_ofNat 0, Or.inl (z_neg_pos_of_neg hu_neg)⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      show (0 : Int) ≤ (QS2.neg x).a.num * (QS2.neg x).b.den ∧
        (0 : Int) ≤ (QS2.neg x).b.num * (QS2.neg x).a.den ∧
        ((0 : Int) < (QS2.neg x).a.num * (QS2.neg x).b.den ∨
         (0 : Int) < (QS2.neg x).b.num * (QS2.neg x).a.den)
      rw [hneg_u, hneg_v]
      exact ⟨z_le_of_lt (z_neg_pos_of_neg hu_neg), z_le_of_lt (z_neg_pos_of_neg hv_neg),
        Or.inl (z_neg_pos_of_neg hu_neg)⟩

-- ============================================================================
-- 4. Nine Chapters 9.16 (`gougu` Incircle) & Silver Ratio `t* = 2 - sqrt(2)`
-- ============================================================================

/-- Concrete *Nine Chapters* 9.16 witness (`a = 8, b = 15, c = 17 -> d = 6`). -/
theorem nine_chapters_9_16_witness :
    (8 : Int) * 8 + 15 * 15 = 17 * 17 ∧
    (8 : Int) + 15 - 17 = 6 ∧
    2 * 8 * 15 = 6 * (8 + 15 + 17) :=
  ⟨rfl, rfl, rfl⟩

/-- Universal *Nine Chapters* 9.16 / Liu Hui right-triangle inscribed circle identity:
    whenever `a^2 + b^2 = c^2`, `(a + b - c)(a + b + c) = 2 a b`, hence `d = 2r = a + b - c`. -/
theorem nine_chapters_incircle_universal (a b c : Int) (hpyth : a * a + b * b = c * c) :
    (a + b - c) * (a + b + c) = 2 * a * b := by
  have hid : (a + b - c) * (a + b + c) = (a * a + b * b - c * c) + 2 * a * b := by
    let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [a, b, c]
      ((ea + eb - ec) * (ea + eb + ec))
      ((ea * ea + eb * eb - ec * ec) + 2 * ea * eb) rfl
  rw [hid, hpyth, z_sub_eq_add_neg, z_add_right_neg, z_zero_add]

/-- Silver ratio inradius `r = sqrt(2) - 1` (`incentre-lattices#113` `qsSilverR`). -/
def qsSilverR : QS2 := ⟨QFrac.ofInt (-1), QFrac.ofInt 1⟩

/-- Silver ratio barycentric apex dot `t* = 2 - sqrt(2)` (`incentre-lattices#113` `qsApexC`). -/
def qsApexC : QS2 := ⟨QFrac.ofInt 2, QFrac.ofInt (-1)⟩

/-- `CaB6` minimax optimum `(sqrt(2) - 1) / 2` (`incentre-lattices#113` `qsHalfStar`). -/
def qsHalfStar : QS2 := ⟨⟨-1, 2, z_pos_ofNat_succ 1⟩, ⟨1, 2, z_pos_ofNat_succ 1⟩⟩

/-- Minimal polynomial of `t* = 2 - sqrt(2)`: `t*^2 - 4*t* + 2 = 0`. -/
theorem qsApexC_minpoly :
    QS2.eqv (QS2.add (QS2.sub (QS2.mul qsApexC qsApexC) (QS2.mul (QS2.ofInt 4) qsApexC)) (QS2.ofInt 2))
      QS2.zero :=
  ⟨rfl, rfl⟩

/-- Minimal polynomial of `r = sqrt(2) - 1`: `r^2 + 2*r - 1 = 0`. -/
theorem qsSilverR_minpoly :
    QS2.eqv (QS2.sub (QS2.add (QS2.mul qsSilverR qsSilverR) (QS2.mul (QS2.ofInt 2) qsSilverR)) QS2.one)
      QS2.zero :=
  ⟨rfl, rfl⟩

/-- Exact *Nine Chapters* 9.16 applied in `Q(sqrt 2)` to the incentre square diagonal triangle
    (`a = sqrt(2), b = sqrt(2), c = 2`):
    `a^2 + b^2 = c^2`, Liu Hui form `a + b - c = 2 * qsSilverR`, cleared Nine Chapters form
    `(2 * qsSilverR) * (a + b + c) = 2 * a * b`, `t* + r = 1`, `t* - r = r^2`, `t* = sqrt(2) * r`,
    and `2 * qsHalfStar = qsSilverR`. -/
theorem nine_chapters_diagonal_triangle_silver :
    let a := QS2.sqrt2
    let b := QS2.sqrt2
    let c := QS2.ofInt 2
    let d := QS2.mul (QS2.ofInt 2) qsSilverR
    QS2.eqv (QS2.add (QS2.mul a a) (QS2.mul b b)) (QS2.mul c c) ∧
    QS2.eqv (QS2.sub (QS2.add a b) c) d ∧
    QS2.eqv (QS2.mul d (QS2.add (QS2.add a b) c)) (QS2.mul (QS2.ofInt 2) (QS2.mul a b)) ∧
    QS2.eqv (QS2.add qsApexC qsSilverR) QS2.one ∧
    QS2.eqv (QS2.sub qsApexC qsSilverR) (QS2.mul qsSilverR qsSilverR) ∧
    QS2.eqv qsApexC (QS2.mul QS2.sqrt2 qsSilverR) ∧
    QS2.eqv (QS2.mul (QS2.ofInt 2) qsHalfStar) qsSilverR :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Strict order chain in `OrderedFieldQ2`: `0 < qsSilverR < qsApexC < 1`. -/
theorem silver_ratio_strict_order :
    QS2.pos qsSilverR ∧ QS2.lt qsSilverR qsApexC ∧ QS2.lt qsApexC QS2.one := by
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨z_neg_lt_zero_of_pos (z_pos_ofNat_succ 0),
      z_pos_ofNat_succ 0, Int.NonNeg.mk 0⟩)
  · exact Or.inr (Or.inl ⟨z_pos_ofNat_succ 2,
      z_neg_lt_zero_of_pos (z_pos_ofNat_succ 1), Int.NonNeg.mk 0⟩)
  · exact Or.inr (Or.inr ⟨z_neg_lt_zero_of_pos (z_pos_ofNat_succ 0),
      z_pos_ofNat_succ 0, Int.NonNeg.mk 0⟩)

-- ============================================================================
-- 5. Universal Descartes-Soddy-Gosset Tangent-Sphere Identity `(n+1)(r+1)^2 = 2n`
-- ============================================================================

private def tangentDescartesPair : ZExpr × ZExpr :=
  let en := ZExpr.var 0; let er := ZExpr.var 1
  (((en + 1) * er + 1) * ((en + 1) * er + 1) - en * ((en + 1) * (er * er) + 1),
   (en + 1) * ((er + 1) * (er + 1)) - 2 * en)

/-- Universal integer Descartes-Soddy-Gosset reduction for ALL dimensions `n` and radii `r`:
    clearing denominator `r^2` from `((n+1) + 1/r)^2 - n * ((n+1) + 1/r^2)` gives identically
    `(n + 1) * (r + 1)^2 - 2 * n`. -/
theorem tangent_sphere_descartes_reduction (n r : Int) :
    ((n + 1) * r + 1) * ((n + 1) * r + 1) - n * ((n + 1) * (r * r) + 1) =
      (n + 1) * ((r + 1) * (r + 1)) - 2 * n :=
  zpoly_eq_of_znorm_eq [n, r] tangentDescartesPair.1 tangentDescartesPair.2 rfl

private theorem qs2_ofCommon_mul_int (k u v D : Int) (hD : (0 : Int) < D) :
    QS2.eqv (QS2.mul (QS2.ofInt k) (QS2.ofCommon u v D hD))
      (QS2.ofCommon (k * u) (k * v) D hD) := by
  constructor
  · change ((k * u) * (1 * (1 * D)) + (2 * (0 * v)) * (1 * D)) * D =
      (k * u) * ((1 * D) * (1 * (1 * D)))
    let ek := ZExpr.var 0; let eu := ZExpr.var 1; let ev := ZExpr.var 2; let eD := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [k, u, v, D]
      (((ek * eu) * (1 * (1 * eD)) + (2 * (0 * ev)) * (1 * eD)) * eD)
      ((ek * eu) * ((1 * eD) * (1 * (1 * eD)))) rfl
  · change ((k * v) * (1 * D) + (0 * u) * (1 * D)) * D =
      (k * v) * ((1 * D) * (1 * D))
    let ek := ZExpr.var 0; let eu := ZExpr.var 1; let ev := ZExpr.var 2; let eD := ZExpr.var 3
    exact zpoly_eq_of_znorm_eq [k, u, v, D]
      (((ek * ev) * (1 * eD) + (0 * eu) * (1 * eD)) * eD)
      ((ek * ev) * ((1 * eD) * (1 * eD))) rfl

private theorem qs2_ofCommon_add_int (u v D k : Int) (hD : (0 : Int) < D) :
    QS2.eqv (QS2.add (QS2.ofCommon u v D hD) (QS2.ofInt k))
      (QS2.ofCommon (u + k * D) v D hD) := by
  constructor
  · change (u * 1 + k * D) * D = (u + k * D) * (D * 1)
    let eu := ZExpr.var 0; let eD := ZExpr.var 1; let ek := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [u, D, k] ((eu * 1 + ek * eD) * eD) ((eu + ek * eD) * (eD * 1)) rfl
  · change (v * 1 + 0 * D) * D = v * (D * 1)
    let ev := ZExpr.var 0; let eD := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [v, D] ((ev * 1 + 0 * eD) * eD) (ev * (eD * 1)) rfl

private theorem qs2_ofCommon_sq (u v D : Int) (hD : (0 : Int) < D) :
    QS2.eqv (QS2.mul (QS2.ofCommon u v D hD) (QS2.ofCommon u v D hD))
      (QS2.ofCommon (u * u + 2 * (v * v)) (2 * u * v) (D * D) (z_mul_pos hD hD)) := by
  constructor
  · change ((u * u) * (1 * (D * D)) + (2 * (v * v)) * (D * D)) * (D * D) =
      (u * u + 2 * (v * v)) * ((D * D) * (1 * (D * D)))
    let eu := ZExpr.var 0; let ev := ZExpr.var 1; let eD := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [u, v, D]
      (((eu * eu) * (1 * (eD * eD)) + (2 * (ev * ev)) * (eD * eD)) * (eD * eD))
      ((eu * eu + 2 * (ev * ev)) * ((eD * eD) * (1 * (eD * eD)))) rfl
  · change ((u * v) * (D * D) + (v * u) * (D * D)) * (D * D) =
      (2 * u * v) * ((D * D) * (D * D))
    let eu := ZExpr.var 0; let ev := ZExpr.var 1; let eD := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [u, v, D]
      (((eu * ev) * (eD * eD) + (ev * eu) * (eD * eD)) * (eD * eD))
      ((2 * eu * ev) * ((eD * eD) * (eD * eD))) rfl

private theorem qs2_ofCommon_sub_same_den (u1 v1 u2 v2 D : Int) (hD : (0 : Int) < D) :
    QS2.eqv (QS2.sub (QS2.ofCommon u1 v1 D hD) (QS2.ofCommon u2 v2 D hD))
      (QS2.ofCommon (u1 - u2) (v1 - v2) D hD) := by
  constructor
  · change (u1 * D + (-u2) * D) * D = (u1 - u2) * (D * D)
    let a := ZExpr.var 0; let b := ZExpr.var 1; let eD := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [u1, u2, D] ((a * eD + (-b) * eD) * eD) ((a - b) * (eD * eD)) rfl
  · change (v1 * D + (-v2) * D) * D = (v1 - v2) * (D * D)
    let a := ZExpr.var 0; let b := ZExpr.var 1; let eD := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [v1, v2, D] ((a * eD + (-b) * eD) * eD) ((a - b) * (eD * eD)) rfl

private theorem qs2_ofCommon_sub_int (u v D k : Int) (hD : (0 : Int) < D) :
    QS2.eqv (QS2.sub (QS2.ofCommon u v D hD) (QS2.ofInt k))
      (QS2.ofCommon (u - k * D) v D hD) := by
  constructor
  · change (u * 1 + (-k) * D) * D = (u - k * D) * (D * 1)
    let eu := ZExpr.var 0; let eD := ZExpr.var 1; let ek := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [u, D, k] ((eu * 1 + (-ek) * eD) * eD) ((eu - ek * eD) * (eD * 1)) rfl
  · change (v * 1 + (-0) * D) * D = v * (D * 1)
    let ev := ZExpr.var 0; let eD := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [v, D] ((ev * 1 + (-0) * eD) * eD) (ev * (eD * 1)) rfl

private def tangentQS2PairA : ZExpr × ZExpr :=
  let en := ZExpr.var 0; let eu := ZExpr.var 1; let ev := ZExpr.var 2; let eD := ZExpr.var 3
  ((((en + 1) * eu + 1 * eD) * ((en + 1) * eu + 1 * eD) +
    2 * (((en + 1) * ev) * ((en + 1) * ev))) -
   en * ((en + 1) * (eu * eu + 2 * (ev * ev)) + 1 * (eD * eD)),
   (en + 1) * ((eu + 1 * eD) * (eu + 1 * eD) + 2 * (ev * ev)) - (2 * en) * (eD * eD))

private def tangentQS2PairB : ZExpr × ZExpr :=
  let en := ZExpr.var 0; let eu := ZExpr.var 1; let ev := ZExpr.var 2; let eD := ZExpr.var 3
  ((2 * ((en + 1) * eu + 1 * eD) * ((en + 1) * ev)) - en * ((en + 1) * (2 * eu * ev)),
   (en + 1) * (2 * (eu + 1 * eD) * ev))

/-- Universal `Q(sqrt 2)` Descartes-Soddy-Gosset reduction for ALL `n : Int` and ALL `r : QS2`. -/
theorem tangent_sphere_qs2_reduction (n : Int) (r : QS2) :
    let lhs := QS2.sub
      (QS2.mul (QS2.add (QS2.mul (QS2.ofInt (n + 1)) r) QS2.one)
               (QS2.add (QS2.mul (QS2.ofInt (n + 1)) r) QS2.one))
      (QS2.mul (QS2.ofInt n) (QS2.add (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul r r)) QS2.one))
    let rhs := QS2.sub
      (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul (QS2.add r QS2.one) (QS2.add r QS2.one)))
      (QS2.ofInt (2 * n))
    QS2.eqv lhs rhs := by
  let u := r.a.num * r.b.den
  let v := r.b.num * r.a.den
  let D := r.a.den * r.b.den
  let hD : (0 : Int) < D := z_mul_pos r.a.den_pos r.b.den_pos
  let hD2 : (0 : Int) < D * D := z_mul_pos hD hD
  let rc := QS2.ofCommon u v D hD
  have hrc : QS2.eqv r rc := qs2_eqv_common r
  -- Step 1: reduce `((n+1)*r + 1)^2` to common denominator `D^2`
  have h1 : QS2.eqv (QS2.add (QS2.mul (QS2.ofInt (n + 1)) r) QS2.one)
      (QS2.ofCommon ((n + 1) * u + 1 * D) ((n + 1) * v) D hD) :=
    qs2_eqv_trans
      (qs2_add_compat (qs2_eqv_trans (qs2_mul_compat (qs2_eqv_refl _) hrc)
        (qs2_ofCommon_mul_int (n + 1) u v D hD)) (qs2_eqv_refl _))
      (qs2_ofCommon_add_int ((n + 1) * u) ((n + 1) * v) D 1 hD)
  have ht1 : QS2.eqv
      (QS2.mul (QS2.add (QS2.mul (QS2.ofInt (n + 1)) r) QS2.one)
               (QS2.add (QS2.mul (QS2.ofInt (n + 1)) r) QS2.one))
      (QS2.ofCommon
        (((n + 1) * u + 1 * D) * ((n + 1) * u + 1 * D) + 2 * (((n + 1) * v) * ((n + 1) * v)))
        (2 * ((n + 1) * u + 1 * D) * ((n + 1) * v)) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat h1 h1) (qs2_ofCommon_sq _ _ D hD)
  -- Step 2: reduce `n * ((n+1)*r^2 + 1)` to common denominator `D^2`
  have hrr : QS2.eqv (QS2.mul r r)
      (QS2.ofCommon (u * u + 2 * (v * v)) (2 * u * v) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat hrc hrc) (qs2_ofCommon_sq u v D hD)
  have hnrr : QS2.eqv (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul r r))
      (QS2.ofCommon ((n + 1) * (u * u + 2 * (v * v))) ((n + 1) * (2 * u * v)) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat (qs2_eqv_refl _) hrr)
      (qs2_ofCommon_mul_int (n + 1) _ _ (D * D) hD2)
  have hnrr1 : QS2.eqv (QS2.add (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul r r)) QS2.one)
      (QS2.ofCommon ((n + 1) * (u * u + 2 * (v * v)) + 1 * (D * D))
        ((n + 1) * (2 * u * v)) (D * D) hD2) :=
    qs2_eqv_trans (qs2_add_compat hnrr (qs2_eqv_refl _))
      (qs2_ofCommon_add_int _ _ (D * D) 1 hD2)
  have ht2 : QS2.eqv (QS2.mul (QS2.ofInt n) (QS2.add (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul r r)) QS2.one))
      (QS2.ofCommon (n * ((n + 1) * (u * u + 2 * (v * v)) + 1 * (D * D)))
        (n * ((n + 1) * (2 * u * v))) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat (qs2_eqv_refl _) hnrr1)
      (qs2_ofCommon_mul_int n _ _ (D * D) hD2)
  have hlhs := qs2_eqv_trans (qs2_sub_compat ht1 ht2) (qs2_ofCommon_sub_same_den _ _ _ _ (D * D) hD2)
  -- Step 3: reduce `(n+1) * (r + 1)^2 - 2n` to common denominator `D^2`
  have hr1 : QS2.eqv (QS2.add r QS2.one) (QS2.ofCommon (u + 1 * D) v D hD) :=
    qs2_eqv_trans (qs2_add_compat hrc (qs2_eqv_refl _)) (qs2_ofCommon_add_int u v D 1 hD)
  have hr1sq : QS2.eqv (QS2.mul (QS2.add r QS2.one) (QS2.add r QS2.one))
      (QS2.ofCommon ((u + 1 * D) * (u + 1 * D) + 2 * (v * v)) (2 * (u + 1 * D) * v) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat hr1 hr1) (qs2_ofCommon_sq _ _ D hD)
  have hnr1sq : QS2.eqv (QS2.mul (QS2.ofInt (n + 1)) (QS2.mul (QS2.add r QS2.one) (QS2.add r QS2.one)))
      (QS2.ofCommon ((n + 1) * ((u + 1 * D) * (u + 1 * D) + 2 * (v * v)))
        ((n + 1) * (2 * (u + 1 * D) * v)) (D * D) hD2) :=
    qs2_eqv_trans (qs2_mul_compat (qs2_eqv_refl _) hr1sq)
      (qs2_ofCommon_mul_int (n + 1) _ _ (D * D) hD2)
  have hrhs := qs2_eqv_trans (qs2_sub_compat hnr1sq (qs2_eqv_refl _))
      (qs2_ofCommon_sub_int _ _ (D * D) (2 * n) hD2)
  -- Step 4: compare the two `ofCommon _ _ (D*D)` numerators via tiny degree-4 `zpoly_eq_of_znorm_eq`!
  have hmid : QS2.eqv
      (QS2.ofCommon
        ((((n + 1) * u + 1 * D) * ((n + 1) * u + 1 * D) + 2 * (((n + 1) * v) * ((n + 1) * v))) -
         n * ((n + 1) * (u * u + 2 * (v * v)) + 1 * (D * D)))
        ((2 * ((n + 1) * u + 1 * D) * ((n + 1) * v)) - n * ((n + 1) * (2 * u * v))) (D * D) hD2)
      (QS2.ofCommon
        ((n + 1) * ((u + 1 * D) * (u + 1 * D) + 2 * (v * v)) - (2 * n) * (D * D))
        ((n + 1) * (2 * (u + 1 * D) * v)) (D * D) hD2) := by
    have ha :
        (((n + 1) * u + 1 * D) * ((n + 1) * u + 1 * D) + 2 * (((n + 1) * v) * ((n + 1) * v))) -
         n * ((n + 1) * (u * u + 2 * (v * v)) + 1 * (D * D)) =
        (n + 1) * ((u + 1 * D) * (u + 1 * D) + 2 * (v * v)) - (2 * n) * (D * D) :=
      zpoly_eq_of_znorm_eq [n, u, v, D] tangentQS2PairA.1 tangentQS2PairA.2 rfl
    have hb :
        (2 * ((n + 1) * u + 1 * D) * ((n + 1) * v)) - n * ((n + 1) * (2 * u * v)) =
        (n + 1) * (2 * (u + 1 * D) * v) :=
      zpoly_eq_of_znorm_eq [n, u, v, D] tangentQS2PairB.1 tangentQS2PairB.2 rfl
    constructor
    · exact congrArg (fun x => x * (D * D)) ha
    · exact congrArg (fun x => x * (D * D)) hb
  exact qs2_eqv_trans hlhs (qs2_eqv_trans hmid (qs2_eqv_symm hrhs))

/-- Universal strict finite-dimension ceiling: for ALL `n >= 1`, any solution `(n+1)(r+1)^2 = 2n`
    satisfies `(r + 1)^2 < 2` (in cleared integer form `(num + den)^2 < 2 * den^2`), proving the
    simplex tangent-sphere hole radius approaches `qsSilverR = sqrt(2) - 1` strictly from below. -/
theorem tangent_sphere_strictly_below_silver_int (n num den : Int)
    (hn : (1 : Int) ≤ n) (hden : (0 : Int) < den)
    (heq : (n + 1) * ((num + den) * (num + den)) = 2 * n * (den * den)) :
    (num + den) * (num + den) < 2 * (den * den) := by
  have hn1_pos : (0 : Int) < n + 1 := by
    have hrewrite : n + 1 = (2 : Int) + (n - 1) := by
      let en := ZExpr.var 0
      exact zpoly_eq_of_znorm_eq [n] (en + 1) (2 + (en - 1)) rfl
    rw [hrewrite]
    have hnn : (0 : Int) ≤ n - 1 := by
      change Int.NonNeg ((n - 1) - 0)
      have hsub0 : (n - 1) - 0 = n - 1 := by rw [z_sub_eq_add_neg]; exact z_add_zero (n - 1)
      rw [hsub0]
      exact hn
    exact z_add_pos_nonneg (z_pos_ofNat_succ 1) hnn
  have hdiff : (n + 1) * (2 * (den * den) - (num + den) * (num + den)) = 2 * (den * den) := by
    rw [z_mul_sub, heq]
    let en := ZExpr.var 0; let ed := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [n, den]
      ((en + 1) * (2 * (ed * ed)) - 2 * en * (ed * ed)) (2 * (ed * ed)) rfl
  have h2den2_pos : (0 : Int) < 2 * (den * den) :=
    z_mul_pos (z_pos_ofNat_succ 1) (z_mul_pos hden hden)
  have hfactor_pos : (0 : Int) < 2 * (den * den) - (num + den) * (num + den) := by
    rcases z_trichotomy (2 * (den * den) - (num + den) * (num + den)) with hpos | hzero | hneg
    · exact hpos
    · rw [hzero, z_mul_zero] at hdiff
      rw [← hdiff] at h2den2_pos
      exact False.elim (z_lt_irrefl 0 h2den2_pos)
    · have hprod_neg : (n + 1) * (2 * (den * den) - (num + den) * (num + den)) < 0 := by
        rw [z_mul_comm]
        exact z_mul_neg_of_neg_of_pos hneg hn1_pos
      rw [hdiff] at hprod_neg
      exact False.elim (z_lt_irrefl 0 (z_lt_trans h2den2_pos hprod_neg))
  exact z_lt_of_sub_pos hfactor_pos

/-- Exact `n = 8` checkerboard tangent-sphere rational witness (`r = 1/3`, `9 * (4/3)^2 = 16`). -/
theorem tangent_sphere_n8_exact_third :
    let r8 : QFrac := ⟨1, 3, z_pos_ofNat_succ 2⟩
    let r8p1 := QFrac.add r8 QFrac.one
    QFrac.eqv (QFrac.mul (QFrac.ofInt 9) (QFrac.sq r8p1)) (QFrac.ofInt 16) :=
  rfl

/-- Exact cross-polytope / cube-hole limit (`n -> inf`): `(qsSilverR + 1)^2 == 2`. -/
theorem tangent_sphere_cross_polytope_limit :
    QS2.eqv (QS2.mul (QS2.add qsSilverR QS2.one) (QS2.add qsSilverR QS2.one)) (QS2.ofInt 2) :=
  ⟨rfl, rfl⟩

/-- Exact chemistry simplex bracket witnesses (`incentre-lattices/research/2-chemistry.md`):
    `n = 2` (`0.1547`), `n = 3` (`0.2247`), `n = 4` (`0.2649`), all verified in exact integer squares. -/
theorem tangent_sphere_chemistry_brackets :
    (3 : Int) * 11547 * 11547 < 4 * 10000 * 10000 ∧
    (4 : Int) * 10000 * 10000 < 3 * 11548 * 11548 ∧
    (4 : Int) * 12247 * 12247 < 6 * 10000 * 10000 ∧
    (6 : Int) * 10000 * 10000 < 4 * 12248 * 12248 ∧
    (5 : Int) * 12649 * 12649 < 8 * 10000 * 10000 ∧
    (8 : Int) * 10000 * 10000 < 5 * 12650 * 12650 :=
  ⟨Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _⟩

end Hist0riaAB
