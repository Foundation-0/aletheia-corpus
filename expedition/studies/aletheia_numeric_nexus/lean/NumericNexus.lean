/-
  NumericNexus.lean — Pure-Init Lean 4.36.0 Formalization of Aletheia Extra-Numeric Convergence
  Zero external dependencies (packages = []), zero Mathlib, zero Classical.choice, zero sorryAx.
  Proves:
    Section 0: Ordered exact-Q (QRat) & integer power / Bernoulli foundations
    Section 1 (H1 / Convergence C6): Universal (p, q) Variational Minimax, Multi-Channel
               Discrete Holder Inequality, Gauge-Invariance Conservation 2*alpha_Sigma - beta_w = 1,
               Harmonic-Geometric-Arithmetic Proportionals, & Square/Fourth-Power Class Obstructions
    Section 2 (H2 / 31B BBP vs Collapse): Signal-Fraction False-Stop Paradox, Stage-B Scale
               Invariance, Coherent Emergence Separation, Cross-Shard Opposite-Sign Obstruction,
               & Riccati Geometric Contraction with Golden-Conjugate Bracket
    Section 3 (H3 / Convergence C4): Universal Order-k Thue-Morse Polynomial Cancellation (d < k),
               Exact Bit-Parity Popcount Equivalence, Sharp Degree-k Residual (-1)^k * k! * 2^(k(k-1)/2),
               Even-Order Palindromic Symmetry, & BF16 Carry Non-Associativity Obstruction
-/

namespace NumericNexus

-- ============================================================================
-- Section 0: Exact Integer, Power, and Positive-Denominator Rational Core
-- ============================================================================

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  cases Int.lt_or_gt_of_ne ha with
  | inl hlt =>
    have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul
  | inr hgt => exact Int.mul_pos hgt hgt

theorem sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => exact h1
    | inr h2 => exact h2
  · intro h
    rw [h]
    rfl

theorem mul_le_mul_right_nonneg {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hdiff : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at hdiff
  omega

theorem mul_le_mul_left_nonneg {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact mul_le_mul_right_nonneg hab hc

theorem mul_lt_mul_right_pos {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at hdiff
  omega

theorem mul_lt_mul_left_pos {a b c : Int} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact mul_lt_mul_right_pos hab hc

theorem le_of_mul_le_mul_right_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  if hle : a ≤ b then
    exact hle
  else
    have hgt : b < a := by omega
    have hlt : b * c < a * c := mul_lt_mul_right_pos hgt hc
    omega

theorem lt_of_mul_lt_mul_right_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  if hlt : a < b then
    exact hlt
  else
    have hge : b ≤ a := by omega
    have hle : b * c ≤ a * c := mul_le_mul_right_nonneg hge (by omega)
    omega

theorem eq_of_mul_eq_mul_right_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h1 : a ≤ b := le_of_mul_le_mul_right_pos hc (by omega)
  have h2 : b ≤ a := le_of_mul_le_mul_right_pos hc (by omega)
  omega

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow a k * a

theorem intPow_zero (a : Int) : intPow a 0 = 1 := rfl
theorem intPow_succ (a : Int) (k : Nat) : intPow a (k + 1) = intPow a k * a := rfl

theorem intPow_one (a : Int) : intPow a 1 = a := by
  rw [intPow_succ, intPow_zero, Int.one_mul]

theorem intPow_two (a : Int) : intPow a 2 = a * a := by
  rw [intPow_succ, intPow_one]

theorem intPow_pos {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < intPow a k
  | 0 => by rw [intPow_zero]; omega
  | k + 1 => Int.mul_pos (intPow_pos ha k) ha

theorem intPow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ intPow a k
  | 0 => by rw [intPow_zero]; omega
  | k + 1 => Int.mul_nonneg (intPow_nonneg ha k) ha

theorem intPow_add (a : Int) (m : Nat) : ∀ n : Nat, intPow a (m + n) = intPow a m * intPow a n
  | 0 => by
    rw [Nat.add_zero, intPow_zero, Int.mul_one]
  | n + 1 => by
    rw [Nat.add_succ, intPow_succ, intPow_add a m n, intPow_succ, Int.mul_assoc]

theorem intPow_mul_base (a b : Int) : ∀ k : Nat, intPow (a * b) k = intPow a k * intPow b k
  | 0 => rfl
  | k + 1 => by
    rw [intPow_succ, intPow_mul_base a b k, intPow_succ, intPow_succ]
    ac_rfl

theorem intPow_mul_exp (a : Int) (m : Nat) : ∀ n : Nat, intPow a (m * n) = intPow (intPow a m) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, intPow_add, intPow_mul_exp a m n, intPow_succ]

theorem intPow_le_of_le_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, intPow a k ≤ intPow b k
  | 0 => Int.le_refl 1
  | k + 1 => by
    have hb : 0 ≤ b := Int.le_trans ha hab
    have h1 : intPow a k * a ≤ intPow b k * a :=
      mul_le_mul_right_nonneg (intPow_le_of_le_nonneg ha hab k) ha
    have h2 : intPow b k * a ≤ intPow b k * b :=
      mul_le_mul_left_nonneg hab (intPow_nonneg hb k)
    exact Int.le_trans h1 h2

theorem intPow_lt_of_lt_pos {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∀ k : Nat, 1 ≤ k → intPow a k < intPow b k
  | 0, hk => by omega
  | 1, _ => by
    rw [intPow_one, intPow_one]
    exact hab
  | k + 2, _ => by
    have hb : 0 < b := Int.lt_trans ha hab
    have hk : intPow a (k + 1) < intPow b (k + 1) := intPow_lt_of_lt_pos ha hab (k + 1) (by omega)
    have h1 : intPow a (k + 1) * a < intPow b (k + 1) * a := mul_lt_mul_right_pos hk ha
    have h2 : intPow b (k + 1) * a < intPow b (k + 1) * b :=
      mul_lt_mul_left_pos hab (intPow_pos hb (k + 1))
    exact Int.lt_trans h1 h2

theorem intPow_neg_one_sq (k : Nat) : intPow (-1) k * intPow (-1) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [intPow_succ]
    have hre : (intPow (-1) k * -1) * (intPow (-1) k * -1) =
               (intPow (-1) k * intPow (-1) k) * ((-1) * (-1)) := by ac_rfl
    rw [hre, ih]
    rfl

-- Exact positive-denominator rational type (zero Quotient / zero Classical.choice)
structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

def qOfInt (z : Int) : QRat := ⟨z, 1, by decide⟩
def qOfNat (n : Nat) : QRat := ⟨(n : Int), 1, by decide⟩
def qZero : QRat := qOfInt 0
def qOne : QRat := qOfInt 1

def qEq (a b : QRat) : Prop := a.num * b.den = b.num * a.den
def qLe (a b : QRat) : Prop := a.num * b.den ≤ b.num * a.den
def qLt (a b : QRat) : Prop := a.num * b.den < b.num * a.den

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : QRat) : QRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qInvPos (a : QRat) (ha : 0 < a.num) : QRat := ⟨a.den, a.num, ha⟩

def qDivPos (a b : QRat) (hb : 0 < b.num) : QRat := qMul a (qInvPos b hb)

def qPow (a : QRat) (k : Nat) : QRat :=
  ⟨intPow a.num k, intPow a.den k, intPow_pos a.den_pos k⟩

theorem qEq_refl (a : QRat) : qEq a a := rfl
theorem qEq_symm {a b : QRat} (h : qEq a b) : qEq b a := Eq.symm h

theorem qEq_trans {a b c : QRat} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact eq_of_mul_eq_mul_right_pos b.den_pos hmul

theorem qLe_refl (a : QRat) : qLe a a := Int.le_refl _

theorem qLe_of_qEq {a b : QRat} (h : qEq a b) : qLe a b := by
  change a.num * b.den ≤ b.num * a.den
  rw [h]
  exact Int.le_refl _

theorem qLe_of_qLt {a b : QRat} (h : qLt a b) : qLe a b := Int.le_of_lt h

theorem qLe_trans {a b c : QRat} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    mul_le_mul_right_nonneg h1 (Int.le_of_lt c.den_pos)
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    mul_le_mul_right_nonneg h2 (Int.le_of_lt a.den_pos)
  have hchain : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := hm1
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := hm2
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact le_of_mul_le_mul_right_pos b.den_pos hchain

theorem qLt_of_qLe_of_qLt {a b c : QRat} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    mul_le_mul_right_nonneg h1 (Int.le_of_lt c.den_pos)
  have hm2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    mul_lt_mul_right_pos h2 a.den_pos
  have hchain : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := hm1
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ < (c.num * b.den) * a.den := hm2
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact lt_of_mul_lt_mul_right_pos b.den_pos hchain

theorem qLe_mul_right_nonneg {a b c : QRat} (hab : qLe a b) (hc : 0 ≤ c.num) :
    qLe (qMul a c) (qMul b c) := by
  change (a.num * c.num) * (b.den * c.den) ≤ (b.num * c.num) * (a.den * c.den)
  have hcd : 0 ≤ c.num * c.den := Int.mul_nonneg hc (Int.le_of_lt c.den_pos)
  have hmul : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) :=
    mul_le_mul_right_nonneg hab hcd
  have lhs : (a.num * c.num) * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have rhs : (b.num * c.num) * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [lhs, rhs]
  exact hmul

theorem qLt_mul_right_pos {a b c : QRat} (hab : qLt a b) (hc : 0 < c.num) :
    qLt (qMul a c) (qMul b c) := by
  change (a.num * c.num) * (b.den * c.den) < (b.num * c.num) * (a.den * c.den)
  have hcd : 0 < c.num * c.den := Int.mul_pos hc c.den_pos
  have hmul : (a.num * b.den) * (c.num * c.den) < (b.num * a.den) * (c.num * c.den) :=
    mul_lt_mul_right_pos hab hcd
  have lhs : (a.num * c.num) * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have rhs : (b.num * c.num) * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [lhs, rhs]
  exact hmul

theorem qMul_comm (a b : QRat) : qEq (qMul a b) (qMul b a) := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  ac_rfl

theorem qMul_assoc (a b c : QRat) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  ac_rfl

-- Helper polynomial identity for integer Bernoulli step:
-- ((m + 1) * N - m * D) * N - D * ((m + 2) * N - (m + 1) * D) = (m + 1) * (N - D)^2
private theorem bern_step_poly_ident (m D N : Int) :
    ((m + 1) * N - m * D) * N - D * ((m + 2) * N - (m + 1) * D) =
      (m + 1) * ((N - D) * (N - D)) := by
  have hL1 : ((m + 1) * N - m * D) * N = (m * (N * N) + N * N) - m * (D * N) := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_assoc m N N, Int.mul_assoc m D N]
  have hL2 : D * ((m + 2) * N - (m + 1) * D) =
             (m * (D * N) + (D * N + D * N)) - (m * (D * D) + D * D) := by
    have h2 : (m + 2) * N = m * N + (N + N) := by
      have hsplit : m + 2 = m + (1 + 1) := by omega
      rw [hsplit, Int.add_mul, Int.add_mul, Int.one_mul]
    rw [h2, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : D * (m * N) = m * (D * N) := by ac_rfl
    have h3 : D * (m * D) = m * (D * D) := by ac_rfl
    rw [h1, h3]
  have hR : (m + 1) * ((N - D) * (N - D)) =
            (m * (N * N) + N * N) - (m * (D * N) + m * (D * N) + (D * N + D * N)) +
            (m * (D * D) + D * D) := by
    have hsq : (N - D) * (N - D) = (N * N - (D * N + D * N)) + D * D := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : N * D = D * N := Int.mul_comm N D
      omega
    rw [hsq, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_add]
    omega
  rw [hL1, hL2, hR]
  omega

-- Integer Bernoulli Inequality (cleared denominator):
-- For ALL integers D > 0, N >= 0, n >= 1:
--   D^(n - 1) * (n * N - (n - 1) * D) <= N^n, with STRICT inequality for n >= 2 and N != D!
theorem int_bernoulli_cleared {D N : Int} (hD : 0 < D) (hN : 0 ≤ N) :
    ∀ n : Nat, 1 ≤ n → intPow D (n - 1) * ((n : Int) * N - ((n - 1 : Nat) : Int) * D) ≤ intPow N n
  | 0, hn => by omega
  | 1, _ => by
    rw [intPow_zero, intPow_one]
    have h : (1 : Int) * ((1 : Int) * N - (0 : Int) * D) = N := by omega
    omega
  | n + 2, _ => by
    have ih := int_bernoulli_cleared hD hN (n + 1) (by omega)
    have hD_nn : 0 ≤ D := Int.le_of_lt hD
    have hstep1 :
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N ≤ intPow N (n + 1) * N :=
      mul_le_mul_right_nonneg ih hN
    have hsq : 0 ≤ ((n + 1 : Nat) : Int) * intPow D n * ((N - D) * (N - D)) :=
      Int.mul_nonneg
        (Int.mul_nonneg (by omega) (intPow_nonneg hD_nn n))
        (sq_nonneg (N - D))
    have hident :
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N -
          intPow D (n + 1) * (((n + 2 : Nat) : Int) * N - ((n + 1 : Nat) : Int) * D) =
        ((n + 1 : Nat) : Int) * intPow D n * ((N - D) * (N - D)) := by
      have h1 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := by omega
      have h2 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, h2, intPow_succ D n]
      have hfact :
          intPow D n * (((n : Int) + 1) * N - (n : Int) * D) * N -
            intPow D n * D * (((n : Int) + 2) * N - ((n : Int) + 1) * D) =
          intPow D n * ((((n : Int) + 1) * N - (n : Int) * D) * N -
            D * (((n : Int) + 2) * N - ((n : Int) + 1) * D)) := by
        rw [Int.mul_assoc (intPow D n) (((n : Int) + 1) * N - (n : Int) * D) N,
            Int.mul_assoc (intPow D n) D (((n : Int) + 2) * N - ((n : Int) + 1) * D),
            ← Int.mul_sub]
      rw [hfact, bern_step_poly_ident (n : Int) D N]
      ac_rfl
    have hstep2 :
        intPow D (n + 1) * (((n + 2 : Nat) : Int) * N - ((n + 1 : Nat) : Int) * D) ≤
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N := by omega
    exact Int.le_trans hstep2 hstep1

theorem int_bernoulli_cleared_strict {D N : Int} (hD : 0 < D) (hN : 0 ≤ N) (hne : N ≠ D) :
    ∀ n : Nat, 2 ≤ n → intPow D (n - 1) * ((n : Int) * N - ((n - 1 : Nat) : Int) * D) < intPow N n
  | 0, hn => by omega
  | 1, hn => by omega
  | n + 2, _ => by
    have ih := int_bernoulli_cleared hD hN (n + 1) (by omega)
    have hstep1 :
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N ≤ intPow N (n + 1) * N :=
      mul_le_mul_right_nonneg ih hN
    have hsq : 0 < ((n + 1 : Nat) : Int) * intPow D n * ((N - D) * (N - D)) :=
      Int.mul_pos
        (Int.mul_pos (by omega) (intPow_pos hD n))
        (sq_pos_of_ne_zero (by omega))
    have hident :
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N -
          intPow D (n + 1) * (((n + 2 : Nat) : Int) * N - ((n + 1 : Nat) : Int) * D) =
        ((n + 1 : Nat) : Int) * intPow D n * ((N - D) * (N - D)) := by
      have h1 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := by omega
      have h2 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, h2, intPow_succ D n]
      have hfact :
          intPow D n * (((n : Int) + 1) * N - (n : Int) * D) * N -
            intPow D n * D * (((n : Int) + 2) * N - ((n : Int) + 1) * D) =
          intPow D n * ((((n : Int) + 1) * N - (n : Int) * D) * N -
            D * (((n : Int) + 2) * N - ((n : Int) + 1) * D)) := by
        rw [Int.mul_assoc (intPow D n) (((n : Int) + 1) * N - (n : Int) * D) N,
            Int.mul_assoc (intPow D n) D (((n : Int) + 2) * N - ((n : Int) + 1) * D),
            ← Int.mul_sub]
      rw [hfact, bern_step_poly_ident (n : Int) D N]
      ac_rfl
    have hstep2 :
        intPow D (n + 1) * (((n + 2 : Nat) : Int) * N - ((n + 1 : Nat) : Int) * D) <
        intPow D n * (((n + 1 : Nat) : Int) * N - (n : Int) * D) * N := by omega
    exact Int.lt_of_lt_of_le hstep2 hstep1

-- ============================================================================
-- Section 1 (H1 / Convergence C6): Universal (p, q) Variational Minimax &
-- Multi-Channel Discrete Holder Inequality
-- ============================================================================

private theorem amgm_step_lin (q p : Nat) (u v : Int) :
    ((q + p + 1 : Nat) : Int) * (((q + p : Nat) : Int) * ((q : Int) * u + ((p + 1 : Nat) : Int) * v)) -
      ((q + p : Nat) : Int) * (((q + p + 1 : Nat) : Int) * ((q : Int) * u + (p : Int) * v)) =
    ((q + p : Nat) : Int) * ((q + p + 1 : Nat) : Int) * v := by
  have hp1 : ((p + 1 : Nat) : Int) = (p : Int) + 1 := by omega
  have h1 :
      ((q + p + 1 : Nat) : Int) * (((q + p : Nat) : Int) * ((q : Int) * u + ((p + 1 : Nat) : Int) * v)) =
      (((q + p : Nat) : Int) * ((q + p + 1 : Nat) : Int)) * ((q : Int) * u + ((p : Int) * v + v)) := by
    rw [hp1, Int.add_mul, Int.one_mul]
    ac_rfl
  have h2 :
      ((q + p : Nat) : Int) * (((q + p + 1 : Nat) : Int) * ((q : Int) * u + (p : Int) * v)) =
      (((q + p : Nat) : Int) * ((q + p + 1 : Nat) : Int)) * ((q : Int) * u + (p : Int) * v) := by
    ac_rfl
  rw [h1, h2, ← Int.mul_sub]
  have hsub : ((q : Int) * u + ((p : Int) * v + v)) - ((q : Int) * u + (p : Int) * v) = v := by omega
  rw [hsub]

theorem weighted_amgm_int_pq (q : Nat) (hq : 1 ≤ q) {u v : Int} (hu : 0 < u) (hv : 0 < v) :
    ∀ p : Nat,
      intPow ((q + p : Nat) : Int) (q + p) * intPow u q * intPow v p ≤
        intPow ((q : Int) * u + (p : Int) * v) (q + p)
  | 0 => by
    rw [Nat.add_zero, intPow_zero, Int.mul_one]
    have hz : ((0 : Nat) : Int) * v = 0 := by rw [Int.natCast_zero, Int.zero_mul]
    rw [hz, Int.add_zero, intPow_mul_base]
    exact Int.le_refl _
  | p + 1 => by
    have ih := weighted_amgm_int_pq q hq hu hv p
    have hAn : 0 < (q : Int) * u + (p : Int) * v := by
      have h1 : 0 < (q : Int) * u := Int.mul_pos (by omega) hu
      have h2 : 0 ≤ (p : Int) * v := Int.mul_nonneg (by omega) (Int.le_of_lt hv)
      omega
    have hAd : 0 < ((q + p : Nat) : Int) := by omega
    have hBn : 0 < (q : Int) * u + ((p + 1 : Nat) : Int) * v := by
      have h1 : 0 < (q : Int) * u := Int.mul_pos (by omega) hu
      have h2 : 0 < ((p + 1 : Nat) : Int) * v := Int.mul_pos (by omega) hv
      omega
    have hBd : 0 < ((q + p + 1 : Nat) : Int) := by omega
    have hD : 0 < ((q + p + 1 : Nat) : Int) * ((q : Int) * u + (p : Int) * v) := Int.mul_pos hBd hAn
    have hN : 0 ≤ ((q + p : Nat) : Int) * ((q : Int) * u + ((p + 1 : Nat) : Int) * v) :=
      Int.le_of_lt (Int.mul_pos hAd hBn)
    have hbern := int_bernoulli_cleared hD hN (q + p + 1) (by omega)
    have hsub : (q + p + 1) - 1 = q + p := by omega
    rw [hsub, amgm_step_lin q p u v, intPow_mul_base, intPow_mul_base] at hbern
    have hlhs :
        intPow ((q + p + 1 : Nat) : Int) (q + p) *
          intPow ((q : Int) * u + (p : Int) * v) (q + p) *
          (((q + p : Nat) : Int) * ((q + p + 1 : Nat) : Int) * v) =
        (intPow ((q + p + 1 : Nat) : Int) (q + p + 1) *
          intPow ((q : Int) * u + (p : Int) * v) (q + p) * v) * ((q + p : Nat) : Int) := by
      rw [intPow_succ ((q + p + 1 : Nat) : Int) (q + p)]
      ac_rfl
    have hrhs :
        intPow ((q + p : Nat) : Int) (q + p + 1) *
          intPow ((q : Int) * u + ((p + 1 : Nat) : Int) * v) (q + p + 1) =
        (intPow ((q + p : Nat) : Int) (q + p) *
          intPow ((q : Int) * u + ((p + 1 : Nat) : Int) * v) (q + p + 1)) * ((q + p : Nat) : Int) := by
      rw [intPow_succ ((q + p : Nat) : Int) (q + p)]
      ac_rfl
    rw [hlhs, hrhs] at hbern
    have hstep := le_of_mul_le_mul_right_pos hAd hbern
    have hmult_pos : 0 ≤ intPow ((q + p + 1 : Nat) : Int) (q + p + 1) * v :=
      Int.le_of_lt (Int.mul_pos (intPow_pos hBd (q + p + 1)) hv)
    have hih_scaled := mul_le_mul_left_nonneg ih hmult_pos
    have hmid :
        (intPow ((q + p + 1 : Nat) : Int) (q + p + 1) * v) *
          intPow ((q : Int) * u + (p : Int) * v) (q + p) =
        intPow ((q + p + 1 : Nat) : Int) (q + p + 1) *
          intPow ((q : Int) * u + (p : Int) * v) (q + p) * v := by ac_rfl
    rw [hmid] at hih_scaled
    have hcomb := Int.le_trans hih_scaled hstep
    have hqpp_pos : 0 < intPow ((q + p : Nat) : Int) (q + p) := intPow_pos hAd (q + p)
    have hleft_re :
        (intPow ((q + p + 1 : Nat) : Int) (q + p + 1) * v) *
          (intPow ((q + p : Nat) : Int) (q + p) * intPow u q * intPow v p) =
        (intPow ((q + p + 1 : Nat) : Int) (q + p + 1) * intPow u q * intPow v (p + 1)) *
          intPow ((q + p : Nat) : Int) (q + p) := by
      rw [intPow_succ v p]
      ac_rfl
    have hright_re :
        intPow ((q + p : Nat) : Int) (q + p) *
          intPow ((q : Int) * u + ((p + 1 : Nat) : Int) * v) (q + p + 1) =
        intPow ((q : Int) * u + ((p + 1 : Nat) : Int) * v) (q + p + 1) *
          intPow ((q + p : Nat) : Int) (q + p) := by ac_rfl
    rw [hleft_re, hright_re] at hcomb
    exact le_of_mul_le_mul_right_pos hqpp_pos hcomb

private theorem amgm_nd_diff (q p : Nat) (u v : Int) :
    ((q + p : Nat) : Int) * ((q : Int) * u + ((p + 1 : Nat) : Int) * v) -
      ((q + p + 1 : Nat) : Int) * ((q : Int) * u + (p : Int) * v) =
    (q : Int) * (v - u) := by
  have h1 : ((q + p + 1 : Nat) : Int) = ((q + p : Nat) : Int) + 1 := by omega
  have h2 : ((p + 1 : Nat) : Int) = (p : Int) + 1 := by omega
  have h3 : ((q + p : Nat) : Int) = (q : Int) + (p : Int) := by omega
  rw [h1, h2, Int.add_mul ((q + p : Nat) : Int) 1, Int.one_mul,
      Int.add_mul (p : Int) 1, Int.one_mul, Int.mul_add ((q + p : Nat) : Int),
      Int.mul_add ((q + p : Nat) : Int) ((q : Int) * u) ((p : Int) * v)]
  rw [Int.mul_add ((q + p : Nat) : Int) ((p : Int) * v) v]
  rw [h3, Int.add_mul (q : Int) (p : Int) v, Int.mul_sub (q : Int) v u]
  omega

theorem weighted_amgm_int_pq_strict (q : Nat) (hq : 1 ≤ q) {u v : Int} (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (p : Nat) (hp : 1 ≤ p) :
    intPow ((q + p : Nat) : Int) (q + p) * intPow u q * intPow v p <
      intPow ((q : Int) * u + (p : Int) * v) (q + p) := by
  cases p with
  | zero => omega
  | succ p' =>
    have ih := weighted_amgm_int_pq q hq hu hv p'
    have hAn : 0 < (q : Int) * u + (p' : Int) * v := by
      have h1 : 0 < (q : Int) * u := Int.mul_pos (by omega) hu
      have h2 : 0 ≤ (p' : Int) * v := Int.mul_nonneg (by omega) (Int.le_of_lt hv)
      omega
    have hAd : 0 < ((q + p' : Nat) : Int) := by omega
    have hBn : 0 < (q : Int) * u + ((p' + 1 : Nat) : Int) * v := by
      have h1 : 0 < (q : Int) * u := Int.mul_pos (by omega) hu
      have h2 : 0 < ((p' + 1 : Nat) : Int) * v := Int.mul_pos (by omega) hv
      omega
    have hBd : 0 < ((q + p' + 1 : Nat) : Int) := by omega
    have hD : 0 < ((q + p' + 1 : Nat) : Int) * ((q : Int) * u + (p' : Int) * v) := Int.mul_pos hBd hAn
    have hN : 0 ≤ ((q + p' : Nat) : Int) * ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) :=
      Int.le_of_lt (Int.mul_pos hAd hBn)
    have hND :
        ((q + p' : Nat) : Int) * ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) ≠
        ((q + p' + 1 : Nat) : Int) * ((q : Int) * u + (p' : Int) * v) := by
      intro heq
      have hdiff := amgm_nd_diff q p' u v
      have hzero : (q : Int) * (v - u) = 0 := by omega
      cases Int.mul_eq_zero.mp hzero with
      | inl hq0 => omega
      | inr hvu => exact hne (by omega)
    have hbern := int_bernoulli_cleared_strict hD hN hND (q + p' + 1) (by omega)
    have hsub : (q + p' + 1) - 1 = q + p' := by omega
    rw [hsub, amgm_step_lin q p' u v, intPow_mul_base, intPow_mul_base] at hbern
    have hlhs :
        intPow ((q + p' + 1 : Nat) : Int) (q + p') *
          intPow ((q : Int) * u + (p' : Int) * v) (q + p') *
          (((q + p' : Nat) : Int) * ((q + p' + 1 : Nat) : Int) * v) =
        (intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) *
          intPow ((q : Int) * u + (p' : Int) * v) (q + p') * v) * ((q + p' : Nat) : Int) := by
      rw [intPow_succ ((q + p' + 1 : Nat) : Int) (q + p')]
      ac_rfl
    have hrhs :
        intPow ((q + p' : Nat) : Int) (q + p' + 1) *
          intPow ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) (q + p' + 1) =
        (intPow ((q + p' : Nat) : Int) (q + p') *
          intPow ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) (q + p' + 1)) * ((q + p' : Nat) : Int) := by
      rw [intPow_succ ((q + p' : Nat) : Int) (q + p')]
      ac_rfl
    rw [hlhs, hrhs] at hbern
    have hstep := lt_of_mul_lt_mul_right_pos hAd hbern
    have hmult_pos : 0 ≤ intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) * v :=
      Int.le_of_lt (Int.mul_pos (intPow_pos hBd (q + p' + 1)) hv)
    have hih_scaled := mul_le_mul_left_nonneg ih hmult_pos
    have hmid :
        (intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) * v) *
          intPow ((q : Int) * u + (p' : Int) * v) (q + p') =
        intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) *
          intPow ((q : Int) * u + (p' : Int) * v) (q + p') * v := by ac_rfl
    rw [hmid] at hih_scaled
    have hcomb := Int.lt_of_le_of_lt hih_scaled hstep
    have hqpp_pos : 0 < intPow ((q + p' : Nat) : Int) (q + p') := intPow_pos hAd (q + p')
    have hleft_re :
        (intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) * v) *
          (intPow ((q + p' : Nat) : Int) (q + p') * intPow u q * intPow v p') =
        (intPow ((q + p' + 1 : Nat) : Int) (q + p' + 1) * intPow u q * intPow v (p' + 1)) *
          intPow ((q + p' : Nat) : Int) (q + p') := by
      rw [intPow_succ v p']
      ac_rfl
    have hright_re :
        intPow ((q + p' : Nat) : Int) (q + p') *
          intPow ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) (q + p' + 1) =
        intPow ((q : Int) * u + ((p' + 1 : Nat) : Int) * v) (q + p' + 1) *
          intPow ((q + p' : Nat) : Int) (q + p') := by ac_rfl
    rw [hleft_re, hright_re] at hcomb
    exact lt_of_mul_lt_mul_right_pos hqpp_pos hcomb

-- Universal Coordinate-Free Variational Minimax Theorem for F_{p,q}(d) = a * d^p + b * d^{-q}:
--   (p + q)^(p + q) * a^q * b^p * d^(q*(p + q)) <= p^p * q^q * (a * d^(p + q) + b)^(p + q)
-- with STRICT inequality iff p * a * d^(p + q) != q * b!
theorem variational_minimax_pq_int (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q)) ≤
      intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q) := by
  have hu : 0 < (p : Int) * a * intPow d (p + q) :=
    Int.mul_pos (Int.mul_pos (by omega) ha) (intPow_pos hd (p + q))
  have hv : 0 < (q : Int) * b := Int.mul_pos (by omega) hb
  have ham := weighted_amgm_int_pq q hq hu hv p
  have hcomm : q + p = p + q := Nat.add_comm q p
  rw [hcomm] at ham
  have hrhs_eq :
      (q : Int) * ((p : Int) * a * intPow d (p + q)) + (p : Int) * ((q : Int) * b) =
      ((p : Int) * (q : Int)) * (a * intPow d (p + q) + b) := by
    rw [Int.mul_add]
    have h1 : (q : Int) * ((p : Int) * a * intPow d (p + q)) =
              ((p : Int) * (q : Int)) * (a * intPow d (p + q)) := by ac_rfl
    have h2 : (p : Int) * ((q : Int) * b) = ((p : Int) * (q : Int)) * b := by ac_rfl
    rw [h1, h2]
  rw [hrhs_eq,
      intPow_mul_base ((p : Int) * (q : Int)) (a * intPow d (p + q) + b) (p + q),
      intPow_mul_base (p : Int) (q : Int) (p + q),
      intPow_add (p : Int) p q, intPow_add (q : Int) p q] at ham
  rw [intPow_mul_base ((p : Int) * a) (intPow d (p + q)) q,
      intPow_mul_base (p : Int) a q,
      intPow_mul_base (q : Int) b p,
      ← intPow_mul_exp d (p + q) q, Nat.mul_comm (p + q) q] at ham
  have hC : 0 < intPow (p : Int) q * intPow (q : Int) p :=
    Int.mul_pos (intPow_pos (by omega) q) (intPow_pos (by omega) p)
  have hlhs_f :
      intPow ((p + q : Nat) : Int) (p + q) *
        (intPow (p : Int) q * intPow a q * intPow d (q * (p + q))) *
        (intPow (q : Int) p * intPow b p) =
      (intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q))) *
        (intPow (p : Int) q * intPow (q : Int) p) := by ac_rfl
  have hrhs_f :
      intPow (p : Int) p * intPow (p : Int) q * (intPow (q : Int) p * intPow (q : Int) q) *
        intPow (a * intPow d (p + q) + b) (p + q) =
      (intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q)) *
        (intPow (p : Int) q * intPow (q : Int) p) := by ac_rfl
  rw [hlhs_f, hrhs_f] at ham
  exact le_of_mul_le_mul_right_pos hC ham

theorem variational_minimax_pq_int_strict (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hne : (p : Int) * a * intPow d (p + q) ≠ (q : Int) * b) :
    intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q)) <
      intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q) := by
  have hu : 0 < (p : Int) * a * intPow d (p + q) :=
    Int.mul_pos (Int.mul_pos (by omega) ha) (intPow_pos hd (p + q))
  have hv : 0 < (q : Int) * b := Int.mul_pos (by omega) hb
  have ham := weighted_amgm_int_pq_strict q hq hu hv hne p hp
  have hcomm : q + p = p + q := Nat.add_comm q p
  rw [hcomm] at ham
  have hrhs_eq :
      (q : Int) * ((p : Int) * a * intPow d (p + q)) + (p : Int) * ((q : Int) * b) =
      ((p : Int) * (q : Int)) * (a * intPow d (p + q) + b) := by
    rw [Int.mul_add]
    have h1 : (q : Int) * ((p : Int) * a * intPow d (p + q)) =
              ((p : Int) * (q : Int)) * (a * intPow d (p + q)) := by ac_rfl
    have h2 : (p : Int) * ((q : Int) * b) = ((p : Int) * (q : Int)) * b := by ac_rfl
    rw [h1, h2]
  rw [hrhs_eq,
      intPow_mul_base ((p : Int) * (q : Int)) (a * intPow d (p + q) + b) (p + q),
      intPow_mul_base (p : Int) (q : Int) (p + q),
      intPow_add (p : Int) p q, intPow_add (q : Int) p q] at ham
  rw [intPow_mul_base ((p : Int) * a) (intPow d (p + q)) q,
      intPow_mul_base (p : Int) a q,
      intPow_mul_base (q : Int) b p,
      ← intPow_mul_exp d (p + q) q, Nat.mul_comm (p + q) q] at ham
  have hC : 0 < intPow (p : Int) q * intPow (q : Int) p :=
    Int.mul_pos (intPow_pos (by omega) q) (intPow_pos (by omega) p)
  have hlhs_f :
      intPow ((p + q : Nat) : Int) (p + q) *
        (intPow (p : Int) q * intPow a q * intPow d (q * (p + q))) *
        (intPow (q : Int) p * intPow b p) =
      (intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q))) *
        (intPow (p : Int) q * intPow (q : Int) p) := by ac_rfl
  have hrhs_f :
      intPow (p : Int) p * intPow (p : Int) q * (intPow (q : Int) p * intPow (q : Int) q) *
        intPow (a * intPow d (p + q) + b) (p + q) =
      (intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q)) *
        (intPow (p : Int) q * intPow (q : Int) p) := by ac_rfl
  rw [hlhs_f, hrhs_f] at ham
  exact lt_of_mul_lt_mul_right_pos hC ham

theorem variational_minimax_pq_int_attained (p q : Nat) (hp : 1 ≤ p) (_hq : 1 ≤ q)
    {a b d : Int} (_ha : 0 < a) (_hb : 0 < b) (_hd : 0 < d)
    (heq : (p : Int) * a * intPow d (p + q) = (q : Int) * b) :
    intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q)) =
      intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q) := by
  have hpp : 0 < intPow (p : Int) (p + q) := intPow_pos (by omega) (p + q)
  apply eq_of_mul_eq_mul_right_pos hpp
  have hr :
      intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q) *
        intPow (p : Int) (p + q) =
      intPow (p : Int) p * intPow (q : Int) q *
        intPow ((p : Int) * a * intPow d (p + q) + (p : Int) * b) (p + q) := by
    rw [Int.mul_assoc (intPow (p : Int) p * intPow (q : Int) q),
        ← intPow_mul_base (a * intPow d (p + q) + b) (p : Int) (p + q),
        Int.mul_comm (a * intPow d (p + q) + b) (p : Int),
        Int.mul_add, ← Int.mul_assoc]
  rw [hr, heq]
  have hsum : (q : Int) * b + (p : Int) * b = ((p + q : Nat) : Int) * b := by
    have hadd : ((p + q : Nat) : Int) = (p : Int) + (q : Int) := by omega
    rw [hadd, Int.add_mul, Int.add_comm]
  rw [hsum, intPow_mul_base, intPow_add b p q]
  have hpow : intPow (p : Int) q * intPow a q * intPow d (q * (p + q)) = intPow (q : Int) q * intPow b q := by
    have h1 := congrArg (fun x => intPow x q) heq
    rw [intPow_mul_base, intPow_mul_base, intPow_mul_base,
        ← intPow_mul_exp d (p + q) q, Nat.mul_comm (p + q) q] at h1
    exact h1
  rw [intPow_add (p : Int) p q]
  have hre :
      intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q)) *
        (intPow (p : Int) p * intPow (p : Int) q) =
      intPow ((p + q : Nat) : Int) (p + q) * intPow (p : Int) p * intPow b p *
        (intPow (p : Int) q * intPow a q * intPow d (q * (p + q))) := by ac_rfl
  rw [hre, hpow]
  ac_rfl

theorem variational_minimax_pq_eq_iff (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (intPow ((p + q : Nat) : Int) (p + q) * intPow a q * intPow b p * intPow d (q * (p + q)) =
      intPow (p : Int) p * intPow (q : Int) q * intPow (a * intPow d (p + q) + b) (p + q)) ↔
    (p : Int) * a * intPow d (p + q) = (q : Int) * b := by
  constructor
  · intro heq
    if h : (p : Int) * a * intPow d (p + q) = (q : Int) * b then
      exact h
    else
      have hlt := variational_minimax_pq_int_strict p q hp hq ha hb hd h
      omega
  · exact variational_minimax_pq_int_attained p q hp hq ha hb hd

-- Specializations: p=2,q=2 (SiliQuant 1/4 law), p=1,q=1 (Bayt al-Hikma AM-GM),
-- p=1,q=2 (L1 weight / L2 output -> 1/3), p=2,q=1 (L2 weight / L1 output -> 1/6 on Sigma)
theorem variational_p2_q2_quarter_law {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    256 * (a * a) * (b * b) * intPow d 8 ≤ 16 * intPow (a * intPow d 4 + b) 4 := by
  have h := variational_minimax_pq_int 2 2 (by decide) (by decide) ha hb hd
  rw [intPow_two a, intPow_two b] at h
  exact h

theorem variational_p1_q1_amgm_proportional {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    4 * a * b * (d * d) ≤ (a * (d * d) + b) * (a * (d * d) + b) := by
  have h := variational_minimax_pq_int 1 1 (by decide) (by decide) ha hb hd
  rw [intPow_one a, intPow_one b] at h
  have hd2 : intPow d (1 + 1) = d * d := intPow_two d
  have h4 : intPow ((1 + 1 : Nat) : Int) (1 + 1) = 4 := rfl
  have h1 : intPow ((1 : Nat) : Int) 1 = 1 := rfl
  have hm : 1 * (1 + 1) = 1 + 1 := rfl
  rw [hm, hd2, h4, h1, Int.one_mul, Int.one_mul, intPow_two] at h
  exact h

theorem variational_p1_q2_l1w_l2out {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    27 * (a * a) * b * intPow d 6 ≤ 4 * intPow (a * intPow d 3 + b) 3 := by
  have h := variational_minimax_pq_int 1 2 (by decide) (by decide) ha hb hd
  rw [intPow_two a, intPow_one b] at h
  exact h

theorem variational_p2_q1_l2w_l1out {a b d : Int} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    27 * a * (b * b) * intPow d 3 ≤ 4 * intPow (a * intPow d 3 + b) 3 := by
  have h := variational_minimax_pq_int 2 1 (by decide) (by decide) ha hb hd
  rw [intPow_one a, intPow_two b] at h
  exact h

-- Classical Harmonic-Geometric-Arithmetic Mean Proportional Identity (Bayt al-Hikma / Euclid VI.13)
theorem harmonic_arithmetic_geometric_identity (a b : Int) :
    (2 * a * b) * (a + b) = (a * b) * (2 * (a + b)) := by ac_rfl

theorem am_gm_hm_chain_cleared {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    (2 * a * b) * (2 * a * b) ≤ (a * b) * ((a + b) * (a + b)) ∧
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hdiff : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hba : b * a = a * b := Int.mul_comm b a
    omega
  have ham : 4 * (a * b) ≤ (a + b) * (a + b) := by omega
  constructor
  · have hab : 0 ≤ a * b := Int.le_of_lt (Int.mul_pos ha hb)
    have hm := mul_le_mul_left_nonneg ham hab
    have hl : (a * b) * (4 * (a * b)) = (2 * a * b) * (2 * a * b) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]
      ac_rfl
    rw [hl] at hm
    exact hm
  · exact ham

-- Multi-channel Discrete Moment Log-Convexity & Arbitrary-(p, q) Discrete Holder Optimality
def momentInt (ps : List (Int × Int)) (k : Nat) : Int :=
  match ps with
  | [] => 0
  | (w, z) :: rest => w * intPow z k + momentInt rest k

def allPosPairs (ps : List (Int × Int)) : Prop :=
  match ps with
  | [] => True
  | (w, z) :: rest => (0 < w ∧ 0 < z) ∧ allPosPairs rest

theorem momentInt_nonneg (ps : List (Int × Int)) (hpos : allPosPairs ps) (k : Nat) :
    0 ≤ momentInt ps k := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    cases p with
    | mk w z =>
      have hterm : 0 ≤ w * intPow z k := Int.le_of_lt (Int.mul_pos hpos.1.1 (intPow_pos hpos.1.2 k))
      have hrest : 0 ≤ momentInt rest k := ih hpos.2
      exact Int.add_nonneg hterm hrest

theorem momentInt_pos_of_nonempty {w z : Int} {rest : List (Int × Int)}
    (hpos : allPosPairs ((w, z) :: rest)) (k : Nat) :
    0 < momentInt ((w, z) :: rest) k := by
  have h1 : 0 < w * intPow z k := Int.mul_pos hpos.1.1 (intPow_pos hpos.1.2 k)
  have h2 : 0 ≤ momentInt rest k := momentInt_nonneg rest hpos.2 k
  change 0 < w * intPow z k + momentInt rest k
  omega

def lagrangeMomentSlack (ps : List (Int × Int)) (k : Nat) : Int :=
  match ps with
  | [] => 0
  | (w, z) :: rest =>
    let cross := rest.foldl
      (fun acc q => acc + w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
      0
    cross + lagrangeMomentSlack rest k

theorem foldl_add_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil =>
    change init = init + 0
    omega
  | cons x rest ih =>
    change rest.foldl (fun acc y => acc + f y) (init + f x) =
      init + rest.foldl (fun acc y => acc + f y) (0 + f x)
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem moment_cauchy_schwarz_step (w z : Int) (rest : List (Int × Int)) (k : Nat) :
    (w * intPow z k) * momentInt rest (k + 2) +
      momentInt rest k * (w * intPow z (k + 2)) -
      2 * (w * intPow z (k + 1)) * momentInt rest (k + 1) =
    rest.foldl
      (fun acc q => acc + w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
      0 := by
  induction rest with
  | nil =>
    change (w * intPow z k) * 0 + 0 * (w * intPow z (k + 2)) - 2 * (w * intPow z (k + 1)) * 0 = 0
    rw [Int.mul_zero, Int.zero_mul, Int.mul_zero]
    rfl
  | cons q tail ih =>
    cases q with
    | mk w2 z2 =>
      change
        (w * intPow z k) * (w2 * intPow z2 (k + 2) + momentInt tail (k + 2)) +
          (w2 * intPow z2 k + momentInt tail k) * (w * intPow z (k + 2)) -
          2 * (w * intPow z (k + 1)) * (w2 * intPow z2 (k + 1) + momentInt tail (k + 1)) =
        tail.foldl
          (fun acc q => acc + w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
          (0 + w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)))
      rw [foldl_add_shift (fun q => w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
            tail (0 + w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)))]
      rw [← ih, Int.mul_add, Int.add_mul, Int.mul_add]
      have hpair :
          (w * intPow z k) * (w2 * intPow z2 (k + 2)) +
            (w2 * intPow z2 k) * (w * intPow z (k + 2)) -
            2 * (w * intPow z (k + 1)) * (w2 * intPow z2 (k + 1)) =
          w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)) := by
        rw [intPow_succ z (k + 1), intPow_succ z k, intPow_succ z2 (k + 1), intPow_succ z2 k]
        have hP1 : (w * intPow z k) * (w2 * (intPow z2 k * z2 * z2)) =
                   (w * w2 * intPow z k * intPow z2 k) * (z2 * z2) := by ac_rfl
        have hP2 : (w2 * intPow z2 k) * (w * (intPow z k * z * z)) =
                   (w * w2 * intPow z k * intPow z2 k) * (z * z) := by ac_rfl
        have hP3 : 2 * (w * (intPow z k * z)) * (w2 * (intPow z2 k * z2)) =
                   (w * w2 * intPow z k * intPow z2 k) * (2 * (z * z2)) := by ac_rfl
        rw [hP1, hP2, hP3, ← Int.mul_add, ← Int.mul_sub]
        have hsq : z2 * z2 + z * z - 2 * (z * z2) = (z - z2) * (z - z2) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have hc : z2 * z = z * z2 := Int.mul_comm z2 z
          omega
        rw [hsq]
      omega

theorem foldl_nonneg_of_pos {w z : Int} (hw : 0 < w) (hz : 0 < z) (k : Nat)
    (rest : List (Int × Int)) (hpos : allPosPairs rest) :
    0 ≤ rest.foldl
      (fun acc q => acc + w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
      0 := by
  induction rest with
  | nil => exact Int.le_refl 0
  | cons q tail ih =>
    cases q with
    | mk w2 z2 =>
      change 0 ≤ tail.foldl
        (fun acc r => acc + w * r.1 * intPow z k * intPow r.2 k * ((z - r.2) * (z - r.2)))
        (0 + w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)))
      rw [foldl_add_shift (fun r => w * r.1 * intPow z k * intPow r.2 k * ((z - r.2) * (z - r.2)))
            tail (0 + w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)))]
      have ht : 0 ≤ w * w2 * intPow z k * intPow z2 k * ((z - z2) * (z - z2)) :=
        Int.mul_nonneg
          (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hw hpos.1.1) (intPow_pos hz k))
            (intPow_pos hpos.1.2 k)))
          (sq_nonneg (z - z2))
      have hrest := ih hpos.2
      omega

theorem moment_cauchy_schwarz_identity (ps : List (Int × Int)) (k : Nat) :
    momentInt ps k * momentInt ps (k + 2) - momentInt ps (k + 1) * momentInt ps (k + 1) =
    lagrangeMomentSlack ps k := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk w z =>
      change
        (w * intPow z k + momentInt rest k) * (w * intPow z (k + 2) + momentInt rest (k + 2)) -
          (w * intPow z (k + 1) + momentInt rest (k + 1)) * (w * intPow z (k + 1) + momentInt rest (k + 1)) =
        rest.foldl
          (fun acc q => acc + w * q.1 * intPow z k * intPow q.2 k * ((z - q.2) * (z - q.2)))
          0 + lagrangeMomentSlack rest k
      rw [← moment_cauchy_schwarz_step w z rest k, ← ih]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have hdiag : (w * intPow z k) * (w * intPow z (k + 2)) =
                   (w * intPow z (k + 1)) * (w * intPow z (k + 1)) := by
        rw [intPow_succ z (k + 1), intPow_succ z k]
        ac_rfl
      have hmid : momentInt rest (k + 1) * (w * intPow z (k + 1)) =
                  (w * intPow z (k + 1)) * momentInt rest (k + 1) := Int.mul_comm _ _
      have htwo : 2 * (w * intPow z (k + 1)) * momentInt rest (k + 1) =
                  (w * intPow z (k + 1)) * momentInt rest (k + 1) +
                  (w * intPow z (k + 1)) * momentInt rest (k + 1) := by
        rw [Int.mul_assoc 2]
        omega
      omega

theorem lagrangeMomentSlack_nonneg (ps : List (Int × Int)) (hpos : allPosPairs ps) (k : Nat) :
    0 ≤ lagrangeMomentSlack ps k := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    cases p with
    | mk w z =>
      have h1 := foldl_nonneg_of_pos hpos.1.1 hpos.1.2 k rest hpos.2
      have h2 := ih hpos.2
      exact Int.add_nonneg h1 h2

theorem moment_log_convex (ps : List (Int × Int)) (hpos : allPosPairs ps) (k : Nat) :
    momentInt ps (k + 1) * momentInt ps (k + 1) ≤ momentInt ps k * momentInt ps (k + 2) := by
  have hid := moment_cauchy_schwarz_identity ps k
  have hslack := lagrangeMomentSlack_nonneg ps hpos k
  omega

theorem moment_ratio_monotone {ps : List (Int × Int)} (hpos : allPosPairs ps)
    (hne : ps ≠ []) :
    ∀ k j : Nat, k ≤ j →
      momentInt ps (k + 1) * momentInt ps j ≤ momentInt ps k * momentInt ps (j + 1) := by
  intro k j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0, Int.mul_comm]
    exact Int.le_refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le hkj with
    | inl heq =>
      rw [heq, Int.mul_comm]
      exact Int.le_refl _
    | inr hlt =>
      have h1 : momentInt ps (k + 1) * momentInt ps j ≤ momentInt ps k * momentInt ps (j + 1) :=
        ih (by omega)
      have h2 : momentInt ps (j + 1) * momentInt ps (j + 1) ≤ momentInt ps j * momentInt ps (j + 2) :=
        moment_log_convex ps hpos j
      have hMj_pos : 0 < momentInt ps j := by
        cases ps with
        | nil => exact absurd rfl hne
        | cons p rest =>
          cases p with
          | mk w z => exact momentInt_pos_of_nonempty hpos j
      have hMj1_nn : 0 ≤ momentInt ps (j + 1) := momentInt_nonneg ps hpos (j + 1)
      have hMk_nn : 0 ≤ momentInt ps k := momentInt_nonneg ps hpos k
      have hm1 := mul_le_mul_right_nonneg h1 hMj1_nn
      have hm2 := mul_le_mul_left_nonneg h2 hMk_nn
      have hchain :
          (momentInt ps (k + 1) * momentInt ps (j + 1)) * momentInt ps j ≤
          (momentInt ps k * momentInt ps (j + 2)) * momentInt ps j := by
        calc
          (momentInt ps (k + 1) * momentInt ps (j + 1)) * momentInt ps j
            = (momentInt ps (k + 1) * momentInt ps j) * momentInt ps (j + 1) := by ac_rfl
          _ ≤ (momentInt ps k * momentInt ps (j + 1)) * momentInt ps (j + 1) := hm1
          _ = momentInt ps k * (momentInt ps (j + 1) * momentInt ps (j + 1)) := by ac_rfl
          _ ≤ momentInt ps k * (momentInt ps j * momentInt ps (j + 2)) := hm2
          _ = (momentInt ps k * momentInt ps (j + 2)) * momentInt ps j := by ac_rfl
      exact le_of_mul_le_mul_right_pos hMj_pos hchain

theorem moment_upper_by_ratio {ps : List (Int × Int)} (hpos : allPosPairs ps) (hne : ps ≠ [])
    (r : Nat) :
    ∀ k : Nat, k ≤ r + 1 →
      momentInt ps k * intPow (momentInt ps r) k ≤
        momentInt ps 0 * intPow (momentInt ps (r + 1)) k
  | 0, _ => by
    rw [intPow_zero, intPow_zero, Int.mul_one]
    exact Int.le_refl _
  | k + 1, hk => by
    have ih := moment_upper_by_ratio hpos hne r k (by omega)
    have hrat := moment_ratio_monotone hpos hne k r (by omega)
    have hMk_pos : 0 < momentInt ps k := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p rest =>
        cases p with
        | mk w z => exact momentInt_pos_of_nonempty hpos k
    have hMr_nn : 0 ≤ momentInt ps r := momentInt_nonneg ps hpos r
    have hMr1_nn : 0 ≤ momentInt ps (r + 1) := momentInt_nonneg ps hpos (r + 1)
    have hstep1 := mul_le_mul_right_nonneg hrat (intPow_nonneg hMr_nn k)
    have hstep2 := mul_le_mul_right_nonneg ih hMr1_nn
    have hcomb :
        (momentInt ps (k + 1) * intPow (momentInt ps r) (k + 1)) * momentInt ps k ≤
        (momentInt ps 0 * intPow (momentInt ps (r + 1)) (k + 1)) * momentInt ps k := by
      rw [intPow_succ (momentInt ps r) k, intPow_succ (momentInt ps (r + 1)) k]
      calc
        (momentInt ps (k + 1) * (intPow (momentInt ps r) k * momentInt ps r)) * momentInt ps k
          = (momentInt ps (k + 1) * momentInt ps r) * intPow (momentInt ps r) k * momentInt ps k := by ac_rfl
        _ ≤ (momentInt ps k * momentInt ps (r + 1)) * intPow (momentInt ps r) k * momentInt ps k :=
              mul_le_mul_right_nonneg hstep1 (Int.le_of_lt hMk_pos)
        _ = (momentInt ps k * intPow (momentInt ps r) k) * momentInt ps (r + 1) * momentInt ps k := by ac_rfl
        _ ≤ (momentInt ps 0 * intPow (momentInt ps (r + 1)) k) * momentInt ps (r + 1) * momentInt ps k :=
              mul_le_mul_right_nonneg hstep2 (Int.le_of_lt hMk_pos)
        _ = (momentInt ps 0 * (intPow (momentInt ps (r + 1)) k * momentInt ps (r + 1))) * momentInt ps k := by ac_rfl
    exact le_of_mul_le_mul_right_pos hMk_pos hcomb

theorem moment_lower_by_ratio {ps : List (Int × Int)} (hpos : allPosPairs ps) (hne : ps ≠ [])
    (q : Nat) (hq : 1 ≤ q) :
    ∀ p : Nat,
      momentInt ps q * intPow (momentInt ps q) p ≤
        momentInt ps (q + p) * intPow (momentInt ps (q - 1)) p
  | 0 => by
    rw [Nat.add_zero, intPow_zero, intPow_zero, Int.mul_one]
    exact Int.le_refl _
  | p + 1 => by
    have ih := moment_lower_by_ratio hpos hne q hq p
    have hrat := moment_ratio_monotone hpos hne (q - 1) (q + p) (by omega)
    have hqsub : (q - 1) + 1 = q := by omega
    rw [hqsub] at hrat
    have hMqp_pos : 0 < momentInt ps (q + p) := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons pr rest =>
        cases pr with
        | mk w z => exact momentInt_pos_of_nonempty hpos (q + p)
    have hMq_nn : 0 ≤ momentInt ps q := momentInt_nonneg ps hpos q
    have hMq1_nn : 0 ≤ momentInt ps (q - 1) := momentInt_nonneg ps hpos (q - 1)
    have hstep1 := mul_le_mul_right_nonneg ih hMq_nn
    have hstep2 := mul_le_mul_right_nonneg hrat (intPow_nonneg hMq1_nn p)
    have hcomb :
        (momentInt ps q * intPow (momentInt ps q) (p + 1)) * momentInt ps (q + p) ≤
        (momentInt ps (q + (p + 1)) * intPow (momentInt ps (q - 1)) (p + 1)) * momentInt ps (q + p) := by
      rw [intPow_succ (momentInt ps q) p, intPow_succ (momentInt ps (q - 1)) p]
      have hqp1 : q + (p + 1) = (q + p) + 1 := by omega
      rw [hqp1]
      calc
        (momentInt ps q * (intPow (momentInt ps q) p * momentInt ps q)) * momentInt ps (q + p)
          = (momentInt ps q * intPow (momentInt ps q) p) * momentInt ps q * momentInt ps (q + p) := by ac_rfl
        _ ≤ (momentInt ps (q + p) * intPow (momentInt ps (q - 1)) p) * momentInt ps q * momentInt ps (q + p) :=
              mul_le_mul_right_nonneg hstep1 (Int.le_of_lt hMqp_pos)
        _ = (momentInt ps q * momentInt ps (q + p)) * intPow (momentInt ps (q - 1)) p * momentInt ps (q + p) := by ac_rfl
        _ ≤ (momentInt ps (q - 1) * momentInt ps (q + p + 1)) * intPow (momentInt ps (q - 1)) p * momentInt ps (q + p) :=
              mul_le_mul_right_nonneg hstep2 (Int.le_of_lt hMqp_pos)
        _ = (momentInt ps (q + p + 1) * (intPow (momentInt ps (q - 1)) p * momentInt ps (q - 1))) * momentInt ps (q + p) := by ac_rfl
    exact le_of_mul_le_mul_right_pos hMqp_pos hcomb

-- UNIVERSAL MULTI-CHANNEL MOMENT POWER INEQUALITY:
-- M(q)^(p + q) <= M(0)^p * M(p + q)^q  for ALL p >= 0, q >= 1, and ANY positive channel list!
theorem moment_power_ineq_pq {ps : List (Int × Int)} (hpos : allPosPairs ps) (hne : ps ≠ [])
    (p q : Nat) (hq : 1 ≤ q) :
    intPow (momentInt ps q) (p + q) ≤
      intPow (momentInt ps 0) p * intPow (momentInt ps (p + q)) q := by
  have hup := moment_upper_by_ratio hpos hne (q - 1) q (by omega)
  have hqsub : (q - 1) + 1 = q := by omega
  rw [hqsub] at hup
  have hlo := moment_lower_by_ratio hpos hne q hq p
  have hcomm : q + p = p + q := Nat.add_comm q p
  rw [hcomm] at hlo
  have hup_nn : 0 ≤ momentInt ps q * intPow (momentInt ps (q - 1)) q :=
    Int.mul_nonneg (momentInt_nonneg ps hpos q) (intPow_nonneg (momentInt_nonneg ps hpos (q - 1)) q)
  have hlo_nn : 0 ≤ momentInt ps q * intPow (momentInt ps q) p :=
    Int.mul_nonneg (momentInt_nonneg ps hpos q) (intPow_nonneg (momentInt_nonneg ps hpos q) p)
  have h1 := intPow_le_of_le_nonneg hup_nn hup p
  have h2 := intPow_le_of_le_nonneg hlo_nn hlo q
  rw [intPow_mul_base, intPow_mul_base, ← intPow_mul_exp, ← intPow_mul_exp] at h1
  rw [intPow_mul_base, intPow_mul_base, ← intPow_mul_exp, ← intPow_mul_exp] at h2
  have hMq_pos : 0 < momentInt ps q := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons pr rest =>
      cases pr with
      | mk w z => exact momentInt_pos_of_nonempty hpos q
  have hMq1_pos : 0 < momentInt ps (q - 1) := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons pr rest =>
      cases pr with
      | mk w z => exact momentInt_pos_of_nonempty hpos (q - 1)
  have hC_pos : 0 < intPow (momentInt ps (q - 1)) (q * p) * intPow (momentInt ps q) (q * p) :=
    Int.mul_pos (intPow_pos hMq1_pos (q * p)) (intPow_pos hMq_pos (q * p))
  have h1_rhs_nn : 0 ≤ intPow (momentInt ps 0) p * intPow (momentInt ps q) (q * p) :=
    Int.mul_nonneg (intPow_nonneg (momentInt_nonneg ps hpos 0) p) (Int.le_of_lt (intPow_pos hMq_pos (q * p)))
  have h2_lhs_nn : 0 ≤ intPow (momentInt ps q) q * intPow (momentInt ps q) (p * q) :=
    Int.mul_nonneg (Int.le_of_lt (intPow_pos hMq_pos q)) (Int.le_of_lt (intPow_pos hMq_pos (p * q)))
  have hm1 := mul_le_mul_right_nonneg h1 h2_lhs_nn
  have hm2 := mul_le_mul_left_nonneg h2 h1_rhs_nn
  have hprod := Int.le_trans hm1 hm2
  have hpq : p * q = q * p := Nat.mul_comm p q
  rw [hpq] at hprod
  have hlhs_re :
      (intPow (momentInt ps q) p * intPow (momentInt ps (q - 1)) (q * p)) *
        (intPow (momentInt ps q) q * intPow (momentInt ps q) (q * p)) =
      intPow (momentInt ps q) (p + q) *
        (intPow (momentInt ps (q - 1)) (q * p) * intPow (momentInt ps q) (q * p)) := by
    rw [intPow_add (momentInt ps q) p q]
    ac_rfl
  have hrhs_re :
      (intPow (momentInt ps 0) p * intPow (momentInt ps q) (q * p)) *
        (intPow (momentInt ps (p + q)) q * intPow (momentInt ps (q - 1)) (q * p)) =
      (intPow (momentInt ps 0) p * intPow (momentInt ps (p + q)) q) *
        (intPow (momentInt ps (q - 1)) (q * p) * intPow (momentInt ps q) (q * p)) := by ac_rfl
  rw [hlhs_re, hrhs_re] at hprod
  exact le_of_mul_le_mul_right_pos hC_pos hprod

theorem multichannel_gauge_optimality_pq {ps : List (Int × Int)} (hpos : allPosPairs ps)
    (hne : ps ≠ []) (p q : Nat) (hq : 1 ≤ q) :
    intPow (momentInt ps q) (p + q) ≤
      intPow (momentInt ps (p + q)) q * intPow (momentInt ps 0) p := by
  have h := moment_power_ineq_pq hpos hne p q hq
  rw [Int.mul_comm] at h
  exact h

theorem multichannel_gauge_attained_uniform (ws : List Int) (c : Int) (p q : Nat) :
    intPow (momentInt (ws.map (fun w => (w, c))) q) (p + q) =
      intPow (momentInt (ws.map (fun w => (w, c))) (p + q)) q *
        intPow (momentInt (ws.map (fun w => (w, c))) 0) p := by
  have hmap : ∀ (k : Nat) (xs : List Int),
      momentInt (xs.map (fun w => (w, c))) k = momentInt (xs.map (fun w => (w, c))) 0 * intPow c k := by
    intro k xs
    induction xs with
    | nil =>
      change 0 = 0 * intPow c k
      rw [Int.zero_mul]
    | cons w rest ih =>
      change w * intPow c k + momentInt (rest.map (fun x => (x, c))) k =
        (w * 1 + momentInt (rest.map (fun x => (x, c))) 0) * intPow c k
      rw [ih, Int.mul_one, Int.add_mul]
  rw [hmap q ws, hmap (p + q) ws]
  rw [intPow_mul_base, intPow_mul_base, ← intPow_mul_exp, ← intPow_mul_exp]
  rw [Nat.mul_comm (p + q) q, intPow_add (momentInt (ws.map (fun w => (w, c))) 0) p q]
  ac_rfl

-- Stage-B Gauge-Invariance Conservation Law: 2 * alpha_Sigma(p, q) - beta_w(p, q) = 1
def alphaSigma (p q : Nat) (h : 0 < p + q) : QRat :=
  ⟨(q : Int), 2 * ((p + q : Nat) : Int), by omega⟩

def betaWeight (p q : Nat) (h : 0 < p + q) : QRat :=
  ⟨-(p : Int), ((p + q : Nat) : Int), by omega⟩

theorem gauge_invariance_conservation_pq (p q : Nat) (h : 0 < p + q) :
    qEq (qSub (qMul (qOfInt 2) (alphaSigma p q h)) (betaWeight p q h)) qOne := by
  change
    ((2 * (q : Int)) * ((p + q : Nat) : Int) - (-(p : Int)) * (1 * (2 * ((p + q : Nat) : Int)))) * 1 =
    1 * ((1 * (2 * ((p + q : Nat) : Int))) * ((p + q : Nat) : Int))
  have hpq : ((p + q : Nat) : Int) = (p : Int) + (q : Int) := by omega
  rw [Int.mul_one, Int.one_mul, Int.one_mul]
  have hneg : (-(p : Int)) * (2 * ((p + q : Nat) : Int)) = -((2 * (p : Int)) * ((p + q : Nat) : Int)) := by
    rw [Int.neg_mul]
    have hc : (p : Int) * (2 * ((p + q : Nat) : Int)) = (2 * (p : Int)) * ((p + q : Nat) : Int) := by ac_rfl
    rw [hc]
  rw [hneg, Int.sub_neg, ← Int.add_mul, ← Int.mul_add 2 (q : Int) (p : Int),
      Int.add_comm (q : Int) (p : Int), ← hpq]

theorem smoothquant_breaks_gauge_conservation :
    ¬ qEq (qSub (qMul (qOfInt 2) ⟨1, 4, by decide⟩) qZero) qOne := by
  intro h
  change ((2 * 1) * 1 - 0 * (1 * 4)) * 1 = 1 * ((1 * 4) * 1) at h
  omega

-- Square-Class & Fourth-Power-Class Irrationality Obstructions (Flux-Helicity / Bayt al-Hikma / E_8)
theorem two_not_int_sq : ∀ a b : Int, b ≠ 0 → a * a ≠ 2 * (b * b) := by
  have hnat : ∀ n : Nat, ∀ a b : Nat, b ≤ n → b ≠ 0 → a * a ≠ 2 * (b * b) := by
    intro n
    induction n with
    | zero => intro a b hle hne; omega
    | succ n ih =>
      intro a b hle hne heq
      have ha_even : a % 2 = 0 := by
        have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
        cases hcases with
        | inl h0 => exact h0
        | inr h1 =>
          have hq_def : a = 2 * (a / 2) + 1 := by omega
          generalize hq : a / 2 = q at hq_def
          have hsq : a * a = 4 * (q * q) + 4 * q + 1 := by
            rw [hq_def, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            have h4 : (2 * q) * (2 * q) = 4 * (q * q) := by
              have hc : 4 = 2 * 2 := rfl
              rw [hc]
              ac_rfl
            omega
          omega
      have ha2 : a = 2 * (a / 2) := by omega
      generalize hq : a / 2 = q at ha2
      have hsq2 : 4 * (q * q) = 2 * (b * b) := by
        have h4 : (2 * q) * (2 * q) = 4 * (q * q) := by
          have hc : 4 = 2 * 2 := rfl
          rw [hc]
          ac_rfl
        rw [ha2, h4] at heq
        exact heq
      have hb_sq : b * b = 2 * (q * q) := by omega
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0] at hb_sq
        have hbb : b * b = 0 := by omega
        cases Nat.mul_eq_zero.mp hbb with
        | inl h => exact hne h
        | inr h => exact hne h
      have hq_lt : q < b := by
        cases Nat.lt_or_ge q b with
        | inl hlt => exact hlt
        | inr hge =>
          have h1 : b * b ≤ q * q := Nat.mul_le_mul hge hge
          have h2 : 0 < q * q := Nat.mul_pos (by omega) (by omega)
          omega
      exact ih b q (by omega) hq_ne hb_sq
  intro a b hb heq
  have ha_nat : a.natAbs * a.natAbs = (a * a).natAbs := Eq.symm (Int.natAbs_mul a a)
  have hb_nat : b.natAbs * b.natAbs = (b * b).natAbs := Eq.symm (Int.natAbs_mul b b)
  have h2_nat : (2 * (b * b)).natAbs = 2 * (b * b).natAbs := Int.natAbs_mul 2 (b * b)
  have hnat_eq : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    rw [ha_nat, hb_nat, ← h2_nat, heq]
  have hb_nat_ne : b.natAbs ≠ 0 := by
    intro h0
    exact hb (Int.natAbs_eq_zero.mp h0)
  exact hnat b.natAbs a.natAbs b.natAbs (Nat.le_refl _) hb_nat_ne hnat_eq

theorem two_not_int_fourth_pow : ∀ a b : Int, b ≠ 0 → intPow a 4 ≠ 2 * intPow b 4 := by
  intro a b hb heq
  have ha4 : intPow a 4 = (a * a) * (a * a) := by
    rw [intPow_succ, intPow_succ, intPow_succ, intPow_one]
    ac_rfl
  have hb4 : intPow b 4 = (b * b) * (b * b) := by
    rw [intPow_succ, intPow_succ, intPow_succ, intPow_one]
    ac_rfl
  rw [ha4, hb4] at heq
  have hbb_ne : b * b ≠ 0 := by
    intro h0
    exact hb ((sq_eq_zero_iff b).mp h0)
  exact two_not_int_sq (a * a) (b * b) hbb_ne heq

-- ============================================================================
-- Section 2 (H2 / Real 31B BBP vs Collapse): Signal-Fraction Paradox,
-- Stage-B Invariance, Coherent Emergence Separation & Riccati Contraction
-- ============================================================================

theorem signal_fraction_false_stop_paradox_iff
    {es0 eb0 es1 eb1 : Int} (_hes0 : 0 < es0) (_heb0 : 0 < eb0) (_hes1 : 0 < es1) (_heb1 : 0 < eb1) :
    (es1 * (es0 + eb0) < es0 * (es1 + eb1)) ↔ (es1 * eb0 < es0 * eb1) := by
  rw [Int.mul_add, Int.mul_add]
  have hcomm : es1 * es0 = es0 * es1 := Int.mul_comm es1 es0
  constructor
  · intro h; omega
  · intro h; omega

-- Constructive universal paradox: strictly growing signal energy (g_s > 1) STILL causes
-- vanilla signal_fraction to strictly DROP whenever bulk grows faster (g_b > g_s)!
theorem signal_fraction_drops_despite_strict_signal_growth
    {es eb gs_n gs_d gb_n gb_d : Int}
    (hes : 0 < es) (heb : 0 < eb) (hgsd : 0 < gs_d) (hgbd : 0 < gb_d)
    (hgrow_s : gs_d < gs_n) (hfaster_b : gs_n * gb_d < gb_n * gs_d) :
    (es * gs_d * gb_d < es * gs_n * gb_d) ∧
    ((es * gs_n * gb_d) * (es * gs_d * gb_d + eb * gs_d * gb_d) <
      (es * gs_d * gb_d) * (es * gs_n * gb_d + eb * gb_n * gs_d)) := by
  constructor
  · exact mul_lt_mul_right_pos (mul_lt_mul_left_pos hgrow_s hes) hgbd
  · have hpos_es : 0 < es * gs_d * gb_d := Int.mul_pos (Int.mul_pos hes hgsd) hgbd
    have hpos_eb : 0 < eb * gs_d * gb_d := Int.mul_pos (Int.mul_pos heb hgsd) hgbd
    have hgsn : 0 < gs_n := Int.lt_trans hgsd hgrow_s
    have hgbn : 0 < gb_n := by
      if hp : 0 < gb_n then
        exact hp
      else
        have hnp : gb_n ≤ 0 := by omega
        have hle : gb_n * gs_d ≤ 0 * gs_d := mul_le_mul_right_nonneg hnp (Int.le_of_lt hgsd)
        have h1 : 0 < gs_n * gb_d := Int.mul_pos hgsn hgbd
        rw [Int.zero_mul] at hle
        omega
    have hpos_es' : 0 < es * gs_n * gb_d := Int.mul_pos (Int.mul_pos hes hgsn) hgbd
    have hpos_eb' : 0 < eb * gb_n * gs_d := Int.mul_pos (Int.mul_pos heb hgbn) hgsd
    rw [signal_fraction_false_stop_paradox_iff hpos_es hpos_eb hpos_es' hpos_eb']
    have hbase : 0 < (es * eb) * (gs_d * gb_d) :=
      Int.mul_pos (Int.mul_pos hes heb) (Int.mul_pos hgsd hgbd)
    have hm := mul_lt_mul_left_pos hfaster_b hbase
    have hl : (es * gs_n * gb_d) * (eb * gs_d * gb_d) =
              ((es * eb) * (gs_d * gb_d)) * (gs_n * gb_d) := by ac_rfl
    have hr : (es * gs_d * gb_d) * (eb * gb_n * gs_d) =
              ((es * eb) * (gs_d * gb_d)) * (gb_n * gs_d) := by ac_rfl
    rw [hl, hr]
    exact hm

-- Stage-B Coordinate / Unit-Scale Invariance of Dimensionless Spectral Ratios
theorem stage_b_ratio_scale_invariance {a b c : QRat} (hb : 0 < b.num) (hc : 0 < c.num) :
    qEq (qDivPos (qMul c a) (qMul c b) (Int.mul_pos hc hb)) (qDivPos a b hb) := by
  change ((c.num * a.num) * (c.den * b.den)) * (a.den * b.num) =
         (a.num * b.den) * ((c.den * a.den) * (c.num * b.num))
  ac_rfl

-- Scale-Invariant Coherent Emergence Certificate (separating benign emergence from collapse/hacking)
def isCoherentEmergence (eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin : QRat) : Prop :=
  qLe eSig0 eSig1 ∧
  qLt (qMul tauBbp lamPlus) lamMax ∧
  qLe alignMin align ∧
  qLt rho rhoMax ∧
  qLe entMin ent

theorem coherent_emergence_scale_invariant
    {eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin c : QRat}
    (hc : 0 < c.num)
    (h : isCoherentEmergence eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin) :
    isCoherentEmergence (qMul eSig0 c) (qMul eSig1 c) (qMul lamMax c) (qMul lamPlus c)
      tauBbp align alignMin rho rhoMax ent entMin := by
  refine ⟨qLe_mul_right_nonneg h.1 (Int.le_of_lt hc), ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hlt := qLt_mul_right_pos h.2.1 hc
  exact qLt_of_qLe_of_qLt (qLe_of_qEq (qEq_symm (qMul_assoc tauBbp lamPlus c))) hlt

theorem coherent_emergence_rejects_unaligned
    {eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin : QRat}
    (hbad : qLt align alignMin) :
    ¬ isCoherentEmergence eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin := by
  intro h
  have hle := h.2.2.1
  change align.num * alignMin.den < alignMin.num * align.den at hbad
  change alignMin.num * align.den ≤ align.num * alignMin.den at hle
  omega

theorem coherent_emergence_rejects_entropy_collapse
    {eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin : QRat}
    (hbad : qLt ent entMin) :
    ¬ isCoherentEmergence eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin := by
  intro h
  have hle := h.2.2.2.2
  change ent.num * entMin.den < entMin.num * ent.den at hbad
  change entMin.num * ent.den ≤ ent.num * entMin.den at hle
  omega

theorem coherent_emergence_rejects_riccati_expansion
    {eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin : QRat}
    (hbad : qLe rhoMax rho) :
    ¬ isCoherentEmergence eSig0 eSig1 lamMax lamPlus tauBbp align alignMin rho rhoMax ent entMin := by
  intro h
  have hlt := h.2.2.2.1
  change rho.num * rhoMax.den < rhoMax.num * rho.den at hlt
  change rhoMax.num * rho.den ≤ rho.num * rhoMax.den at hbad
  omega

theorem coherent_emergence_accepts_gemma31b_step80_to_119_l55 :
    isCoherentEmergence
      ⟨22683, 10000000000, by decide⟩
      ⟨24172, 10000000000, by decide⟩
      ⟨24172, 10000000000, by decide⟩
      ⟨19093, 100000000000, by decide⟩
      ⟨5, 1, by decide⟩
      ⟨9998, 10000, by decide⟩
      ⟨7, 10, by decide⟩
      ⟨42174, 100000, by decide⟩
      ⟨618, 1000, by decide⟩
      ⟨17625, 100000, by decide⟩
      ⟨5, 100, by decide⟩ := by
  unfold isCoherentEmergence qLe qLt qMul
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

-- Cross-Shard Opposite-Sign Blindness vs Per-Shard Schatten-2 Energy Obstruction
def vecNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: vecNeg xs

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecNormSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + vecNormSq xs

theorem vecNormSq_nonneg : ∀ v : List Int, 0 ≤ vecNormSq v
  | [] => Int.le_refl 0
  | x :: xs => Int.add_nonneg (sq_nonneg x) (vecNormSq_nonneg xs)

theorem vecNormSq_neg : ∀ v : List Int, vecNormSq (vecNeg v) = vecNormSq v
  | [] => rfl
  | x :: xs => by
    change (-x) * (-x) + vecNormSq (vecNeg xs) = x * x + vecNormSq xs
    rw [Int.neg_mul_neg, vecNormSq_neg xs]

theorem vecAdd_self_neg_normSq_zero : ∀ v : List Int, vecNormSq (vecAdd v (vecNeg v)) = 0
  | [] => rfl
  | x :: xs => by
    change (x + -x) * (x + -x) + vecNormSq (vecAdd xs (vecNeg xs)) = 0
    rw [vecAdd_self_neg_normSq_zero xs]
    have hx : x + -x = 0 := by omega
    rw [hx]
    rfl

theorem cross_shard_opposite_sign_schatten2_separates (v : List Int) (hpos : 0 < vecNormSq v) :
    vecNormSq (vecAdd v (vecNeg v)) = 0 ∧ 0 < vecNormSq v + vecNormSq (vecNeg v) := by
  constructor
  · exact vecAdd_self_neg_normSq_zero v
  · rw [vecNormSq_neg v]
    omega

-- Riccati Contraction Geometric Decay & Golden-Conjugate Rational Bracket
theorem riccati_geometric_decay (e : Nat → QRat) (rho : QRat)
    (hrho : 0 ≤ rho.num)
    (hstep : ∀ t : Nat, qLe (e (t + 1)) (qMul rho (e t))) :
    ∀ k : Nat, qLe (e k) (qMul (qPow rho k) (e 0))
  | 0 => by
    have h1 : qEq (qMul (qPow rho 0) (e 0)) (e 0) := by
      change (1 * (e 0).num) * (e 0).den = (e 0).num * (1 * (e 0).den)
      rw [Int.one_mul, Int.one_mul]
    exact qLe_of_qEq (qEq_symm h1)
  | k + 1 => by
    have ih := riccati_geometric_decay e rho hrho hstep k
    have hs := hstep k
    have hm : qLe (qMul rho (e k)) (qMul rho (qMul (qPow rho k) (e 0))) := by
      have hc := qLe_mul_right_nonneg ih hrho
      exact qLe_trans (qLe_of_qEq (qMul_comm rho (e k)))
        (qLe_trans hc (qLe_of_qEq (qMul_comm (qMul (qPow rho k) (e 0)) rho)))
    have hassoc : qEq (qMul rho (qMul (qPow rho k) (e 0))) (qMul (qPow rho (k + 1)) (e 0)) := by
      change (rho.num * (intPow rho.num k * (e 0).num)) * (intPow rho.den (k + 1) * (e 0).den) =
             (intPow rho.num (k + 1) * (e 0).num) * (rho.den * (intPow rho.den k * (e 0).den))
      rw [intPow_succ rho.num k, intPow_succ rho.den k]
      ac_rfl
    exact qLe_trans hs (qLe_trans hm (qLe_of_qEq hassoc))

theorem riccati_golden_conjugate_bracket :
    (618 : Int) * 618 + 618 * 1000 < 1000 * 1000 ∧
    1000 * 1000 < (619 : Int) * 619 + 619 * 1000 ∧
    (42174 : Int) * 1000 < 618 * 100000 := by
  refine ⟨by decide, by decide, by decide⟩

-- ============================================================================
-- Section 3 (H3 / Convergence C4): Universal Order-k Thue-Morse Polynomial
-- Cancellation, Sharp Leading Residual, Even-Order Palindrome & BF16 Obstruction
-- ============================================================================

def tmSum : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | k + 1, f, x => tmSum k f x - tmSum k f (x + intPow 2 k)

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (n % 2) + popcountAux fuel (n / 2)

def popcount (n : Nat) : Nat := popcountAux n n

def tmSign (i : Nat) : Int :=
  if popcount i % 2 = 0 then 1 else -1

def finIntSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => finIntSum n g + g n

def tmExplicitSum (k : Nat) (f : Int → Int) (x : Int) : Int :=
  finIntSum (2 ^ k) (fun i => tmSign i * f (x + (i : Int)))

theorem finIntSum_add_split (m : Nat) :
    ∀ n : Nat, ∀ g : Nat → Int,
      finIntSum (m + n) g = finIntSum m g + finIntSum n (fun j => g (m + j))
  | 0, g => by
    rw [Nat.add_zero]
    change finIntSum m g = finIntSum m g + 0
    omega
  | n + 1, g => by
    rw [Nat.add_succ]
    change finIntSum (m + n) g + g (m + n) =
      finIntSum m g + (finIntSum n (fun j => g (m + j)) + g (m + n))
    rw [finIntSum_add_split m n g]
    omega

theorem finIntSum_neg (n : Nat) (g : Nat → Int) :
    finIntSum n (fun i => -(g i)) = -(finIntSum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finIntSum n (fun i => -(g i)) + -(g n) = -(finIntSum n g + g n)
    rw [ih]
    omega

theorem popcountAux_zero : ∀ f : Nat, popcountAux f 0 = 0
  | 0 => rfl
  | f + 1 => by
    change 0 + popcountAux f 0 = 0
    rw [popcountAux_zero f]

theorem popcountAux_eq_of_ge : ∀ fuel1 fuel2 n : Nat, n ≤ fuel1 → n ≤ fuel2 →
    popcountAux fuel1 n = popcountAux fuel2 n
  | 0, fuel2, n, h1, _ => by
    have hn : n = 0 := by omega
    rw [hn, popcountAux_zero fuel2]
    rfl
  | fuel1 + 1, 0, n, _, h2 => by
    have hn : n = 0 := by omega
    rw [hn, popcountAux_zero (fuel1 + 1)]
    rfl
  | fuel1 + 1, fuel2 + 1, n, h1, h2 => by
    change (n % 2) + popcountAux fuel1 (n / 2) = (n % 2) + popcountAux fuel2 (n / 2)
    rw [popcountAux_eq_of_ge fuel1 fuel2 (n / 2) (by omega) (by omega)]

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_div2 (n : Nat) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  unfold popcount
  cases n with
  | zero => omega
  | succ m =>
    change (m + 1) % 2 + popcountAux m ((m + 1) / 2) =
      (m + 1) % 2 + popcountAux ((m + 1) / 2) ((m + 1) / 2)
    rw [popcountAux_eq_of_ge m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)]

theorem popcount_add_pow2 : ∀ k i : Nat, i < 2 ^ k → popcount (2 ^ k + i) = popcount i + 1
  | 0, i, hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]
    rfl
  | k + 1, i, hi => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ (k + 1) + i := by
      have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega
    rw [popcount_div2 (2 ^ (k + 1) + i) hpos]
    have hmod : (2 ^ (k + 1) + i) % 2 = i % 2 := by rw [hpow]; omega
    have hdiv : (2 ^ (k + 1) + i) / 2 = 2 ^ k + i / 2 := by rw [hpow]; omega
    rw [hmod, hdiv, popcount_add_pow2 k (i / 2) (by omega)]
    cases i with
    | zero => rfl
    | succ m =>
      rw [popcount_div2 (m + 1) (by omega)]
      omega

theorem tmSign_add_pow2 (k i : Nat) (hi : i < 2 ^ k) :
    tmSign (2 ^ k + i) = -(tmSign i) := by
  unfold tmSign
  rw [popcount_add_pow2 k i hi]
  cases Nat.mod_two_eq_zero_or_one (popcount i) with
  | inl h0 =>
    have h1 : (popcount i + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  | inr h1 =>
    have h0 : (popcount i + 1) % 2 = 0 := by omega
    have hne : popcount i % 2 ≠ 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rfl

theorem natPow2_eq_intPow2 : ∀ k : Nat, ((2 ^ k : Nat) : Int) = intPow 2 k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, intPow_succ, Int.natCast_mul, natPow2_eq_intPow2 k]
    rfl

-- Exact equivalence between recursive tmSum and explicit popcount Thue-Morse sum!
theorem tmSum_eq_explicit (k : Nat) : ∀ f : Int → Int, ∀ x : Int, tmSum k f x = tmExplicitSum k f x := by
  induction k with
  | zero =>
    intro f x
    change f x = 0 + tmSign 0 * f (x + 0)
    have h0 : tmSign 0 = 1 := rfl
    rw [h0, Int.one_mul, Int.add_zero, Int.zero_add]
  | succ k ih =>
    intro f x
    change tmSum k f x - tmSum k f (x + intPow 2 k) =
      finIntSum (2 ^ (k + 1)) (fun i => tmSign i * f (x + (i : Int)))
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, finIntSum_add_split (2 ^ k) (2 ^ k), ih f x, ih f (x + intPow 2 k)]
    unfold tmExplicitSum
    have hright :
        finIntSum (2 ^ k) (fun j => tmSign (2 ^ k + j) * f (x + ((2 ^ k + j : Nat) : Int))) =
        -(finIntSum (2 ^ k) (fun j => tmSign j * f ((x + intPow 2 k) + (j : Int)))) := by
      rw [← finIntSum_neg]
      have hcongr : ∀ m : Nat, m ≤ 2 ^ k →
          finIntSum m (fun j => tmSign (2 ^ k + j) * f (x + ((2 ^ k + j : Nat) : Int))) =
          finIntSum m (fun j => -(tmSign j * f ((x + intPow 2 k) + (j : Int)))) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          change
            finIntSum m (fun j => tmSign (2 ^ k + j) * f (x + ((2 ^ k + j : Nat) : Int))) +
              tmSign (2 ^ k + m) * f (x + ((2 ^ k + m : Nat) : Int)) =
            finIntSum m (fun j => -(tmSign j * f ((x + intPow 2 k) + (j : Int)))) +
              -(tmSign m * f ((x + intPow 2 k) + (m : Int)))
          rw [ihm (by omega), tmSign_add_pow2 k m (by omega)]
          have harg : x + ((2 ^ k + m : Nat) : Int) = (x + intPow 2 k) + (m : Int) := by
            rw [Int.natCast_add, natPow2_eq_intPow2 k, Int.add_assoc]
          rw [harg, Int.neg_mul]
      exact hcongr (2 ^ k) (Nat.le_refl _)
    rw [hright]
    omega

-- Linearity of tmSum
theorem tmSum_zero_fn (k : Nat) : ∀ x : Int, tmSum k (fun _ => 0) x = 0 := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    change tmSum k (fun _ => 0) x - tmSum k (fun _ => 0) (x + intPow 2 k) = 0
    rw [ih x, ih (x + intPow 2 k)]
    rfl

theorem tmSum_add (k : Nat) (f g : Int → Int) :
    ∀ x : Int, tmSum k (fun t => f t + g t) x = tmSum k f x + tmSum k g x := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    change tmSum k (fun t => f t + g t) x - tmSum k (fun t => f t + g t) (x + intPow 2 k) =
      (tmSum k f x - tmSum k f (x + intPow 2 k)) + (tmSum k g x - tmSum k g (x + intPow 2 k))
    rw [ih x, ih (x + intPow 2 k)]
    omega

theorem tmSum_scale (k : Nat) (c : Int) (f : Int → Int) :
    ∀ x : Int, tmSum k (fun t => c * f t) x = c * tmSum k f x := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    change tmSum k (fun t => c * f t) x - tmSum k (fun t => c * f t) (x + intPow 2 k) =
      c * (tmSum k f x - tmSum k f (x + intPow 2 k))
    rw [ih x, ih (x + intPow 2 k), Int.mul_sub]

theorem tmSum_succ_eq_neg_fwdDiff (k : Nat) (f : Int → Int) (x : Int) :
    tmSum (k + 1) f x = -(tmSum k (fun t => f (t + intPow 2 k) - f t) x) := by
  have hsub : ∀ m : Nat, ∀ a b : Int → Int, ∀ y : Int,
      tmSum m (fun t => a t - b t) y = tmSum m a y - tmSum m b y := by
    intro m a b
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro y
      change tmSum m (fun t => a t - b t) y - tmSum m (fun t => a t - b t) (y + intPow 2 m) =
        (tmSum m a y - tmSum m a (y + intPow 2 m)) - (tmSum m b y - tmSum m b (y + intPow 2 m))
      rw [ihm y, ihm (y + intPow 2 m)]
      omega
  have hshift : ∀ m : Nat, ∀ h : Int, ∀ y : Int,
      tmSum m (fun t => f (t + h)) y = tmSum m f (y + h) := by
    intro m h
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro y
      change tmSum m (fun t => f (t + h)) y - tmSum m (fun t => f (t + h)) (y + intPow 2 m) =
        tmSum m f (y + h) - tmSum m f ((y + h) + intPow 2 m)
      rw [ihm y, ihm (y + intPow 2 m)]
      have heq : (y + intPow 2 m) + h = (y + h) + intPow 2 m := by omega
      rw [heq]
  rw [hsub k (fun t => f (t + intPow 2 k)) f x, hshift k (intPow 2 k) x]
  change tmSum k f x - tmSum k f (x + intPow 2 k) = -(tmSum k f (x + intPow 2 k) - tmSum k f x)
  omega

-- Binomial coefficients & exact forward-difference expansion over Int
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => natChoose n j + natChoose n (j + 1)

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natChoose_zero : ∀ n : Nat, natChoose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem natChoose_gt_zero : ∀ n j : Nat, n < j → natChoose n j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, j + 1, h => by
    change natChoose n j + natChoose n (j + 1) = 0
    rw [natChoose_gt_zero n j (by omega), natChoose_gt_zero n (j + 1) (by omega)]

theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    change natChoose n n + natChoose n (n + 1) = 1
    rw [natChoose_self n, natChoose_gt_zero n (n + 1) (by omega)]

theorem natChoose_pred : ∀ n : Nat, natChoose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    change natChoose (n + 1) n + natChoose (n + 1) (n + 1) = n + 2
    rw [natChoose_pred n, natChoose_self (n + 1)]

theorem int_binomial_expansion (x h : Int) :
    ∀ d : Nat, intPow (x + h) d =
      finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j)
  | 0 => by
    change 1 = 0 + (1 : Int) * 1 * 1
    omega
  | d + 1 => by
    rw [intPow_succ, int_binomial_expansion x h d, Int.mul_add]
    have hscale_x :
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) * x =
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x (j + 1)) := by
      have hgen : ∀ m : Nat,
          finIntSum m (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) * x =
          finIntSum m (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x (j + 1)) := by
        intro m
        induction m with
        | zero => change 0 * x = 0; rw [Int.zero_mul]
        | succ m ihm =>
          change (finIntSum m _ + _) * x = finIntSum m _ + _
          rw [Int.add_mul, ihm, Int.mul_assoc, ← intPow_succ x m]
      exact hgen (d + 1)
    have hscale_h :
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) * h =
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) := by
      have hgen : ∀ m : Nat, m ≤ d + 1 →
          finIntSum m (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) * h =
          finIntSum m (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) := by
        intro m
        induction m with
        | zero => intro _; change 0 * h = 0; rw [Int.zero_mul]
        | succ m ihm =>
          intro hm
          change (finIntSum m (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) +
            (natChoose d m : Int) * intPow h (d - m) * intPow x m) * h =
            finIntSum m (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) +
            (natChoose d m : Int) * intPow h (d + 1 - m) * intPow x m
          rw [Int.add_mul, ihm (by omega)]
          have hdsub : d + 1 - m = (d - m) + 1 := by omega
          rw [hdsub, intPow_succ h (d - m)]
          have ht : (natChoose d m : Int) * intPow h (d - m) * intPow x m * h =
                    (natChoose d m : Int) * (intPow h (d - m) * h) * intPow x m := by ac_rfl
          rw [ht]
      exact hgen (d + 1) (Nat.le_refl _)
    rw [hscale_x, hscale_h]
    have hshift_x :
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x (j + 1)) =
        finIntSum (d + 2) (fun j =>
          match j with
          | 0 => 0
          | j' + 1 => (natChoose d j' : Int) * intPow h (d - j') * intPow x (j' + 1)) := by
      have hgen : ∀ m : Nat,
          finIntSum m (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x (j + 1)) =
          finIntSum (m + 1) (fun j =>
            match j with
            | 0 => 0
            | j' + 1 => (natChoose d j' : Int) * intPow h (d - j') * intPow x (j' + 1)) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          change finIntSum m _ + _ = finIntSum (m + 1) _ + _
          rw [ihm]
      exact hgen (d + 1)
    have hpad_h :
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) =
        finIntSum (d + 2) (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) := by
      change finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) =
        finIntSum (d + 1) (fun j => (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) +
          (natChoose d (d + 1) : Int) * intPow h (d + 1 - (d + 1)) * intPow x (d + 1)
      rw [natChoose_gt_zero d (d + 1) (by omega), Int.natCast_zero, Int.zero_mul, Int.zero_mul, Int.add_zero]
    rw [hshift_x, hpad_h]
    have hadd_sum : ∀ m : Nat, ∀ g1 g2 : Nat → Int,
        finIntSum m g1 + finIntSum m g2 = finIntSum m (fun j => g1 j + g2 j) := by
      intro m g1 g2
      induction m with
      | zero => rfl
      | succ m ihm =>
        change (finIntSum m g1 + g1 m) + (finIntSum m g2 + g2 m) =
          finIntSum m (fun j => g1 j + g2 j) + (g1 m + g2 m)
        rw [← ihm]
        omega
    rw [hadd_sum (d + 2)]
    have hterm : ∀ m : Nat, m ≤ d + 2 →
        finIntSum m (fun j =>
          (match j with
           | 0 => 0
           | j' + 1 => (natChoose d j' : Int) * intPow h (d - j') * intPow x (j' + 1)) +
          (natChoose d j : Int) * intPow h (d + 1 - j) * intPow x j) =
        finIntSum m (fun j => (natChoose (d + 1) j : Int) * intPow h (d + 1 - j) * intPow x j) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        change finIntSum m _ + _ = finIntSum m _ + _
        rw [ihm (by omega)]
        cases m with
        | zero =>
          change finIntSum 0 (fun j => (natChoose (d + 1) j : Int) * intPow h (d + 1 - j) * intPow x j) +
              (0 + (natChoose d 0 : Int) * intPow h (d + 1 - 0) * intPow x 0) =
            finIntSum 0 (fun j => (natChoose (d + 1) j : Int) * intPow h (d + 1 - j) * intPow x j) +
              (natChoose (d + 1) 0 : Int) * intPow h (d + 1 - 0) * intPow x 0
          rw [natChoose_zero d, natChoose_zero (d + 1), Int.zero_add]
        | succ j' =>
          change finIntSum (j' + 1) (fun j => (natChoose (d + 1) j : Int) * intPow h (d + 1 - j) * intPow x j) +
              ((natChoose d j' : Int) * intPow h (d - j') * intPow x (j' + 1) +
                (natChoose d (j' + 1) : Int) * intPow h (d + 1 - (j' + 1)) * intPow x (j' + 1)) =
            finIntSum (j' + 1) (fun j => (natChoose (d + 1) j : Int) * intPow h (d + 1 - j) * intPow x j) +
              (natChoose (d + 1) (j' + 1) : Int) * intPow h (d + 1 - (j' + 1)) * intPow x (j' + 1)
          have hsub : d + 1 - (j' + 1) = d - j' := by omega
          have hpas : (natChoose (d + 1) (j' + 1) : Int) =
                      (natChoose d j' : Int) + (natChoose d (j' + 1) : Int) := by
            change ((natChoose d j' + natChoose d (j' + 1) : Nat) : Int) = _
            exact Int.natCast_add _ _
          rw [hsub, hpas, Int.add_mul, Int.add_mul]
    exact hterm (d + 2) (Nat.le_refl _)

theorem fwdDiff_intPow_expansion (d : Nat) (x h : Int) :
    intPow (x + h) d - intPow x d =
      finIntSum d (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) := by
  rw [int_binomial_expansion x h d]
  change finIntSum d (fun j => (natChoose d j : Int) * intPow h (d - j) * intPow x j) +
    (natChoose d d : Int) * intPow h (d - d) * intPow x d - intPow x d = _
  rw [natChoose_self d, Nat.sub_self, intPow_zero]
  have h1 : ((1 : Nat) : Int) * 1 * intPow x d = intPow x d := by
    rw [Int.natCast_one, Int.one_mul, Int.one_mul]
  rw [h1]
  omega

theorem tmSum_finIntSum (k m : Nat) (g : Nat → Int → Int) :
    ∀ x : Int, tmSum k (fun t => finIntSum m (fun j => g j t)) x =
      finIntSum m (fun j => tmSum k (g j) x) := by
  induction m with
  | zero => intro x; exact tmSum_zero_fn k x
  | succ m ihm =>
    intro x
    change tmSum k (fun t => finIntSum m (fun j => g j t) + g m t) x =
      finIntSum m (fun j => tmSum k (g j) x) + tmSum k (g m) x
    rw [tmSum_add k (fun t => finIntSum m (fun j => g j t)) (g m) x, ihm x]

-- MAIN H3 THEOREM 1: Universal Order-k Thue-Morse Cancellation for ALL d < k!
theorem tmSum_monomial_zero : ∀ k d : Nat, d < k → ∀ x : Int,
    tmSum k (fun t => intPow t d) x = 0
  | 0, _, hd, _ => by omega
  | k + 1, d, hd, x => by
    rw [tmSum_succ_eq_neg_fwdDiff]
    have hexp : (fun t => intPow (t + intPow 2 k) d - intPow t d) =
        (fun t => finIntSum d (fun j => (natChoose d j : Int) * intPow (intPow 2 k) (d - j) * intPow t j)) := by
      funext t
      exact fwdDiff_intPow_expansion d t (intPow 2 k)
    rw [hexp, tmSum_finIntSum]
    have hzero : ∀ m : Nat, m ≤ d →
        finIntSum m (fun j => tmSum k (fun t => (natChoose d j : Int) * intPow (intPow 2 k) (d - j) * intPow t j) x) = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        change finIntSum m _ + tmSum k (fun t => ((natChoose d m : Int) * intPow (intPow 2 k) (d - m)) * intPow t m) x = 0
        rw [ihm (by omega), tmSum_scale k ((natChoose d m : Int) * intPow (intPow 2 k) (d - m)) (fun t => intPow t m) x]
        rw [tmSum_monomial_zero k m (by omega) x, Int.mul_zero]
        rfl
    rw [hzero d (Nat.le_refl d)]
    rfl

def evalPolyAux (idx : Nat) : List Int → Int → Int
  | [], _ => 0
  | c :: rest, t => c * intPow t idx + evalPolyAux (idx + 1) rest t

def evalPoly (coeffs : List Int) (t : Int) : Int := evalPolyAux 0 coeffs t

theorem tmSum_evalPolyAux_zero (k : Nat) :
    ∀ (idx : Nat) (coeffs : List Int), idx + coeffs.length ≤ k →
      ∀ x : Int, tmSum k (evalPolyAux idx coeffs) x = 0 := by
  intro idx coeffs
  induction coeffs generalizing idx with
  | nil => intro _ x; exact tmSum_zero_fn k x
  | cons c rest ih =>
    intro hlen x
    change tmSum k (fun t => c * intPow t idx + evalPolyAux (idx + 1) rest t) x = 0
    rw [tmSum_add, tmSum_scale]
    have hdeg : idx < k := by
      change idx + (rest.length + 1) ≤ k at hlen
      omega
    rw [tmSum_monomial_zero k idx hdeg x, Int.mul_zero]
    have hrest : (idx + 1) + rest.length ≤ k := by
      change idx + (rest.length + 1) ≤ k at hlen
      omega
    rw [ih (idx + 1) hrest x]
    rfl

theorem tmSum_poly_zero (k : Nat) (coeffs : List Int) (hlen : coeffs.length ≤ k) (x : Int) :
    tmSum k (evalPoly coeffs) x = 0 :=
  tmSum_evalPolyAux_zero k 0 coeffs (by omega) x

-- MAIN H3 THEOREM 2: Exact Sharp Leading-Order Residual at Degree d = k!
--   tmSum k (fun t => t^k) x = (-1)^k * k! * 2^(k*(k-1)/2)   (independent of x!)
theorem tri_succ (k : Nat) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
    have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      have hL : (m + 2) * (m + 1) = m * (m + 1) + 2 * (m + 1) := Nat.add_mul m 2 (m + 1)
      have hC : m * (m + 1) = (m + 1) * m := Nat.mul_comm m (m + 1)
      rw [hL, hC]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, h1, Nat.add_mul_div_left _ _ (by decide)]

theorem tmSum_monomial_exact_boundary : ∀ k : Nat, ∀ x : Int,
    tmSum k (fun t => intPow t k) x =
      intPow (-1) k * (natFact k : Int) * intPow 2 (k * (k - 1) / 2)
  | 0, x => by
    change 1 = 1 * 1 * 1
    rfl
  | k + 1, x => by
    rw [tmSum_succ_eq_neg_fwdDiff]
    have hexp : (fun t => intPow (t + intPow 2 k) (k + 1) - intPow t (k + 1)) =
        (fun t => finIntSum (k + 1) (fun j => (natChoose (k + 1) j : Int) * intPow (intPow 2 k) (k + 1 - j) * intPow t j)) := by
      funext t
      exact fwdDiff_intPow_expansion (k + 1) t (intPow 2 k)
    rw [hexp, tmSum_finIntSum]
    change -(finIntSum k (fun j => tmSum k (fun t => (natChoose (k + 1) j : Int) * intPow (intPow 2 k) (k + 1 - j) * intPow t j) x) +
      tmSum k (fun t => (natChoose (k + 1) k : Int) * intPow (intPow 2 k) (k + 1 - k) * intPow t k) x) = _
    have hlow : ∀ m : Nat, m ≤ k →
        finIntSum m (fun j => tmSum k (fun t => (natChoose (k + 1) j : Int) * intPow (intPow 2 k) (k + 1 - j) * intPow t j) x) = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        change finIntSum m _ + tmSum k (fun t => ((natChoose (k + 1) m : Int) * intPow (intPow 2 k) (k + 1 - m)) * intPow t m) x = 0
        rw [ihm (by omega), tmSum_scale, tmSum_monomial_zero k m (by omega) x, Int.mul_zero]
        rfl
    rw [hlow k (Nat.le_refl k), Int.zero_add, natChoose_pred k]
    have hsub1 : k + 1 - k = 1 := by omega
    rw [hsub1, intPow_one, tmSum_scale, tmSum_monomial_exact_boundary k x]
    have hsubk : (k + 1) - 1 = k := by omega
    rw [hsubk, tri_succ k, intPow_add 2 (k * (k - 1) / 2) k, intPow_succ (-1) k]
    have hfact : (natFact (k + 1) : Int) = ((k + 1 : Nat) : Int) * (natFact k : Int) := by
      change (((k + 1) * natFact k : Nat) : Int) = _
      exact Int.natCast_mul (k + 1) (natFact k)
    rw [hfact]
    have hneg : ∀ z : Int, -z = z * (-1) := by intro z; omega
    rw [hneg]
    ac_rfl

theorem natFact_pos : ∀ k : Nat, 0 < natFact k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (natFact_pos k)

theorem tmSum_monomial_boundary_nonzero (k : Nat) (c x : Int) (hc : c ≠ 0) :
    tmSum k (fun t => c * intPow t k) x ≠ 0 := by
  rw [tmSum_scale, tmSum_monomial_exact_boundary k x]
  intro h0
  have hneg1 : intPow (-1) k ≠ 0 := by
    intro hz
    have hsq := intPow_neg_one_sq k
    rw [hz, Int.zero_mul] at hsq
    omega
  have hfact : (natFact k : Int) ≠ 0 := by
    have hp := natFact_pos k
    omega
  have hpow2 : intPow 2 (k * (k - 1) / 2) ≠ 0 := by
    have hp : 0 < intPow 2 (k * (k - 1) / 2) := intPow_pos (by decide) _
    omega
  cases Int.mul_eq_zero.mp h0 with
  | inl h => exact hc h
  | inr h =>
    cases Int.mul_eq_zero.mp h with
    | inl h1 =>
      cases Int.mul_eq_zero.mp h1 with
      | inl h2 => exact hneg1 h2
      | inr h2 => exact hfact h2
    | inr h1 => exact hpow2 h1

-- Concrete Order-1..4 Corollaries (Directly explaining wc-opti R05 ABBABAAB & p393)
theorem tm1_ab_deg0_cancel_deg1_leak (c0 c1 x : Int) :
    tmSum 1 (evalPoly [c0, c1]) x = -c1 := by
  have h : evalPoly [c0, c1] = (fun t => c0 * intPow t 0 + (c1 * intPow t 1 + 0)) := rfl
  rw [h, tmSum_add, tmSum_scale, tmSum_monomial_zero 1 0 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_exact_boundary 1 x, tmSum_zero_fn]
  have hv : intPow (-1) 1 * (natFact 1 : Int) * intPow 2 (1 * (1 - 1) / 2) = -1 := rfl
  rw [hv]
  omega

theorem tm2_abba_deg1_cancel_deg2_leak (c0 c1 c2 x : Int) :
    tmSum 2 (evalPoly [c0, c1, c2]) x = 4 * c2 := by
  have h : evalPoly [c0, c1, c2] =
      (fun t => c0 * intPow t 0 + (c1 * intPow t 1 + (c2 * intPow t 2 + 0))) := rfl
  rw [h, tmSum_add, tmSum_scale, tmSum_monomial_zero 2 0 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 2 1 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_exact_boundary 2 x, tmSum_zero_fn]
  have hv : intPow (-1) 2 * (natFact 2 : Int) * intPow 2 (2 * (2 - 1) / 2) = 4 := rfl
  rw [hv]
  omega

theorem tm3_abbabaab_deg2_cancel_deg3_leak (c0 c1 c2 c3 x : Int) :
    tmSum 3 (evalPoly [c0, c1, c2, c3]) x = -48 * c3 := by
  have h : evalPoly [c0, c1, c2, c3] =
      (fun t => c0 * intPow t 0 + (c1 * intPow t 1 + (c2 * intPow t 2 + (c3 * intPow t 3 + 0)))) := rfl
  rw [h, tmSum_add, tmSum_scale, tmSum_monomial_zero 3 0 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 3 1 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 3 2 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_exact_boundary 3 x, tmSum_zero_fn]
  have hv : intPow (-1) 3 * (natFact 3 : Int) * intPow 2 (3 * (3 - 1) / 2) = -48 := rfl
  rw [hv]
  omega

theorem tm4_len16_deg3_cancel_deg4_leak (c0 c1 c2 c3 c4 x : Int) :
    tmSum 4 (evalPoly [c0, c1, c2, c3, c4]) x = 1536 * c4 := by
  have h : evalPoly [c0, c1, c2, c3, c4] =
      (fun t => c0 * intPow t 0 + (c1 * intPow t 1 + (c2 * intPow t 2 + (c3 * intPow t 3 + (c4 * intPow t 4 + 0))))) := rfl
  rw [h, tmSum_add, tmSum_scale, tmSum_monomial_zero 4 0 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 4 1 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 4 2 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_zero 4 3 (by decide) x, Int.mul_zero, Int.zero_add]
  rw [tmSum_add, tmSum_scale, tmSum_monomial_exact_boundary 4 x, tmSum_zero_fn]
  have hv : intPow (-1) 4 * (natFact 4 : Int) * intPow 2 (4 * (4 - 1) / 2) = 1536 := rfl
  rw [hv]
  omega

-- Palindromic Symmetry of Even-Order Thue-Morse (TM_{2m} palindrome, TM_{2m+1} anti-palindrome)
theorem popcount_complement : ∀ k i : Nat, i < 2 ^ k → popcount (2 ^ k - 1 - i) + popcount i = k
  | 0, i, hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]
    rfl
  | k + 1, i, hi => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases Nat.lt_or_ge i (2 ^ k) with
    | inl hlt =>
      have hdecomp : 2 ^ (k + 1) - 1 - i = 2 ^ k + (2 ^ k - 1 - i) := by omega
      rw [hdecomp, popcount_add_pow2 k (2 ^ k - 1 - i) (by omega)]
      have ih := popcount_complement k i hlt
      omega
    | inr hge =>
      have hj_lt : i - 2 ^ k < 2 ^ k := by omega
      have hcomp : 2 ^ (k + 1) - 1 - i = 2 ^ k - 1 - (i - 2 ^ k) := by omega
      have hidecomp : i = 2 ^ k + (i - 2 ^ k) := by omega
      have hpc_i : popcount i = popcount (i - 2 ^ k) + 1 := by
        conv => lhs; rw [hidecomp]
        exact popcount_add_pow2 k (i - 2 ^ k) hj_lt
      rw [hcomp, hpc_i]
      have ih := popcount_complement k (i - 2 ^ k) hj_lt
      omega

theorem tmSign_palindrome_even_order (m i : Nat) (hi : i < 2 ^ (2 * m)) :
    tmSign (2 ^ (2 * m) - 1 - i) = tmSign i := by
  unfold tmSign
  have hc := popcount_complement (2 * m) i hi
  cases Nat.mod_two_eq_zero_or_one (popcount i) with
  | inl h0 =>
    have h0' : popcount (2 ^ (2 * m) - 1 - i) % 2 = 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true h0')]
  | inr h1 =>
    have h1' : popcount (2 ^ (2 * m) - 1 - i) % 2 ≠ 0 := by omega
    have hne : popcount i % 2 ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false hne)]

theorem tmSign_antipalindrome_odd_order (m i : Nat) (hi : i < 2 ^ (2 * m + 1)) :
    tmSign (2 ^ (2 * m + 1) - 1 - i) = -(tmSign i) := by
  unfold tmSign
  have hc := popcount_complement (2 * m + 1) i hi
  cases Nat.mod_two_eq_zero_or_one (popcount i) with
  | inl h0 =>
    have h1' : popcount (2 ^ (2 * m + 1) - 1 - i) % 2 ≠ 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1')]
  | inr h1 =>
    have h0' : popcount (2 ^ (2 * m + 1) - 1 - i) % 2 = 0 := by omega
    have hne : popcount i % 2 ≠ 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0'), ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rfl

-- BF16 Carry Non-Associativity Obstruction (Law-4 Boundary for Rounded Thue-Morse Accumulation)
def bf16RoundScale256 (n : Int) : Int :=
  if 256 ≤ n ∧ n < 512 then
    if n % 2 = 0 then n
    else if ((n - 1) / 2) % 2 = 0 then n - 1 else n + 1
  else n

def bf16AddScale256 (a b : Int) : Int := bf16RoundScale256 (a + b)

theorem bf16_carry_breaks_associativity :
    bf16AddScale256 (bf16AddScale256 256 1) 1 = 256 ∧
    bf16AddScale256 256 (bf16AddScale256 1 1) = 258 ∧
    bf16AddScale256 (bf16AddScale256 256 1) 1 ≠ bf16AddScale256 256 (bf16AddScale256 1 1) := by
  refine ⟨by decide, by decide, by decide⟩

end NumericNexus
