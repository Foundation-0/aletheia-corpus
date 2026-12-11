/-
  MathRetrodictionS1.lean — Pure-Init Lean 4.36.0 Formal Witness for LPI-24
  (Retrodictive Future-Back Inversion & Recursive "Why?" Peeling Applied to Mathematics)

  Zero Mathlib, zero sorry/admit/axiom/unsafe/native_decide/grind/omega/simp/dsimp.
  Every public theorem depends on literal [] axioms (verified via #print axioms and
  leanchecker --fresh RC=0).

  Formalizes four core suites matching Stage-1 pre-registration:
    1. M13: Exact Lakatos Sharp Threshold Trichotomy on Q_Schur (alpha* = 9/2) +
            Exact Rayleigh Tightening Monotonicity / No-Overshoot.
    2. M3:  Extended-Frege Definition Compression Inequality (Delta_K > 0),
            quadratic/cubic family crossover, null-definition penalty, amortization.
    3. M9:  Proof-Term Weakest-Theory Soundness, Drop-One Sharpness, and
            DI-1 (M3 x M9) Silent Axiom-Inflation Rejection Guard.
    4. M14: Zero-Distortion Limit Monotonicity, Absorbing D = 0 Soundness Boundary,
            1-Bit Ex Falso Separation, and Zero-Distortion Pareto Dominance.
-/

namespace MathRetrodictionS1

-- ============================================================================
-- SECTION 0: ZERO-AXIOM PURE-INIT NAT LEMMAS (AVOIDS INIT'S PROPEXT DEPENDENCIES)
-- ============================================================================

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_succ_sub_succ : ∀ a b : Nat, Nat.succ a - Nat.succ b = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

private theorem nat_sub_self : ∀ a : Nat, a - a = 0
  | 0 => rfl
  | a + 1 => (nat_succ_sub_succ a a).trans (nat_sub_self a)

private theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact nat_sub_self a
  | step _ ih =>
    change Nat.pred (a - _) = 0
    rw [ih]
    rfl

private theorem nat_add_sub_cancel_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by
    have h1 : (a + 1) + b = Nat.succ (a + b) := by
      rw [Nat.add_comm (a + 1) b, Nat.add_comm a b]
      rfl
    rw [h1, nat_succ_sub_succ]
    exact nat_add_sub_cancel_left a b

private theorem nat_beq_eq_true : ∀ x y : Nat, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | x + 1, y + 1, h => congrArg Nat.succ (nat_beq_eq_true x y h)

private theorem nat_beq_refl : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => nat_beq_refl x

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE SIGNED-INTEGER ARITHMETIC Z (LITERAL [] AXIOMS)
-- ============================================================================

/-- Signed integer encoded constructively as a pair `(p, n)` denoting `p - n`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

/-- Constructive equality `a = b` in Z: `a.p + b.n = b.p + a.n`. -/
def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n

/-- Constructive order `a <= b` in Z: `a.p + b.n <= b.p + a.n`. -/
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n

/-- Constructive strict order `a < b` in Z: `a.p + b.n < b.p + a.n`. -/
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

theorem eq_refl (a : Z) : eq a a := rfl

theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) :=
    nat_add_congr h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq neg at *
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) :=
    Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right hsum

theorem le_of_eq_left {a b c : Z} (heq : eq a b) (hle : le b c) : le a c :=
  le_trans (Nat.le_of_eq heq) hle

theorem le_of_eq_right {a b c : Z} (hle : le a b) (heq : eq b c) : le a c :=
  le_trans hle (Nat.le_of_eq heq)

theorem lt_of_eq_left {a b c : Z} (heq : eq a b) (hlt : lt b c) : lt a c := by
  unfold eq lt at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) := by
    rw [heq]
    exact Nat.add_lt_add_left hlt (b.p + a.n)
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact Nat.lt_of_add_lt_add_right hsum

theorem not_le_of_lt {a b : Z} (hlt : lt a b) (hle : le b a) : False := by
  unfold lt le at *
  exact Nat.not_lt.mpr hle hlt

theorem le_or_lt (a b : Z) : le b a ∨ lt a b := by
  unfold le lt
  cases Nat.lt_or_ge (a.p + b.n) (b.p + a.n) with
  | inl hlt => exact Or.inr hlt
  | inr hge => exact Or.inl hge

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  unfold le zero add at *
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  exact Nat.add_le_add ha hb

theorem le_mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change 0 + (a.p * b.n + a.n * b.p) ≤ (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  obtain ⟨da, hda⟩ := nat_exists_eq_add_of_le ha
  obtain ⟨db, hdb⟩ := nat_exists_eq_add_of_le hb
  rw [hda, hdb, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
  have h1 :
      ((a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)) + da * db
      = ((a.n * b.n + da * b.n) + (a.n * db + da * db)) + a.n * b.n := by
    have s1 : (a.n * b.n + da * b.n) + (a.n * b.n + a.n * db)
            = ((a.n * b.n + da * b.n) + a.n * db) + a.n * b.n := by
      rw [Nat.add_comm (a.n * b.n) (a.n * db),
          ← Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (a.n * b.n)]
    rw [s1, Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (a.n * b.n) (da * db),
        Nat.add_comm (a.n * b.n) (da * db),
        ← Nat.add_assoc ((a.n * b.n + da * b.n) + a.n * db) (da * db) (a.n * b.n),
        Nat.add_assoc (a.n * b.n + da * b.n) (a.n * db) (da * db)]
  rw [← h1]
  exact Nat.le_add_right _ (da * db)

private theorem nat_two_ab_le_sq_sum (a b : Nat) : a * b + b * a ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hab
    rw [Nat.mul_add, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    have h1 :
        ((a * a + a * d) + (a * a + d * a)) + d * d
        = a * a + ((a * a + a * d) + (d * a + d * d)) := by
      have s1 : (a * a + a * d) + (a * a + d * a) = a * a + ((a * a + a * d) + d * a) := by
        rw [← Nat.add_assoc (a * a + a * d) (a * a) (d * a),
            Nat.add_comm (a * a + a * d) (a * a),
            Nat.add_assoc (a * a) (a * a + a * d) (d * a)]
      rw [s1, Nat.add_assoc (a * a), Nat.add_assoc (a * a + a * d) (d * a) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)
  | inr hba =>
    obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hba
    rw [nat_add_mul, Nat.mul_add, Nat.mul_add, nat_add_mul, nat_add_mul]
    have h1 :
        ((b * b + d * b) + (b * b + b * d)) + d * d
        = ((b * b + d * b) + (b * d + d * d)) + b * b := by
      have s1 : (b * b + d * b) + (b * b + b * d)
              = ((b * b + d * b) + b * d) + b * b := by
        rw [Nat.add_comm (b * b) (b * d),
            ← Nat.add_assoc (b * b + d * b) (b * d) (b * b)]
      rw [s1, Nat.add_assoc ((b * b + d * b) + b * d) (b * b) (d * d),
          Nat.add_comm (b * b) (d * d),
          ← Nat.add_assoc ((b * b + d * b) + b * d) (d * d) (b * b),
          Nat.add_assoc (b * b + d * b) (b * d) (d * d)]
    rw [← h1]
    exact Nat.le_add_right _ (d * d)

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  change 0 + (a.p * a.n + a.n * a.p) ≤ (a.p * a.p + a.n * a.n) + 0
  rw [Nat.zero_add, Nat.add_zero]
  exact nat_two_ab_le_sq_sum a.p a.n

theorem sub_nonneg_of_le {a b : Z} (h : le a b) : le zero (sub b a) := by
  change a.p + b.n ≤ b.p + a.n at h
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
  exact h

theorem sub_lt_zero_of_lt {a b : Z} (h : lt a b) : lt (sub a b) zero := by
  change a.p + b.n < b.p + a.n at h
  change (a.p + b.n) + 0 < 0 + (a.n + b.p)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.n b.p]
  exact h

theorem mul_pos_nat_lt_zero {k : Nat} {a : Z} (hk : 1 ≤ k) (ha : lt a zero) :
    lt (mul (ofNat k) a) zero := by
  change a.p + 0 < 0 + a.n at ha
  change (k * a.p + 0 * a.n) + 0 < 0 + (k * a.n + 0 * a.p)
  rw [Nat.add_zero, Nat.zero_add] at ha
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.zero_add]
  obtain ⟨d, rfl⟩ := nat_exists_eq_add_of_le hk
  rw [Nat.add_comm 1 d, nat_add_mul, nat_add_mul, Nat.one_mul, Nat.one_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left d (Nat.le_of_lt ha)) ha

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a (ofNat 1)) a := by
  unfold eq mul ofNat
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul (ofNat 1) a) a :=
  eq_trans (mul_comm (ofNat 1) a) (mul_one a)

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  rw [nat_add4_swap (a.p * c.p) (b.n * c.p) (b.p * c.n) (a.n * c.n)] at hsum
  rw [nat_add4_swap (b.p * c.p) (a.n * c.p) (a.p * c.n) (b.n * c.n)] at hsum
  rw [Nat.add_comm (a.p * c.p) (b.p * c.n)] at hsum
  have hl :
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
      = (b.p * c.n + a.p * c.p) + (b.n * c.p + a.n * c.n) := by
    rw [nat_add4_swap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
        Nat.add_comm (a.p * c.p) (b.p * c.n), Nat.add_comm (a.n * c.n) (b.n * c.p)]
  have hr :
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
      = (b.p * c.p + a.p * c.n) + (a.n * c.p + b.n * c.n) := by
    rw [nat_add4_swap (b.p * c.p) (b.n * c.n) (a.p * c.n) (a.n * c.p),
        Nat.add_comm (b.n * c.n) (a.n * c.p)]
  rw [hl, hr]
  exact hsum

theorem eq_mul_left (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) :=
  eq_trans (mul_comm c a) (eq_trans (eq_mul_right c h) (mul_comm b c))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) :=
  eq_mul h h

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n)
         + (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n))
       = (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p))
         + ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n
      = a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p
      = a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
        nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg
  rw [Nat.add_comm (a.p * b.n) (a.n * b.p), Nat.add_comm (a.p * b.p) (a.n * b.n)]

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul (ofNat 2) a) := by
  have h2 : eq (ofNat 2) (add (ofNat 1) (ofNat 1)) := rfl
  exact eq_symm (eq_trans (eq_mul_right a h2)
    (eq_trans (add_mul (ofNat 1) (ofNat 1) a) (eq_add (one_mul a) (one_mul a))))

theorem mul_four_swap (a b c d : Z) : eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  have s1 := mul_assoc a b (mul c d)
  have s2 := eq_mul_left a (eq_symm (mul_assoc b c d))
  have s3 := eq_mul_left a (eq_mul_right d (mul_comm b c))
  have s4 := eq_mul_left a (mul_assoc c b d)
  have s5 := eq_symm (mul_assoc a c (mul b d))
  exact eq_trans s1 (eq_trans s2 (eq_trans s3 (eq_trans s4 s5)))

theorem mul_left_comm (a b c : Z) : eq (mul a (mul b c)) (mul b (mul a c)) :=
  eq_trans (eq_symm (mul_assoc a b c))
    (eq_trans (eq_mul_right c (mul_comm a b)) (mul_assoc b a c))

end Z

-- ============================================================================
-- SECTION 2: M13 EXECUTABLE LAKATOS SHARP THRESHOLD TRICHOTOMY (Q_Schur)
-- ============================================================================

/-- Canonical 6-monomial quadratic form basis over `(x, y, z)` (`M2` quotient basis). -/
def qForm3 (cxx cyy czz cxy cyz cxz x y z : Z) : Z :=
  Z.add
    (Z.add
      (Z.add (Z.mul cxx (Z.sq x)) (Z.mul cyy (Z.sq y)))
      (Z.add (Z.mul czz (Z.sq z)) (Z.mul cxy (Z.mul x y))))
    (Z.add (Z.mul cyz (Z.mul y z)) (Z.mul cxz (Z.mul x z)))

theorem qForm3_congr {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x y z : Z}
    (h1 : Z.eq a1 b1) (h2 : Z.eq a2 b2) (h3 : Z.eq a3 b3)
    (h4 : Z.eq a4 b4) (h5 : Z.eq a5 b5) (h6 : Z.eq a6 b6) :
    Z.eq (qForm3 a1 a2 a3 a4 a5 a6 x y z) (qForm3 b1 b2 b3 b4 b5 b6 x y z) :=
  Z.eq_add
    (Z.eq_add
      (Z.eq_add (Z.eq_mul_right _ h1) (Z.eq_mul_right _ h2))
      (Z.eq_add (Z.eq_mul_right _ h3) (Z.eq_mul_right _ h4)))
    (Z.eq_add (Z.eq_mul_right _ h5) (Z.eq_mul_right _ h6))

theorem qForm3_add (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 x y z : Z) :
    Z.eq
      (Z.add (qForm3 a1 a2 a3 a4 a5 a6 x y z) (qForm3 b1 b2 b3 b4 b5 b6 x y z))
      (qForm3 (Z.add a1 b1) (Z.add a2 b2) (Z.add a3 b3)
              (Z.add a4 b4) (Z.add a5 b5) (Z.add a6 b6) x y z) := by
  unfold qForm3
  have sTop := Z.add4_swap
    (Z.add (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
           (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y))))
    (Z.add (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
    (Z.add (Z.add (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
           (Z.add (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y))))
    (Z.add (Z.mul b5 (Z.mul y z)) (Z.mul b6 (Z.mul x z)))
  have sL1 := Z.add4_swap
    (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
    (Z.add (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
    (Z.add (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y)))
  have s12 := Z.eq_trans
    (Z.add4_swap (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)) (Z.mul b1 (Z.sq x)) (Z.mul b2 (Z.sq y)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a1 b1 (Z.sq x))) (Z.eq_symm (Z.add_mul a2 b2 (Z.sq y))))
  have s34 := Z.eq_trans
    (Z.add4_swap (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)) (Z.mul b3 (Z.sq z)) (Z.mul b4 (Z.mul x y)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a3 b3 (Z.sq z))) (Z.eq_symm (Z.add_mul a4 b4 (Z.mul x y))))
  have s56 := Z.eq_trans
    (Z.add4_swap (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)) (Z.mul b5 (Z.mul y z)) (Z.mul b6 (Z.mul x z)))
    (Z.eq_add (Z.eq_symm (Z.add_mul a5 b5 (Z.mul y z))) (Z.eq_symm (Z.add_mul a6 b6 (Z.mul x z))))
  exact Z.eq_trans sTop (Z.eq_add (Z.eq_trans sL1 (Z.eq_add s12 s34)) s56)

theorem qForm3_scale (k a1 a2 a3 a4 a5 a6 x y z : Z) :
    Z.eq
      (Z.mul k (qForm3 a1 a2 a3 a4 a5 a6 x y z))
      (qForm3 (Z.mul k a1) (Z.mul k a2) (Z.mul k a3)
              (Z.mul k a4) (Z.mul k a5) (Z.mul k a6) x y z) := by
  unfold qForm3
  have m1 := Z.mul_add k
    (Z.add (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
           (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y))))
    (Z.add (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
  have mL := Z.mul_add k
    (Z.add (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.add (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
  have m12 := Z.eq_trans
    (Z.mul_add k (Z.mul a1 (Z.sq x)) (Z.mul a2 (Z.sq y)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a1 (Z.sq x))) (Z.eq_symm (Z.mul_assoc k a2 (Z.sq y))))
  have m34 := Z.eq_trans
    (Z.mul_add k (Z.mul a3 (Z.sq z)) (Z.mul a4 (Z.mul x y)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a3 (Z.sq z))) (Z.eq_symm (Z.mul_assoc k a4 (Z.mul x y))))
  have m56 := Z.eq_trans
    (Z.mul_add k (Z.mul a5 (Z.mul y z)) (Z.mul a6 (Z.mul x z)))
    (Z.eq_add (Z.eq_symm (Z.mul_assoc k a5 (Z.mul y z))) (Z.eq_symm (Z.mul_assoc k a6 (Z.mul x z))))
  exact Z.eq_trans m1 (Z.eq_add (Z.eq_trans mL (Z.eq_add m12 m34)) m56)

theorem qForm3_lin_sq (a b c x y z : Z) :
    Z.eq
      (Z.sq (Z.add (Z.add (Z.mul a x) (Z.mul b y)) (Z.mul c z)))
      (qForm3 (Z.sq a) (Z.sq b) (Z.sq c)
              (Z.mul (Z.ofNat 2) (Z.mul a b))
              (Z.mul (Z.ofNat 2) (Z.mul b c))
              (Z.mul (Z.ofNat 2) (Z.mul a c)) x y z) := by
  -- Let u = a*x, v = b*y, w = c*z. Then ((u+v)+w)^2 = (u^2+v^2)+(w^2+2uv)+(2vw+2uw).
  let u := Z.mul a x
  let v := Z.mul b y
  let w := Z.mul c z
  have h_sum2 (r s : Z) :
      Z.eq (Z.sq (Z.add r s)) (Z.add (Z.add (Z.sq r) (Z.sq s)) (Z.mul (Z.ofNat 2) (Z.mul r s))) := by
    unfold Z.sq
    have e1 := Z.add_mul r s (Z.add r s)
    have e2 := Z.eq_add (Z.mul_add r r s) (Z.mul_add s r s)
    have eSwap :
        Z.eq (Z.add (Z.add (Z.mul r r) (Z.mul r s)) (Z.add (Z.mul s r) (Z.mul s s)))
             (Z.add (Z.add (Z.mul r r) (Z.mul s s)) (Z.add (Z.mul r s) (Z.mul s r))) := by
      have p1 := Z.eq_add (Z.eq_refl (Z.add (Z.mul r r) (Z.mul r s)))
                          (Z.add_comm (Z.mul s r) (Z.mul s s))
      have p2 := Z.add4_swap (Z.mul r r) (Z.mul r s) (Z.mul s s) (Z.mul s r)
      exact Z.eq_trans p1 p2
    have e4 := Z.eq_add (Z.eq_refl (Z.add (Z.mul r r) (Z.mul s s)))
      (Z.eq_trans (Z.eq_add (Z.eq_refl (Z.mul r s)) (Z.mul_comm s r))
                  (Z.add_self_eq_two_mul (Z.mul r s)))
    exact Z.eq_trans e1 (Z.eq_trans e2 (Z.eq_trans eSwap e4))
  have step1 := h_sum2 (Z.add u v) w
  have step2 := Z.eq_add
    (Z.eq_add (h_sum2 u v) (Z.eq_refl (Z.sq w)))
    (Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.add_mul u v w))
                (Z.mul_add (Z.ofNat 2) (Z.mul u w) (Z.mul v w)))
  -- Rearrange (((u^2+v^2)+2uv) + w^2) + (2uw + 2vw) into ((u^2+v^2) + (w^2+2uv)) + (2vw+2uw)
  have hReL :
      Z.eq (Z.add (Z.add (Z.add (Z.sq u) (Z.sq v)) (Z.mul (Z.ofNat 2) (Z.mul u v))) (Z.sq w))
           (Z.add (Z.add (Z.sq u) (Z.sq v)) (Z.add (Z.sq w) (Z.mul (Z.ofNat 2) (Z.mul u v)))) :=
    Z.eq_trans
      (Z.add_assoc (Z.add (Z.sq u) (Z.sq v)) (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.sq w))
      (Z.eq_add (Z.eq_refl _) (Z.add_comm (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.sq w)))
  have hReR :
      Z.eq (Z.add (Z.mul (Z.ofNat 2) (Z.mul u w)) (Z.mul (Z.ofNat 2) (Z.mul v w)))
           (Z.add (Z.mul (Z.ofNat 2) (Z.mul v w)) (Z.mul (Z.ofNat 2) (Z.mul u w))) :=
    Z.add_comm _ _
  have hExpand := Z.eq_trans step1 (Z.eq_trans step2 (Z.eq_add hReL hReR))
  -- Factor coefficients out of each of the 6 monomials
  have hu2 : Z.eq (Z.sq u) (Z.mul (Z.sq a) (Z.sq x)) := Z.mul_four_swap a x a x
  have hv2 : Z.eq (Z.sq v) (Z.mul (Z.sq b) (Z.sq y)) := Z.mul_four_swap b y b y
  have hw2 : Z.eq (Z.sq w) (Z.mul (Z.sq c) (Z.sq z)) := Z.mul_four_swap c z c z
  have huv : Z.eq (Z.mul (Z.ofNat 2) (Z.mul u v)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul a b)) (Z.mul x y)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap a x b y))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul a b) (Z.mul x y)))
  have hvw : Z.eq (Z.mul (Z.ofNat 2) (Z.mul v w)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul b c)) (Z.mul y z)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap b y c z))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul b c) (Z.mul y z)))
  have huw : Z.eq (Z.mul (Z.ofNat 2) (Z.mul u w)) (Z.mul (Z.mul (Z.ofNat 2) (Z.mul a c)) (Z.mul x z)) :=
    Z.eq_trans (Z.eq_mul_left (Z.ofNat 2) (Z.mul_four_swap a x c z))
               (Z.eq_symm (Z.mul_assoc (Z.ofNat 2) (Z.mul a c) (Z.mul x z)))
  unfold qForm3
  exact Z.eq_trans hExpand (Z.eq_add (Z.eq_add (Z.eq_add hu2 hv2) (Z.eq_add hw2 huv)) (Z.eq_add hvw huw))

/--
  Denominator-cleared `2 * q * Q_Schur(p/q; x, y, z)`:
    `2 p x^2 + 4 q y^2 + 6 q z^2 - 4 q x y - 8 q y z - 4 q x z`.
-/
def qSchurScaled (p q x y z : Z) : Z :=
  qForm3
    (Z.mul (Z.ofNat 2) p)
    (Z.mul (Z.ofNat 4) q)
    (Z.mul (Z.ofNat 6) q)
    (Z.mul (Z.negOfNat 4) q)
    (Z.mul (Z.negOfNat 8) q)
    (Z.mul (Z.negOfNat 4) q)
    x y z

/--
  Exact Schur-SOS certificate form of `2 * q * Q_Schur(p/q; x, y, z)`:
    `(2 p - 9 q) x^2 + q (-x + 2 y - 2 z)^2 + 2 q (-2 x + 0 y + z)^2`.
-/
def qSchurSOS (p q x y z : Z) : Z :=
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  let s1 := Z.add (Z.add (Z.mul (Z.negOfNat 1) x) (Z.mul (Z.ofNat 2) y)) (Z.mul (Z.negOfNat 2) z)
  let s2 := Z.add (Z.add (Z.mul (Z.negOfNat 2) x) (Z.mul Z.zero y)) (Z.mul (Z.ofNat 1) z)
  Z.add
    (Z.add (Z.mul c0 (Z.sq x)) (Z.mul q (Z.sq s1)))
    (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq s2))

private theorem qSchur_term0_as_qForm3 (c0 x y z : Z) :
    Z.eq (Z.mul c0 (Z.sq x)) (qForm3 c0 Z.zero Z.zero Z.zero Z.zero Z.zero x y z) := by
  unfold qForm3
  have hz1 := Z.zero_mul (Z.sq y)
  have hz2 := Z.zero_mul (Z.sq z)
  have hz3 := Z.zero_mul (Z.mul x y)
  have hz4 := Z.zero_mul (Z.mul y z)
  have hz5 := Z.zero_mul (Z.mul x z)
  have r12 : Z.eq (Z.add (Z.mul c0 (Z.sq x)) (Z.mul Z.zero (Z.sq y))) (Z.mul c0 (Z.sq x)) :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) hz1) (Z.add_zero _)
  have r34 : Z.eq (Z.add (Z.mul Z.zero (Z.sq z)) (Z.mul Z.zero (Z.mul x y))) Z.zero :=
    Z.eq_trans (Z.eq_add hz2 hz3) (Z.add_zero Z.zero)
  have r56 : Z.eq (Z.add (Z.mul Z.zero (Z.mul y z)) (Z.mul Z.zero (Z.mul x z))) Z.zero :=
    Z.eq_trans (Z.eq_add hz4 hz5) (Z.add_zero Z.zero)
  have rL : Z.eq (Z.add (Z.add (Z.mul c0 (Z.sq x)) (Z.mul Z.zero (Z.sq y)))
                        (Z.add (Z.mul Z.zero (Z.sq z)) (Z.mul Z.zero (Z.mul x y))))
                 (Z.mul c0 (Z.sq x)) :=
    Z.eq_trans (Z.eq_add r12 r34) (Z.add_zero _)
  exact Z.eq_symm (Z.eq_trans (Z.eq_add rL r56) (Z.add_zero _))

private theorem coeff_mul_add_cancel (p q : Z) :
    Z.eq
      (Z.add
        (Z.add (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))
               (Z.mul q (Z.sq (Z.negOfNat 1))))
        (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))))
      (Z.mul (Z.ofNat 2) p) := by
  have h1 : Z.eq (Z.sq (Z.negOfNat 1)) (Z.ofNat 1) := rfl
  have h2 : Z.eq (Z.sq (Z.negOfNat 2)) (Z.ofNat 4) := rfl
  have hq1 : Z.eq (Z.mul q (Z.sq (Z.negOfNat 1))) (Z.mul (Z.ofNat 1) q) :=
    Z.eq_trans (Z.eq_mul_left q h1) (Z.mul_comm q (Z.ofNat 1))
  have hq8 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))) (Z.mul (Z.ofNat 8) q) := by
    have t1 := Z.eq_mul_left (Z.mul (Z.ofNat 2) q) h2
    have t2 := Z.mul_comm (Z.mul (Z.ofNat 2) q) (Z.ofNat 4)
    have t3 := Z.eq_symm (Z.mul_assoc (Z.ofNat 4) (Z.ofNat 2) q)
    have t4 : Z.eq (Z.mul (Z.ofNat 4) (Z.ofNat 2)) (Z.ofNat 8) := rfl
    exact Z.eq_trans t1 (Z.eq_trans t2 (Z.eq_trans t3 (Z.eq_mul_right q t4)))
  have hq9 : Z.eq (Z.add (Z.mul (Z.ofNat 1) q) (Z.mul (Z.ofNat 8) q)) (Z.mul (Z.ofNat 9) q) :=
    Z.eq_symm (Z.add_mul (Z.ofNat 1) (Z.ofNat 8) q)
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have hstep1 := Z.eq_add (Z.eq_add (Z.eq_refl c0) hq1) hq8
  have hstep2 := Z.add_assoc c0 (Z.mul (Z.ofNat 1) q) (Z.mul (Z.ofNat 8) q)
  have hstep3 := Z.eq_add (Z.eq_refl c0) hq9
  have hstep4 := Z.add_assoc (Z.mul (Z.ofNat 2) p) (Z.neg (Z.mul (Z.ofNat 9) q)) (Z.mul (Z.ofNat 9) q)
  have hstep5 := Z.eq_add (Z.eq_refl (Z.mul (Z.ofNat 2) p))
    (Z.eq_trans (Z.add_comm (Z.neg (Z.mul (Z.ofNat 9) q)) (Z.mul (Z.ofNat 9) q))
                (Z.add_neg_cancel (Z.mul (Z.ofNat 9) q)))
  exact Z.eq_trans hstep1 (Z.eq_trans hstep2 (Z.eq_trans hstep3
    (Z.eq_trans hstep4 (Z.eq_trans hstep5 (Z.add_zero (Z.mul (Z.ofNat 2) p))))))

private theorem coeff_mul_const_z (q : Z) (c d : Z) (h : Z.eq c d) :
    Z.eq (Z.mul q c) (Z.mul d q) :=
  Z.eq_trans (Z.eq_mul_left q h) (Z.mul_comm q d)

/--
  **Theorem (`M13` Exact Algebraic Identity):**
  For ALL integers `p, q, x, y, z`, `2 q Q_Schur(p/q; x, y, z)` equals the explicit
  Schur-SOS decomposition `(2p - 9q) x^2 + q (-x + 2y - 2z)^2 + 2q (-2x + z)^2`.
-/
theorem lakatos_schur_sos_identity (p q x y z : Z) :
    Z.eq (qSchurScaled p q x y z) (qSchurSOS p q x y z) := by
  apply Z.eq_symm
  unfold qSchurSOS qSchurScaled
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have ht0 := qSchur_term0_as_qForm3 c0 x y z
  have ht1 := Z.eq_trans
    (Z.eq_mul_left q (qForm3_lin_sq (Z.negOfNat 1) (Z.ofNat 2) (Z.negOfNat 2) x y z))
    (qForm3_scale q _ _ _ _ _ _ x y z)
  have ht2 := Z.eq_trans
    (Z.eq_mul_left (Z.mul (Z.ofNat 2) q) (qForm3_lin_sq (Z.negOfNat 2) Z.zero (Z.ofNat 1) x y z))
    (qForm3_scale (Z.mul (Z.ofNat 2) q) _ _ _ _ _ _ x y z)
  have hsum01 := Z.eq_trans (Z.eq_add ht0 ht1) (qForm3_add _ _ _ _ _ _ _ _ _ _ _ _ x y z)
  have hsum012 := Z.eq_trans (Z.eq_add hsum01 ht2) (qForm3_add _ _ _ _ _ _ _ _ _ _ _ _ x y z)
  -- Match each of the 6 exact coefficients cleanly
  have hc1 : Z.eq
      (Z.add (Z.add c0 (Z.mul q (Z.sq (Z.negOfNat 1))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.negOfNat 2))))
      (Z.mul (Z.ofNat 2) p) := coeff_mul_add_cancel p q
  have hc2 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.sq (Z.ofNat 2))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq Z.zero)))
      (Z.mul (Z.ofNat 4) q) := by
    have a1 := Z.zero_add (Z.mul q (Z.sq (Z.ofNat 2)))
    have a2 : Z.eq (Z.mul q (Z.sq (Z.ofNat 2))) (Z.mul (Z.ofNat 4) q) :=
      coeff_mul_const_z q _ (Z.ofNat 4) rfl
    have a3 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq Z.zero)) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add (Z.eq_trans a1 a2) a3) (Z.add_zero _)
  have hc3 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.sq (Z.negOfNat 2))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.ofNat 1))))
      (Z.mul (Z.ofNat 6) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.ofNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq (Z.ofNat 1))) (Z.mul (Z.ofNat 2) q) :=
      Z.mul_one (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.eq_symm (Z.add_mul (Z.ofNat 4) (Z.ofNat 2) q))
  have hc4 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 1) (Z.ofNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) Z.zero))))
      (Z.mul (Z.negOfNat 4) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.negOfNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) Z.zero))) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.add_zero _)
  have hc5 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.ofNat 2) (Z.negOfNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul Z.zero (Z.ofNat 1)))))
      (Z.mul (Z.negOfNat 8) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.negOfNat 8) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul Z.zero (Z.ofNat 1)))) Z.zero :=
      Z.mul_zero (Z.mul (Z.ofNat 2) q)
    exact Z.eq_trans (Z.eq_add a1 a2) (Z.add_zero _)
  have hc6 : Z.eq
      (Z.add (Z.add Z.zero (Z.mul q (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 1) (Z.negOfNat 2)))))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1)))))
      (Z.mul (Z.negOfNat 4) q) := by
    have a1 := Z.eq_trans (Z.zero_add _) (coeff_mul_const_z q _ (Z.ofNat 4) rfl)
    have a2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1))))
                   (Z.mul (Z.negOfNat 8) q) := by
      have c8 : Z.eq (Z.mul (Z.ofNat 2) (Z.mul (Z.negOfNat 2) (Z.ofNat 1))) (Z.negOfNat 4) := rfl
      have t1 := Z.eq_mul_left (Z.mul (Z.ofNat 2) q) c8
      have t2 := Z.mul_comm (Z.mul (Z.ofNat 2) q) (Z.negOfNat 4)
      have t3 := Z.eq_symm (Z.mul_assoc (Z.negOfNat 4) (Z.ofNat 2) q)
      have t4 : Z.eq (Z.mul (Z.negOfNat 4) (Z.ofNat 2)) (Z.negOfNat 8) := rfl
      exact Z.eq_trans t1 (Z.eq_trans t2 (Z.eq_trans t3 (Z.eq_mul_right q t4)))
    have hsum48 : Z.eq (Z.add (Z.ofNat 4) (Z.negOfNat 8)) (Z.negOfNat 4) := rfl
    exact Z.eq_trans (Z.eq_add a1 a2)
      (Z.eq_trans (Z.eq_symm (Z.add_mul (Z.ofNat 4) (Z.negOfNat 8) q))
                  (Z.eq_mul_right q hsum48))
  exact Z.eq_trans hsum012 (qForm3_congr hc1 hc2 hc3 hc4 hc5 hc6)

/--
  **Theorem (`M13` Prove Branch — Exact SOS Certification for `alpha >= 9/2`):**
  Whenever `q >= 0` and `2*p >= 9*q`, `2*q*Q_Schur(p/q; x, y, z) >= 0` for all `(x, y, z)`.
-/
theorem lakatos_schur_psd_of_ge {p q : Z}
    (hq : Z.le Z.zero q) (hge : Z.le (Z.mul (Z.ofNat 9) q) (Z.mul (Z.ofNat 2) p))
    (x y z : Z) :
    Z.le Z.zero (qSchurScaled p q x y z) := by
  have hc0 : Z.le Z.zero (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) :=
    Z.sub_nonneg_of_le hge
  have h2q : Z.le Z.zero (Z.mul (Z.ofNat 2) q) :=
    Z.le_mul_nonneg (Nat.zero_le 2) hq
  let s1 := Z.add (Z.add (Z.mul (Z.negOfNat 1) x) (Z.mul (Z.ofNat 2) y)) (Z.mul (Z.negOfNat 2) z)
  let s2 := Z.add (Z.add (Z.mul (Z.negOfNat 2) x) (Z.mul Z.zero y)) (Z.mul (Z.ofNat 1) z)
  have ht0 := Z.le_mul_nonneg hc0 (Z.sq_nonneg x)
  have ht1 := Z.le_mul_nonneg hq (Z.sq_nonneg s1)
  have ht2 := Z.le_mul_nonneg h2q (Z.sq_nonneg s2)
  have hsos : Z.le Z.zero (qSchurSOS p q x y z) :=
    Z.le_add_nonneg (Z.le_add_nonneg ht0 ht1) ht2
  exact Z.le_of_eq_right hsos (Z.eq_symm (lakatos_schur_sos_identity p q x y z))

/--
  **Theorem (`M13` Refute Witness Evaluation):**
  On the primitive integer ray `(x, y, z) = (2, 5, 4)`, `2*q*Q_Schur` collapses
  identically to `4 * (2*p - 9*q)`.
-/
theorem lakatos_schur_refute_witness_eval (p q : Z) :
    Z.eq
      (qSchurScaled p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4))
      (Z.mul (Z.ofNat 4) (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))) := by
  have hid := lakatos_schur_sos_identity p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)
  unfold qSchurSOS at hid
  let c0 := Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)
  have hsq2 : Z.eq (Z.sq (Z.ofNat 2)) (Z.ofNat 4) := rfl
  have hs1zero : Z.eq
      (Z.add (Z.add (Z.mul (Z.negOfNat 1) (Z.ofNat 2)) (Z.mul (Z.ofNat 2) (Z.ofNat 5)))
             (Z.mul (Z.negOfNat 2) (Z.ofNat 4))) Z.zero := rfl
  have hs2zero : Z.eq
      (Z.add (Z.add (Z.mul (Z.negOfNat 2) (Z.ofNat 2)) (Z.mul Z.zero (Z.ofNat 5)))
             (Z.mul (Z.ofNat 1) (Z.ofNat 4))) Z.zero := rfl
  have ht0 : Z.eq (Z.mul c0 (Z.sq (Z.ofNat 2))) (Z.mul (Z.ofNat 4) c0) :=
    Z.eq_trans (Z.eq_mul_left c0 hsq2) (Z.mul_comm c0 (Z.ofNat 4))
  have ht1 : Z.eq (Z.mul q (Z.sq _)) Z.zero :=
    Z.eq_trans (Z.eq_mul_left q (Z.eq_sq hs1zero)) (Z.mul_zero q)
  have ht2 : Z.eq (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq _)) Z.zero :=
    Z.eq_trans (Z.eq_mul_left (Z.mul (Z.ofNat 2) q) (Z.eq_sq hs2zero))
               (Z.mul_zero (Z.mul (Z.ofNat 2) q))
  have hred : Z.eq
      (Z.add (Z.add (Z.mul c0 (Z.sq (Z.ofNat 2))) (Z.mul q (Z.sq _)))
             (Z.mul (Z.mul (Z.ofNat 2) q) (Z.sq _)))
      (Z.mul (Z.ofNat 4) c0) :=
    Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_add ht0 ht1) (Z.add_zero _)) ht2) (Z.add_zero _)
  exact Z.eq_trans hid hred

/--
  **Theorem (`M13` Refute Branch — Minimal Counterexample for ANY `alpha < 9/2`):**
  Whenever `2*p < 9*q`, the primitive witness `(2, 5, 4)` strictly refutes global PSD.
-/
theorem lakatos_schur_refute_of_lt {p q : Z}
    (hlt : Z.lt (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) :
    Z.lt (qSchurScaled p q (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)) Z.zero := by
  have hsub : Z.lt (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q)) Z.zero :=
    Z.sub_lt_zero_of_lt hlt
  have h4neg : Z.lt (Z.mul (Z.ofNat 4) (Z.sub (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q))) Z.zero :=
    Z.mul_pos_nat_lt_zero (Nat.succ_le_succ (Nat.zero_le 3)) hsub
  exact Z.lt_of_eq_left (lakatos_schur_refute_witness_eval p q) h4neg

/--
  **Theorem (`M13` Sharp Threshold Dichotomy at `alpha* = 9/2`):**
  For `q >= 0`, `Q_Schur(p/q; x, y, z)` is globally PSD if and only if `2*p >= 9*q`.
-/
theorem lakatos_schur_sharp_dichotomy {p q : Z} (hq : Z.le Z.zero q) :
    (∀ x y z, Z.le Z.zero (qSchurScaled p q x y z)) ↔
    Z.le (Z.mul (Z.ofNat 9) q) (Z.mul (Z.ofNat 2) p) := by
  constructor
  · intro hall
    cases Z.le_or_lt (Z.mul (Z.ofNat 2) p) (Z.mul (Z.ofNat 9) q) with
    | inl hge => exact hge
    | inr hlt =>
      have hneg := lakatos_schur_refute_of_lt hlt
      have hpos := hall (Z.ofNat 2) (Z.ofNat 5) (Z.ofNat 4)
      exact False.elim (Z.not_le_of_lt hneg hpos)
  · intro hge x y z
    exact lakatos_schur_psd_of_ge hq hge x y z

/--
  **Theorem (`M13` Rayleigh Tightening Monotonicity & No-Overshoot):**
  If `alpha_k` is refuted on direction `v` (`alpha_k * vAv + vCv < 0`) while `alpha_star`
  is PSD on `v` (`0 <= alpha_star * vAv + vCv`), then the exact Rayleigh cut `-vCv / vAv`
  strictly advances past `alpha_k` AND never overshoots `alpha_star`:
    `alpha_k * vAv < -vCv <= alpha_star * vAv`.
-/
theorem lakatos_rayleigh_tighten_no_overshoot {alphaK alphaStar vAv vCv : Z}
    (href : Z.lt (Z.add (Z.mul alphaK vAv) vCv) Z.zero)
    (hpsd : Z.le Z.zero (Z.add (Z.mul alphaStar vAv) vCv)) :
    Z.lt (Z.mul alphaK vAv) (Z.neg vCv) ∧ Z.le (Z.neg vCv) (Z.mul alphaStar vAv) := by
  constructor
  · change ((Z.mul alphaK vAv).p + vCv.p) + 0 < 0 + ((Z.mul alphaK vAv).n + vCv.n) at href
    change (Z.mul alphaK vAv).p + vCv.p < vCv.n + (Z.mul alphaK vAv).n
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (Z.mul alphaK vAv).n vCv.n] at href
    exact href
  · change 0 + ((Z.mul alphaStar vAv).n + vCv.n) ≤ ((Z.mul alphaStar vAv).p + vCv.p) + 0 at hpsd
    change vCv.n + (Z.mul alphaStar vAv).n ≤ (Z.mul alphaStar vAv).p + vCv.p
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul alphaStar vAv).n vCv.n] at hpsd
    exact hpsd

-- ============================================================================
-- SECTION 3: M3 EXTENDED-FREGE PROOF-DAG COMPRESSION INEQUALITY
-- ============================================================================

/-- Cost profile of a base Frege proof vs an Extended-Frege definition-factored proof. -/
structure EFCompressionSpec where
  kBase : Nat
  kDef : Nat
  kFact : Nat
  deriving DecidableEq, Repr

/-- Net definition compression `Delta_K = kBase - (kDef + kFact)` (truncated Nat). -/
def efDeltaK (s : EFCompressionSpec) : Nat :=
  s.kBase - (s.kDef + s.kFact)

/--
  **Theorem (`M3` Exact Compression Characterization):**
  Positive compression (`1 <= Delta_K`) holds iff `kDef + kFact < kBase`.
-/
theorem ef_delta_k_pos_iff (s : EFCompressionSpec) :
    1 ≤ efDeltaK s ↔ s.kDef + s.kFact < s.kBase := by
  unfold efDeltaK
  constructor
  · intro h
    cases Nat.lt_or_ge (s.kDef + s.kFact) s.kBase with
    | inl hlt => exact hlt
    | inr hge =>
      have hz : s.kBase - (s.kDef + s.kFact) = 0 := nat_sub_eq_zero_of_le hge
      rw [hz] at h
      exact False.elim (Nat.not_succ_le_zero 0 h)
  · intro hlt
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hlt
    -- hd : s.kBase = (s.kDef + s.kFact).succ + d
    have hsub : s.kBase - (s.kDef + s.kFact) = 1 + d := by
      rw [hd, Nat.succ_eq_add_one, Nat.add_assoc (s.kDef + s.kFact) 1 d]
      exact nat_add_sub_cancel_left (s.kDef + s.kFact) (1 + d)
    rw [hsub]
    exact Nat.le_add_right 1 d

/--
  **Theorem (`M3` Quadratic Family Crossover for All `N >= 4`):**
  For a 6-theorem `O(N^2)` family (`kBase = 6 * N * N`) factored via an `O(N)`
  quotient bank (`kDef = 3 * N + 8`) and `O(1)` theorem proofs (`kFact = 24`),
  `Delta_K >= 1` holds unconditionally for every `N >= 4`.
-/
theorem ef_quadratic_family_crossover (N : Nat) (hN : 4 ≤ N) :
    1 ≤ efDeltaK ⟨6 * N * N, 3 * N + 8, 24⟩ := by
  apply (ef_delta_k_pos_iff ⟨6 * N * N, 3 * N + 8, 24⟩).mpr
  obtain ⟨k, rfl⟩ := nat_exists_eq_add_of_le hN
  -- Need: (3 * (4 + k) + 8) + 24 < 6 * (4 + k) * (4 + k)
  -- LHS = 44 + 3k; RHS = 96 + 48k + 6k^2
  have hl : (3 * (4 + k) + 8) + 24 = 44 + 3 * k := by
    rw [Nat.mul_add, Nat.add_assoc (3 * 4) (3 * k) 8, Nat.add_comm (3 * k) 8,
        ← Nat.add_assoc (3 * 4) 8 (3 * k), Nat.add_assoc (3 * 4 + 8) (3 * k) 24,
        Nat.add_comm (3 * k) 24, ← Nat.add_assoc (3 * 4 + 8) 24 (3 * k)]
  have hr : 6 * (4 + k) * (4 + k) = 96 + (48 * k + 6 * (k * k)) := by
    rw [Nat.mul_add 6 4 k, nat_add_mul (6 * 4) (6 * k) (4 + k),
        Nat.mul_add (6 * 4) 4 k, Nat.mul_add (6 * k) 4 k]
    have h6k4 : 6 * k * 4 = 24 * k := by
      rw [Nat.mul_comm (6 * k) 4, ← nat_mul_assoc 4 6 k]
    have h6kk : 6 * k * k = 6 * (k * k) := nat_mul_assoc 6 k k
    have h24k : 6 * 4 * k = 24 * k := rfl
    rw [h6k4, h6kk, h24k]
    rw [Nat.add_assoc (6 * 4 * 4) (24 * k) (24 * k + 6 * (k * k)),
        ← Nat.add_assoc (24 * k) (24 * k) (6 * (k * k)),
        ← nat_add_mul 24 24 k]
  rw [hl, hr]
  have h1 : 44 + 3 * k < 96 + 3 * k := Nat.add_lt_add_right (by decide : 44 < 96) (3 * k)
  have h2 : 3 * k ≤ 48 * k := Nat.mul_le_mul_right k (by decide : 3 ≤ 48)
  have h3 : 96 + 3 * k ≤ 96 + (48 * k + 6 * (k * k)) :=
    Nat.add_le_add_left (Nat.le_trans h2 (Nat.le_add_right (48 * k) (6 * (k * k)))) 96
  exact Nat.lt_of_lt_of_le h1 h3

/--
  **Theorem (`M3` Cubic Superlinear Dominance >= 10x for All `N >= 5`):**
  For an `O(N^3)` triple-sum family (`5 * N^3`) vs `O(N)` quotient EF (`3 * N + 24`),
  the compression ratio strictly exceeds `10x` for every `N >= 5` (sharp: at `N = 4`,
  `360 > 320`; at `N = 5`, `390 < 625`).
-/
theorem ef_cubic_superlinear_dominance (N : Nat) (hN : 5 ≤ N) :
    10 * (3 * N + 24) < 5 * (N * (N * N)) := by
  have h1 : 10 * (3 * N + 24) = 30 * N + 240 := by
    rw [Nat.mul_add, ← nat_mul_assoc 10 3 N]
  rw [h1]
  have hN2 : 25 ≤ N * N := Nat.mul_le_mul hN hN
  have h5N3 : 125 * N ≤ 5 * (N * (N * N)) := by
    have h125 : 125 * N = 5 * (N * 25) := by
      rw [Nat.mul_comm N 25, ← nat_mul_assoc 5 25 N]
    rw [h125]
    exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left N hN2)
  have h240 : 240 < 95 * N := by
    have h475 : 475 ≤ 95 * N := Nat.mul_le_mul_left 95 hN
    exact Nat.lt_of_lt_of_le (by decide : 240 < 475) h475
  have hsplit : 30 * N + 95 * N = 125 * N := (nat_add_mul 30 95 N).symm
  have hlt : 30 * N + 240 < 30 * N + 95 * N := Nat.add_lt_add_left h240 (30 * N)
  rw [hsplit] at hlt
  exact Nat.lt_of_lt_of_le hlt h5N3

/--
  **Theorem (`M3` Matched Null — Non-Factoring Definition Penalty):**
  Introducing a non-factoring definition bank (`1 <= kDef`, `kFact = kBase`)
  strictly increases total cost (`kBase < kDef + kFact`) and forces `Delta_K = 0`.
-/
theorem ef_null_definition_penalty (kBase kDef : Nat) (hDef : 1 ≤ kDef) :
    kBase < kDef + kBase ∧ efDeltaK ⟨kBase, kDef, kBase⟩ = 0 := by
  constructor
  · have hlt : 0 + kBase < kDef + kBase := Nat.add_lt_add_right hDef kBase
    rw [Nat.zero_add] at hlt
    exact hlt
  · unfold efDeltaK
    exact nat_sub_eq_zero_of_le (Nat.le_add_left kBase kDef)

/--
  **Theorem (`M3` Multi-Theorem Amortization Monotonicity):**
  Adding one more theorem whose factored proof is strictly shorter than its base
  proof (`kFactNew < kBaseNew`) strictly increases `Delta_K` once past break-even.
-/
theorem ef_amortization_monotone (s : EFCompressionSpec) (kBaseNew kFactNew : Nat)
    (hBreak : s.kDef + s.kFact ≤ s.kBase)
    (hSave : kFactNew < kBaseNew) :
    efDeltaK s < efDeltaK ⟨s.kBase + kBaseNew, s.kDef, s.kFact + kFactNew⟩ := by
  unfold efDeltaK
  obtain ⟨d1, hd1⟩ := nat_exists_eq_add_of_le hBreak
  obtain ⟨d2, hd2⟩ := nat_exists_eq_add_of_le hSave
  -- hd1 : s.kDef + s.kFact + d1 = s.kBase
  -- hd2 : kFactNew + 1 + d2 = kBaseNew
  have hl : s.kBase - (s.kDef + s.kFact) = d1 := by
    rw [hd1]
    exact nat_add_sub_cancel_left (s.kDef + s.kFact) d1
  have hr : (s.kBase + kBaseNew) - (s.kDef + (s.kFact + kFactNew)) = d1 + (1 + d2) := by
    rw [hd1, hd2, Nat.succ_eq_add_one]
    have hre :
        (s.kDef + s.kFact + d1) + (kFactNew + 1 + d2)
        = (s.kDef + (s.kFact + kFactNew)) + (d1 + (1 + d2)) := by
      rw [Nat.add_assoc (s.kDef + s.kFact) d1 (kFactNew + 1 + d2)]
      rw [Nat.add_assoc kFactNew 1 d2]
      rw [← Nat.add_assoc d1 kFactNew (1 + d2), Nat.add_comm d1 kFactNew,
          Nat.add_assoc kFactNew d1 (1 + d2)]
      rw [← Nat.add_assoc (s.kDef + s.kFact) kFactNew (d1 + (1 + d2))]
      rw [Nat.add_assoc s.kDef s.kFact kFactNew]
    rw [hre]
    exact nat_add_sub_cancel_left (s.kDef + (s.kFact + kFactNew)) (d1 + (1 + d2))
  rw [hl, hr]
  have hpos : 0 < 1 + d2 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 d2)
  have hlt := Nat.add_lt_add_left hpos d1
  rw [Nat.add_zero] at hlt
  exact hlt

-- ============================================================================
-- SECTION 4: M9 PROOF-TERM MINIMIZATION & DI-1 (M3 x M9) AXIOM GUARD
-- ============================================================================

/-- Constructive membership predicate on `List Nat` axiom sets (zero axioms). -/
def MemAx (a : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => a = x ∨ MemAx a xs

/-- Subset relation `u ⊆ g` on axiom lists. -/
def SubsetAx (u g : List Nat) : Prop :=
  ∀ a, MemAx a u → MemAx a g

/-- Remove every occurrence of axiom `target` from `u`. -/
def removeAx (target : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match Nat.beq x target with
    | true => removeAx target xs
    | false => x :: removeAx target xs

private theorem not_mem_removeAx (target : Nat) : ∀ u, ¬ MemAx target (removeAx target u)
  | [], h => h
  | x :: xs, h => by
    unfold removeAx at h
    cases hb : Nat.beq x target with
    | true =>
      rw [hb] at h
      exact not_mem_removeAx target xs h
    | false =>
      rw [hb] at h
      cases h with
      | inl hx =>
        have htrue : Nat.beq x target = true := by
          rw [← hx]
          exact nat_beq_refl target
        rw [hb] at htrue
        exact Bool.noConfusion htrue
      | inr htail => exact not_mem_removeAx target xs htail

/--
  **Theorem (`M9` Weakest-Theory Soundness):**
  If a proof term uses exact axiom footprint `used`, it always typechecks under `used`
  itself (regardless of how many unused ambient axioms `ambient ⊇ used` were originally supplied).
-/
theorem m9_weakest_theory_sound (used : List Nat) : SubsetAx used used :=
  fun _ h => h

/--
  **Theorem (`M9` 100% Drop-One Sharpness):**
  Removing any axiom `a ∈ used` breaks checking (`¬ SubsetAx used (removeAx a used)`).
-/
theorem m9_drop_required_breaks (used : List Nat) (a : Nat) (ha : MemAx a used) :
    ¬ SubsetAx used (removeAx a used) := by
  intro hsub
  exact not_mem_removeAx a used (hsub a ha)

/--
  **Theorem (`M9` Dead-Hypothesis Pruning Preserves Soundness):**
  Any theorem valid under `ambient` with exact footprint `used ⊆ ambient` remains valid
  after dropping any unused hypothesis `dead ∉ used` from `ambient`.
-/
theorem m9_prune_dead_hypothesis {used ambient : List Nat} {dead : Nat}
    (hsub : SubsetAx used ambient) (hdead : ¬ MemAx dead used) :
    SubsetAx used (removeAx dead ambient) := by
  intro a ha
  have hmem := hsub a ha
  have hne : a ≠ dead := fun heq => hdead (heq ▸ ha)
  have go : ∀ g, MemAx a g → MemAx a (removeAx dead g) := by
    intro g
    induction g with
    | nil => intro h; exact False.elim h
    | cons x xs ih =>
      intro h
      unfold removeAx
      cases hb : Nat.beq x dead with
      | true =>
        have hxd : x = dead := nat_beq_eq_true x dead hb
        cases h with
        | inl hax => exact False.elim (hne (hax.trans hxd))
        | inr hxs => exact ih hxs
      | false =>
        cases h with
        | inl hax => exact Or.inl hax
        | inr hxs => exact Or.inr (ih hxs)
  exact go ambient hmem

/-- Strict `DI-1` (`M3 x M9`) admission predicate: positive compression AND zero axiom inflation. -/
def DI1Admitted (baseTotal efTotal : Nat) (baseUsed efUsed : List Nat) : Prop :=
  efTotal < baseTotal ∧ SubsetAx efUsed baseUsed

/--
  **Theorem (`DI-1` `M3 x M9` Silent Axiom-Inflation Guard):**
  If a compressed Extended-Frege proof introduces ANY axiom `a ∈ efUsed` absent from
  `baseUsed` (e.g. silent `Classical.choice`), `DI-1` strictly rejects it even if
  `efTotal < baseTotal`.
-/
theorem m3_m9_di1_axiom_inflation_rejected
    {baseTotal efTotal : Nat} {baseUsed efUsed : List Nat} {a : Nat}
    (hin : MemAx a efUsed) (hout : ¬ MemAx a baseUsed) :
    ¬ DI1Admitted baseTotal efTotal baseUsed efUsed := by
  intro hadm
  exact hout (hadm.2 a hin)

-- ============================================================================
-- SECTION 5: M14 ZERO-DISTORTION LIMIT MONOTONICITY & D = 0 SOUNDNESS BOUNDARY
-- ============================================================================

/-- Triple `(rate, distortion, verifyCost)` unifying lossy compression (`D > 0`) and formal proof (`D = 0`). -/
structure CompressionState where
  rate : Nat
  distortion : Nat
  verifyCost : Nat
  deriving DecidableEq, Repr

/-- Exact mathematical soundness is the absorbing `D = 0` boundary. -/
def IsExactSound (s : CompressionState) : Prop :=
  s.distortion = 0

/-- **Theorem (`M14` Zero-Distortion Characterization):** `D = 0 ↔ IsExactSound`. -/
theorem m14_zero_distortion_iff_sound (s : CompressionState) :
    s.distortion = 0 ↔ IsExactSound s :=
  Iff.rfl

/--
  **Theorem (`M14` Absorbing `D = 0` Monotonicity):**
  Any non-increasing distortion refinement `D_next <= D_curr` starting at `D_curr = 0`
  preserves exact mathematical soundness (`D_next = 0`).
-/
theorem m14_monotone_refinement_preserves_zero {s1 s2 : CompressionState}
    (hmono : s2.distortion ≤ s1.distortion) (hs1 : IsExactSound s1) :
    IsExactSound s2 := by
  unfold IsExactSound at *
  rw [hs1] at hmono
  exact Nat.eq_zero_of_le_zero hmono

/--
  **Theorem (`M14` Sharp 1-Bit *Ex Falso* Separation):**
  Even a single `1`-bit soundness defect (`1 <= D`) breaks `IsExactSound`, establishing
  the sharp non-smooth boundary between `Hone` (`D > 0`) and formal proof (`D = 0`).
-/
theorem m14_nonzero_distortion_breaks_soundness {s : CompressionState}
    (hdefect : 1 ≤ s.distortion) :
    ¬ IsExactSound s := by
  intro hzero
  unfold IsExactSound at hzero
  rw [hzero] at hdefect
  exact Nat.not_succ_le_zero 0 hdefect

/--
  **Theorem (`M14` Zero-Distortion Pareto Dominance):**
  At the `D = 0` boundary, strictly lowering verification cost (`C2 < C1`) with
  non-increasing rate (`R2 <= R1`) and distortion (`D2 <= D1`) strictly Pareto-dominates
  `s1` while preserving exact soundness.
-/
theorem m14_pareto_dominance_at_zero_distortion {s1 s2 : CompressionState}
    (hs1 : IsExactSound s1)
    (hD : s2.distortion ≤ s1.distortion)
    (hR : s2.rate ≤ s1.rate)
    (hC : s2.verifyCost < s1.verifyCost) :
    IsExactSound s2 ∧ s2.rate ≤ s1.rate ∧ s2.verifyCost < s1.verifyCost :=
  ⟨m14_monotone_refinement_preserves_zero hD hs1, hR, hC⟩

end MathRetrodictionS1
