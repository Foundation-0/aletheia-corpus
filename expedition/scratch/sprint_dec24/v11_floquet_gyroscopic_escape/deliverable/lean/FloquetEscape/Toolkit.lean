import Init

open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FloquetEscape

/-! ## 0. Toolkit: order facts, powers and finite sums over a linearly ordered field -/

section Toolkit
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

theorem sq_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact mul_nonneg h h
  · have := mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem sq_pos {x : K} (h : x ≠ 0) : 0 < x * x := by
  have := sq_nonneg x
  by_cases e : x * x = 0
  · exact absurd (by grind) h
  · grind

theorem lt_or_le (a b : K) : a < b ∨ b ≤ a := by grind

theorem mul_le_mul_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have := mul_nonneg hc (show 0 ≤ b - a by grind)
  grind

theorem mul_lt_mul_left {a b c : K} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  have := mul_pos hc (show 0 < b - a by grind)
  grind

theorem pos_of_mul_pos {a b : K} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  rcases lt_or_le 0 b with k | k
  · exact k
  · have := mul_nonneg (a := a) (b := -b) (by grind) (by grind)
    grind

theorem nonneg_of_mul_nonneg {a b : K} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  rcases lt_or_le b 0 with k | k
  · have := mul_pos (a := a) (b := -b) ha (by grind)
    grind
  · exact k

theorem eq_zero_of_mul {a b : K} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  have : a ≠ 0 := by grind
  grind

theorem inv_pos {a : K} (h : 0 < a) : 0 < a⁻¹ := by
  have e : a * a⁻¹ = 1 := by grind
  exact pos_of_mul_pos h (by grind)

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have := mul_pos ha (inv_pos hb); grind

theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have := mul_nonneg ha (show 0 ≤ b⁻¹ by have := inv_pos hb; grind); grind

theorem mul_div_self {b c : K} (hc : 0 < c) : c * (b / c) = b := by
  have : c ≠ 0 := by grind
  grind

theorem le_div_iff {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; have := mul_le_mul_left (c := c) (by grind) h; rw [mul_div_self hc] at this; grind
  · intro h
    rcases lt_or_le (b / c) a with k | k
    · have := mul_lt_mul_left hc k; rw [mul_div_self hc] at this; grind
    · exact k

theorem lt_div_iff {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h; have := mul_lt_mul_left hc h; rw [mul_div_self hc] at this; grind
  · intro h
    rcases lt_or_le a (b / c) with k | k
    · exact k
    · have := mul_le_mul_left (c := c) (by grind) k; rw [mul_div_self hc] at this; grind

theorem abs_lt_of_sq_lt {x c : K} (hc : 0 ≤ c) (h : x * x < c * c) : -c < x ∧ x < c := by
  constructor
  · rcases lt_or_le (-c) x with k | k
    · exact k
    · have := mul_nonneg (a := -x - c) (b := -x + c) (by grind) (by grind); grind
  · rcases lt_or_le x c with k | k
    · exact k
    · have := mul_nonneg (a := x - c) (b := x + c) (by grind) (by grind); grind

/-- Powers, defined here so that nothing depends on the instance chosen for `K`. -/
def pw (r : K) : Nat → K
  | 0 => 1
  | n + 1 => r * pw r n

theorem pw_nonneg {r : K} (h : 0 ≤ r) : ∀ n, 0 ≤ pw r n
  | 0 => by show (0 : K) ≤ 1; grind
  | n + 1 => mul_nonneg h (pw_nonneg h n)

theorem pw_pos {r : K} (h : 0 < r) : ∀ n, 0 < pw r n
  | 0 => by show (0 : K) < 1; grind
  | n + 1 => mul_pos h (pw_pos h n)

theorem pw_mono {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n, pw a n ≤ pw b n
  | 0 => by show (1 : K) ≤ 1; grind
  | n + 1 => by
    have i := pw_mono ha h n
    have j := mul_le_mul_left ha i
    have k := mul_nonneg (show 0 ≤ b - a by grind) (pw_nonneg (r := b) (by grind) n)
    show a * pw a n ≤ b * pw b n
    grind

/-- Natural numbers inside `K`. -/
def nat : Nat → K
  | 0 => 0
  | n + 1 => nat n + 1

theorem nat_nonneg : ∀ n, (0 : K) ≤ nat n
  | 0 => by show (0 : K) ≤ 0; grind
  | n + 1 => by have := nat_nonneg n; show (0 : K) ≤ nat n + 1; grind

theorem nat_pos {n : Nat} (h : 0 < n) : (0 : K) < nat n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := nat_nonneg (K := K) k
  show 0 < nat k + 1
  grind

/-- Every element is below some natural number. True for the rationals (`rat_arch`) and the reals. -/
def Arch (K : Type) [Field K] [LE K] : Prop := ∀ x : K, ∃ n : Nat, x ≤ nat n

theorem bernoulli {e : K} (h : 0 ≤ e) : ∀ n : Nat, 1 + nat n * e ≤ pw (1 + e) n
  | 0 => by show 1 + 0 * e ≤ 1; grind
  | n + 1 => by
    have i := bernoulli h n
    have j := mul_le_mul_left (show 0 ≤ 1 + e by grind) i
    have k := mul_nonneg (nat_nonneg (K := K) n) (mul_nonneg h h)
    show 1 + (nat n + 1) * e ≤ (1 + e) * pw (1 + e) n
    grind

/-- Geometric growth passes every bound. -/
theorem pw_unbounded (A : Arch K) {e : K} (h : 0 < e) (R : K) : ∃ n, R < pw (1 + e) n := by
  obtain ⟨n, hn⟩ := A (R / e)
  have b := bernoulli (e := e) (by grind) n
  have := mul_le_mul_left (show 0 ≤ e by grind) hn
  rw [mul_div_self h] at this
  exact ⟨n, by grind⟩

theorem pw_inv {r : K} (h : r ≠ 0) : ∀ n, pw r n * pw r⁻¹ n = 1
  | 0 => by show (1 : K) * 1 = 1; grind
  | n + 1 => by
    have := pw_inv h n
    show r * pw r n * (r⁻¹ * pw r⁻¹ n) = 1
    grind

theorem pw_anti {r : K} (h : 0 ≤ r) (h1 : r ≤ 1) (m : Nat) : ∀ k, pw r (m + k) ≤ pw r m
  | 0 => by show pw r m ≤ pw r m; grind
  | k + 1 => by
    have i := pw_anti h h1 m k
    have p := pw_nonneg h (m + k)
    have := mul_nonneg (show 0 ≤ 1 - r by grind) p
    show r * pw r (m + k) ≤ _
    grind

theorem pw_grow {b : K} (h : 1 ≤ b) (m : Nat) : ∀ k, pw b m ≤ pw b (m + k)
  | 0 => by show pw b m ≤ pw b m; grind
  | k + 1 => by
    have i := pw_grow h m k
    have := mul_nonneg (show 0 ≤ b - 1 by grind) (pw_nonneg (show 0 ≤ b by grind) (m + k))
    show _ ≤ b * pw b (m + k)
    grind

/-- Geometric decay passes below every positive bound and stays there. -/
theorem pw_vanish (A : Arch K) {r : K} (h : 0 ≤ r) (h1 : r < 1) {e : K} (he : 0 < e) :
    ∃ N, ∀ n, N ≤ n → pw r n < e := by
  by_cases z : r = 0
  · refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show r * pw r k < e
    grind
  · have rp : 0 < r := by grind
    have q : 0 < r⁻¹ - 1 := by
      have := inv_pos rp
      have := mul_pos this (show 0 < 1 - r by grind)
      grind
    obtain ⟨N, hN⟩ := pw_unbounded A q e⁻¹
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
    have a := pw_anti h (by grind) N k
    have b := pw_inv z N
    have c : (1 : K) + (r⁻¹ - 1) = r⁻¹ := by grind
    rw [c] at hN
    have p := pw_pos rp N
    have d := mul_lt_mul_left (mul_pos he p) hN
    have d1 : e * pw r N * e⁻¹ = pw r N := by grind
    have d2 : e * pw r N * pw r⁻¹ N = e := by grind
    rw [d1, d2] at d
    exact Std.lt_of_le_of_lt a d

/-- `f 0 + ... + f (n-1)`. -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    show sum n f + f n = sum n g + g n
    rw [sum_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sum_zero (n : Nat) : sum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sum n _ + 0 = 0; rw [ih]; grind

theorem sum_add (f g : Nat → K) (n : Nat) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => show (0 : K) = 0 + 0; grind
  | succ n ih => show sum n _ + (f n + g n) = (sum n f + f n) + (sum n g + g n); rw [ih]; grind

theorem sum_mul (a : K) (f : Nat → K) (n : Nat) : sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => show (0 : K) = a * 0; grind
  | succ n ih => show sum n _ + a * f n = a * (sum n f + f n); rw [ih]; grind

theorem sum_comm (f : Nat → Nat → K) (m n : Nat) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m fun i => f i j) := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    show sum m _ + sum n (f m) = sum n (fun j => sum m (fun i => f i j) + f m j)
    rw [ih, sum_add]

theorem sum_le {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → sum n f ≤ sum n g
  | 0, _ => Std.le_refl 0
  | n + 1, h => by
    have a := sum_le fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    show sum n f + f n ≤ sum n g + g n
    grind

theorem sum_nonneg {f : Nat → K} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sum n f := by
  have := sum_le h; rw [sum_zero] at this; exact this

theorem sum_eq_zero {f : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ f i) → sum n f = 0 →
    ∀ i, i < n → f i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, e, i, hi => by
    have a := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    have e' : sum n f + f n = 0 := e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | k
    · exact sum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)) (by grind) i k
    · rw [k]; grind

theorem sum_const (c : K) (n : Nat) : sum n (fun _ => c) = nat n * c := by
  induction n with
  | zero => show (0 : K) = 0 * c; grind
  | succ n ih => show sum n _ + c = (nat n + 1) * c; rw [ih]; grind

theorem telescope (f : Nat → K) (n : Nat) : sum n (fun i => f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => show (0 : K) = _; grind
  | succ n ih => show sum n _ + _ = _; rw [ih]; grind

theorem nat_rat (n : Nat) : nat (K := Rat) n = ((n : Int) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => show nat n + 1 = _; rw [ih, Int.natCast_succ, Rat.intCast_add]; rfl

/-- The rationals are Archimedean. -/
theorem rat_arch : Arch Rat := fun x => ⟨(x.floor + 1).toNat, by
  have h := Rat.lt_floor_add_one x
  have k : ((x.floor + 1 : Int) : Rat) ≤ (((x.floor + 1).toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
  rw [nat_rat]; grind⟩
end Toolkit
end FloquetEscape
