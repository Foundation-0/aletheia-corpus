import Init

set_option maxHeartbeats 4000000

namespace MockingbirdCert

open scoped Rat

/-! Exact rational and integer helpers used by the three certificates. -/

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro heq
    exact Rat.ne_of_lt hab (Rat.le_antisymm (Rat.le_of_lt hab) (by simpa [heq] using Rat.le_of_lt hbc))
  exact Rat.lt_of_le_of_ne hle hne

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right).mpr h1) ((Rat.add_le_add_left).mpr h2)

theorem rat_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  rat_lt_trans ((Rat.add_lt_add_right).mpr h1) ((Rat.add_lt_add_left).mpr h2)

theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h : 0 + 0 ≤ a + b := rat_add_le_add ha hb
  simpa [Rat.zero_add] using h

theorem rat_pow_two (q : Rat) : q ^ (2 : Nat) = q * q := by
  have h : (2 : Nat) = 1 + 1 := by decide
  rw [h, Rat.pow_succ, Rat.pow_one]

theorem rat_pow_add (q : Rat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, ← Rat.mul_assoc]

theorem rat_sq_neg (q : Rat) : (-q) ^ (2 : Nat) = q ^ (2 : Nat) := by
  rw [rat_pow_two, rat_pow_two, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem divInt_nonpos_iff {a b : Int} (hb : 0 < b) : a /. b ≤ 0 ↔ a ≤ 0 := by
  constructor
  · intro h
    have h0 : 0 ≤ -(a /. b) := by
      rw [← Rat.neg_zero]
      exact Rat.neg_le_neg h
    rw [neg_divInt] at h0
    exact Int.zero_le_neg_iff.mp ((divInt_nonneg_iff_of_pos_right hb).mp h0)
  · intro h
    have h0 : 0 ≤ (-a) /. b := (divInt_nonneg_iff_of_pos_right hb).mpr (Int.zero_le_neg_iff.mpr h)
    rw [← neg_divInt] at h0
    have : -(a /. b) ≥ 0 := h0
    rw [← Rat.neg_zero] at this
    exact Rat.neg_le_neg_iff.mp this

theorem divInt_pos_iff {a b : Int} (hb : 0 < b) : 0 < a /. b ↔ 0 < a := by
  constructor
  · intro h
    have hle : 0 ≤ a := (divInt_nonneg_iff_of_pos_right hb).mp (Rat.le_of_lt h)
    have hne : a ≠ 0 := by
      intro hz
      apply Rat.lt_irrefl (0 : Rat)
      simpa [hz, zero_divInt] using h
    exact (Int.lt_iff_le_and_ne).mpr ⟨hle, Ne.symm hne⟩
  · intro h
    have hle : 0 ≤ a /. b := (divInt_nonneg_iff_of_pos_right hb).mpr (Int.le_of_lt h)
    have hne : a /. b ≠ 0 := by
      intro hz
      exact (Int.not_le.mpr h) ((divInt_nonpos_iff hb).mp (by rw [hz]))
    exact Rat.lt_of_le_of_ne hle hne

theorem divInt_le_divInt {a c d : Int} (hd : 0 < d) (h : a ≤ c) : a /. d ≤ c /. d := by
  rw [Rat.le_iff_sub_nonneg, divInt_sub_divInt (Int.ne_of_gt hd) (Int.ne_of_gt hd)]
  exact (divInt_nonneg_iff_of_pos_right (Int.mul_pos hd hd)).mpr <| by
    have : 0 ≤ (c - a) * d := Int.mul_nonneg (Int.sub_nonneg_of_le h) (Int.le_of_lt hd)
    simpa [Int.mul_comm, Int.mul_sub, Int.sub_eq_add_neg] using this

theorem abs_divInt {n d : Int} (hd : 0 < d) : (n /. d).abs = (n.natAbs : Int) /. d := by
  rcases Int.le_total n 0 with h | h
  · have hnd : n /. d ≤ 0 := (divInt_nonpos_iff hd).mpr h
    rw [Rat.abs_of_nonpos hnd, neg_divInt]
    have habs : (n.natAbs : Int) = -n := by
      have hnn : 0 ≤ -n := Int.zero_le_neg_iff.mpr h
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hnn]
    rw [← habs]
  · have hnd : 0 ≤ n /. d := (divInt_nonneg_iff_of_pos_right hd).mpr h
    rw [Rat.abs_of_nonneg hnd, Int.natAbs_of_nonneg h]

theorem rat_le_nonneg_abs (x : Rat) : -x.abs ≤ x ∧ x ≤ x.abs := by
  rcases Rat.nonneg_total x with h | h
  · rw [Rat.abs_of_nonneg h]
    exact ⟨Rat.le_trans (by
      have : -x ≤ -(0 : Rat) := Rat.neg_le_neg h
      simpa using this) h, Rat.le_refl x⟩
  · have hx : x ≤ 0 := by
      have : -(0 : Rat) ≤ -x := by simpa using h
      exact Rat.neg_le_neg_iff.mp this
    rw [Rat.abs_of_nonpos hx, Rat.neg_neg]
    exact ⟨Rat.le_refl x, hx⟩

theorem rat_abs_le {x a : Rat} (ha : 0 ≤ a) : x.abs ≤ a ↔ -a ≤ x ∧ x ≤ a := by
  constructor
  · intro h
    have hx := rat_le_nonneg_abs x
    exact ⟨Rat.le_trans (Rat.neg_le_neg h) hx.1, Rat.le_trans hx.2 h⟩
  · intro ⟨hlo, hhi⟩
    rcases Rat.nonneg_total x with hx | hx
    · rw [Rat.abs_of_nonneg hx]; exact hhi
    · have hxn : x ≤ 0 := by
        have : -(0 : Rat) ≤ -x := by simpa using hx
        exact Rat.neg_le_neg_iff.mp this
      rw [Rat.abs_of_nonpos hxn]
      exact (Rat.neg_le_neg_iff).mp (by simpa using hlo)

theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hx := rat_le_nonneg_abs x
  have hy := rat_le_nonneg_abs y
  have hnn : 0 ≤ x.abs + y.abs := rat_add_nonneg (Rat.abs_nonneg) (Rat.abs_nonneg)
  apply (rat_abs_le hnn).mpr
  constructor
  · rw [Rat.neg_add]
    exact rat_add_le_add hx.1 hy.1
  · exact rat_add_le_add hx.2 hy.2

theorem rat_mul_nonpos {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h : a * b ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hb ha
  simpa using h

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.nonneg_total x with hx | hx
  · rcases Rat.nonneg_total y with hy | hy
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
        Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
    · have hy' : y ≤ 0 := by
        have : -(0 : Rat) ≤ -y := by simpa using hy
        exact Rat.neg_le_neg_iff.mp this
      rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy',
        Rat.abs_of_nonpos (rat_mul_nonpos hx hy'), ← Rat.mul_neg, Rat.neg_neg]
  · have hx' : x ≤ 0 := by
      have : -(0 : Rat) ≤ -x := by simpa using hx
      exact Rat.neg_le_neg_iff.mp this
    rcases Rat.nonneg_total y with hy | hy
    · rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonneg hy,
        Rat.abs_of_nonpos (by
          have : x * y ≤ 0 * y := Rat.mul_le_mul_of_nonneg_right hx' hy
          simpa using this), Rat.neg_mul, Rat.neg_neg]
    · have hy' : y ≤ 0 := by
        have : -(0 : Rat) ≤ -y := by simpa using hy
        exact Rat.neg_le_neg_iff.mp this
      have hxy : 0 ≤ x * y := by
        have : 0 ≤ (-x) * (-y) := Rat.mul_nonneg hx hy
        simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using this
      rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonpos hy', Rat.abs_of_nonneg hxy,
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_sq_nonneg (q : Rat) : 0 ≤ q ^ (2 : Nat) := by
  rw [rat_pow_two, ← rat_abs_mul, rat_pow_two]
  exact Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg

theorem rat_sub_add (a b c : Rat) : a - (b + c) = a - b - c := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

def twoPow (k : Int) : Rat := (2 : Rat) ^ k

theorem two_pos : (0 : Rat) < 2 := (Rat.natCast_pos).mpr (by decide)

theorem two_ne_zero : (2 : Rat) ≠ 0 := Rat.ne_of_gt two_pos

theorem twoPow_pos (k : Int) : 0 < twoPow k := by
  cases k with
  | ofNat n =>
    rw [twoPow, Rat.zpow_natCast]
    exact Rat.pow_pos two_pos
  | negSucc n =>
    rw [twoPow, Int.negSucc_eq, Rat.zpow_neg, ← Int.natCast_add_one, Rat.zpow_natCast]
    exact Rat.inv_pos.mpr (Rat.pow_pos two_pos)

theorem twoPow_neg_mul (k : Int) : twoPow (-k) * twoPow k = 1 := by
  unfold twoPow
  rw [← Rat.zpow_add two_ne_zero, Int.add_left_neg, Rat.zpow_zero]

theorem nat_pow_two (n : Nat) : (2 : Rat) ^ n = ((2 : Nat) ^ n : Rat) :=
  (Rat.natCast_pow 2 n).symm

theorem twoPow_nat (n : Nat) : twoPow n = ((2 : Nat) ^ n : Rat) := by
  rw [twoPow, Rat.zpow_natCast, nat_pow_two]

/-! ## Integer chunk sums, reduction trees, ceiling sandwich, int64 -/

theorem int_chunk_add_comm (a b : Int) : a + b = b + a := Int.add_comm a b

theorem int_chunk_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := Int.add_assoc a b c

theorem int_sum_perm {l₁ l₂ : List Int} (h : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]
  | swap => simpa [List.sum_cons] using Int.add_left_comm ..
  | trans _ _ ih₁ ih₂ => simp [ih₁, ih₂]

inductive RedTree where
  | leaf : Int → RedTree
  | node : RedTree → RedTree → RedTree

def RedTree.foldSum : RedTree → Int
  | .leaf n => n
  | .node a b => a.foldSum + b.foldSum

def RedTree.leaves : RedTree → List Int
  | .leaf n => [n]
  | .node a b => a.leaves ++ b.leaves

theorem redTree_foldSum_eq_leaves (t : RedTree) : t.foldSum = t.leaves.sum := by
  induction t with
  | leaf n => simp [RedTree.foldSum, RedTree.leaves]
  | node a b iha ihb =>
    simp [RedTree.foldSum, RedTree.leaves, List.sum_append_int, iha, ihb, int_chunk_add_assoc]

theorem redTree_foldSum_perm (t₁ t₂ : RedTree) (h : List.Perm t₁.leaves t₂.leaves) :
    t₁.foldSum = t₂.foldSum := by
  rw [redTree_foldSum_eq_leaves, redTree_foldSum_eq_leaves, int_sum_perm h]

def scaledSquare (k : Int) (x : Rat) : Rat := x ^ (2 : Nat) * twoPow k

def ceilTerm (k : Int) (x : Rat) : Int := (scaledSquare k x).ceil

theorem ceilTerm_nonneg (k : Int) (x : Rat) : 0 ≤ ceilTerm k x := by
  have hy : 0 ≤ scaledSquare k x :=
    Rat.mul_nonneg (rat_sq_nonneg x) (Rat.le_of_lt (twoPow_pos k))
  have h : (0 : Rat) ≤ (ceilTerm k x : Rat) := Rat.le_trans hy (Rat.le_ceil _)
  exact (Rat.intCast_le_intCast).mp h

theorem int_sum_nonneg {l : List Int} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    exact Int.add_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem int_sum_le_length_mul {l : List Int} {M : Int}
    (h : ∀ x ∈ l, x ≤ M) : l.sum ≤ (l.length : Int) * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul, Int.one_mul]
    exact Int.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem map_rat_sum_le (l : List Rat) (f g : Rat → Rat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact rat_add_le_add (h x List.mem_cons_self)
      (ih fun z hz => h z (List.mem_cons_of_mem x hz))

theorem map_rat_sum_lt (l : List Rat) (hne : l ≠ []) (f g : Rat → Rat)
    (h : ∀ x ∈ l, f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    cases xs with
    | nil => simpa using h x List.mem_cons_self
    | cons y ys =>
      exact rat_add_lt_add (h x List.mem_cons_self)
        (ih (by simp) fun z hz => h z (List.mem_cons_of_mem x hz))

theorem map_sum_mul_left (c : Rat) (l : List Rat) (f : Rat → Rat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Rat.mul_add]

theorem map_sum_const (c : Rat) (l : List Rat) :
    (l.map (fun _ => c)).sum = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, ih,
      Rat.add_mul, Rat.one_mul, Rat.add_comm]

theorem map_intCast_sum (l : List Int) :
    (l.map (fun n => (n : Rat))).sum = (l.sum : Rat) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Rat.intCast_add]

theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) :
    a ^ (2 : Nat) ≤ b ^ (2 : Nat) := by
  rw [rat_pow_two, rat_pow_two]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h ha) (Rat.mul_le_mul_of_nonneg_left h hb)

theorem magnitude_implies_scaled_square_le (B : Nat) (e : Int) (x : Rat)
    (hx : x.abs ≤ twoPow e) : scaledSquare ((B : Int) - 2 * e) x ≤ twoPow (B : Int) := by
  have hsq : x ^ (2 : Nat) ≤ twoPow e ^ (2 : Nat) := by
    rw [← rat_abs_mul, rat_pow_two, rat_pow_two, rat_abs_mul]
    exact sq_le_sq_of_nonneg Rat.abs_nonneg (Rat.le_of_lt (twoPow_pos e)) hx
  have hpow : twoPow e ^ (2 : Nat) = twoPow (2 * e) := by
    rw [rat_pow_two, twoPow, twoPow, ← Rat.zpow_add two_ne_zero]
    congr 1
    omega
  have hmul := Rat.mul_le_mul_of_nonneg_right (by rw [hpow] at hsq; exact hsq)
      (Rat.le_of_lt (twoPow_pos ((B : Int) - 2 * e)))
  have hshift : twoPow (2 * e) * twoPow ((B : Int) - 2 * e) = twoPow (B : Int) := by
    rw [twoPow, twoPow, twoPow, ← Rat.zpow_add two_ne_zero]
    congr 1
    omega
  rw [scaledSquare]
  apply Rat.le_trans hmul
  rw [hshift]
  exact Rat.le_refl _

theorem magnitude_ceil_le_pow (B : Nat) (e : Int) (x : Rat) (hx : x.abs ≤ twoPow e) :
    ceilTerm ((B : Int) - 2 * e) x ≤ (2 : Int) ^ B := by
  have hle := magnitude_implies_scaled_square_le B e x hx
  have hcast : twoPow (B : Int) = ((2 : Int) ^ B : Rat) := by
    rw [twoPow, Rat.zpow_natCast, ← Rat.intCast_pow]
  rw [hcast] at hle
  exact (Rat.ceil_le_iff).mpr hle

def int64Max : Int := (2 : Int) ^ 63 - 1
def int64Min : Int := -((2 : Int) ^ 63)
def termMax : Int := (2 : Int) ^ 40 - (2 : Int) ^ 17 + 1

theorem termMax_eq : termMax = 1099511496705 := by decide

theorem norm40_count_product : (2 : Int) ^ 23 * termMax ≤ int64Max := by decide

theorem norm40_one_more_overflows : int64Max < ((2 : Int) ^ 23 + 1) * termMax := by decide

theorem int64Min_le_zero : int64Min ≤ 0 := by decide

theorem norm40_termMax_fits_int64 (l : List Int)
    (hlen : l.length ≤ 2 ^ 23) (hnn : ∀ x ∈ l, 0 ≤ x) (hbd : ∀ x ∈ l, x ≤ termMax) :
    int64Min ≤ l.sum ∧ l.sum ≤ int64Max := by
  have hsum0 : 0 ≤ l.sum := int_sum_nonneg hnn
  have hmin : int64Min ≤ l.sum := Int.le_trans int64Min_le_zero hsum0
  have hlenI : (l.length : Int) ≤ (2 : Int) ^ 23 := (Int.ofNat_le).mpr hlen
  have hsum := int_sum_le_length_mul hbd
  have hmul : (l.length : Int) * termMax ≤ (2 : Int) ^ 23 * termMax :=
    Int.mul_le_mul_of_nonneg_right hlenI (by decide : 0 ≤ termMax)
  exact ⟨hmin, Int.le_trans (Int.le_trans hsum hmul) norm40_count_product⟩

theorem norm40_pow_product : ((2 : Int) ^ 23 - 1) * (2 : Int) ^ 40 ≤ int64Max := by decide

theorem norm40_length_fits_int64 (l : List Int)
    (hlen : l.length ≤ 2 ^ 23 - 1) (hnn : ∀ x ∈ l, 0 ≤ x)
    (hbd : ∀ x ∈ l, x ≤ (2 : Int) ^ 40) :
    int64Min ≤ l.sum ∧ l.sum ≤ int64Max := by
  have hsum0 : 0 ≤ l.sum := int_sum_nonneg hnn
  have hmin : int64Min ≤ l.sum := Int.le_trans int64Min_le_zero hsum0
  have hlenI : (l.length : Int) ≤ (2 : Int) ^ 23 - 1 := (Int.ofNat_le).mpr (by
    have : l.length ≤ 2 ^ 23 - 1 := hlen
    exact_mod_cast this)
  have hsum := int_sum_le_length_mul hbd
  have hmul : (l.length : Int) * (2 : Int) ^ 40 ≤ ((2 : Int) ^ 23 - 1) * (2 : Int) ^ 40 :=
    Int.mul_le_mul_of_nonneg_right hlenI (by decide : 0 ≤ (2 : Int) ^ 40)
  exact ⟨hmin, Int.le_trans (Int.le_trans hsum hmul) norm40_pow_product⟩

theorem map_sum_add (l : List Rat) (f g : Rat → Rat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Rat.add_assoc,
      Rat.add_left_comm (g x)]

theorem scaled_cancel (k : Int) (x : Rat) :
    x ^ (2 : Nat) = twoPow (-k) * scaledSquare k x := by
  rw [scaledSquare, ← Rat.mul_assoc, twoPow_neg_mul, Rat.one_mul]

theorem scaled_sum (k : Int) (xs : List Rat) :
    (xs.map (fun x => x ^ (2 : Nat))).sum =
      twoPow (-k) * (xs.map (scaledSquare k)).sum := by
  have hmap : xs.map (fun x => x ^ (2 : Nat)) =
      xs.map (fun x => twoPow (-k) * scaledSquare k x) := by
    apply List.map_congr_left
    intro x _
    exact scaled_cancel k x
  rw [hmap, map_sum_mul_left]

theorem ceil_le_succ (y : Rat) : (y.ceil : Rat) ≤ y + 1 := Rat.le_of_lt (Rat.ceil_lt y)

theorem squared_norm_ceiling_lower (k : Int) (xs : List Rat) :
    (xs.map (fun x => x ^ (2 : Nat))).sum ≤
      twoPow (-k) * (xs.map (fun x => (ceilTerm k x : Rat))).sum := by
  rw [scaled_sum]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.le_of_lt (twoPow_pos (-k)))
  refine map_rat_sum_le xs (scaledSquare k) (fun x => (ceilTerm k x : Rat)) ?_
  intro x _
  exact Rat.le_ceil _

theorem squared_norm_ceiling_upper_le (k : Int) (xs : List Rat) :
    twoPow (-k) * (xs.map (fun x => (ceilTerm k x : Rat))).sum ≤
      (xs.map (fun x => x ^ (2 : Nat))).sum + (xs.length : Rat) * twoPow (-k) := by
  rw [scaled_sum]
  have hpt : 0 ≤ twoPow (-k) := Rat.le_of_lt (twoPow_pos (-k))
  have hsum : (xs.map (fun x => (ceilTerm k x : Rat))).sum ≤
      (xs.map (fun x => scaledSquare k x + 1)).sum := by
    refine map_rat_sum_le xs (fun x => (ceilTerm k x : Rat)) (fun x => scaledSquare k x + 1) ?_
    intro x _
    exact ceil_le_succ _
  have hsplit := map_sum_add xs (scaledSquare k) (fun _ => 1)
  have hone : (xs.map (fun _ => (1 : Rat))).sum = (xs.length : Rat) := by
    rw [map_sum_const, Rat.mul_one]
  have hmul := Rat.mul_le_mul_of_nonneg_left hsum hpt
  rw [hsplit, hone, Rat.mul_add] at hmul
  exact hmul

theorem squared_norm_ceiling_upper_lt (k : Int) (xs : List Rat) (hne : xs ≠ []) :
    twoPow (-k) * (xs.map (fun x => (ceilTerm k x : Rat))).sum <
      (xs.map (fun x => x ^ (2 : Nat))).sum + (xs.length : Rat) * twoPow (-k) := by
  rw [scaled_sum]
  have hpt : 0 < twoPow (-k) := twoPow_pos (-k)
  have hsum : (xs.map (fun x => (ceilTerm k x : Rat))).sum <
      (xs.map (fun x => scaledSquare k x + 1)).sum := by
    refine map_rat_sum_lt xs hne (fun x => (ceilTerm k x : Rat)) (fun x => scaledSquare k x + 1) ?_
    intro x _
    exact Rat.ceil_lt _
  have hsplit := map_sum_add xs (scaledSquare k) (fun _ => 1)
  have hone : (xs.map (fun _ => (1 : Rat))).sum = (xs.length : Rat) := by
    rw [map_sum_const, Rat.mul_one]
  rw [hsplit, hone, Rat.mul_add]
  exact Rat.mul_lt_mul_of_pos_left hsum hpt

theorem squared_norm_ceiling_sandwich (k : Int) (xs : List Rat) (hne : xs ≠ []) :
    (xs.map (fun x => x ^ (2 : Nat))).sum ≤
      twoPow (-k) * (xs.map (fun x => (ceilTerm k x : Rat))).sum ∧
    twoPow (-k) * (xs.map (fun x => (ceilTerm k x : Rat))).sum <
      (xs.map (fun x => x ^ (2 : Nat))).sum + (xs.length : Rat) * twoPow (-k) :=
  ⟨squared_norm_ceiling_lower k xs, squared_norm_ceiling_upper_lt k xs hne⟩

theorem ceil_chunk_sum_perm (k : Int) {l₁ l₂ : List Rat} (h : List.Perm l₁ l₂) :
    (l₁.map (ceilTerm k)).sum = (l₂.map (ceilTerm k)).sum :=
  int_sum_perm (List.Perm.map (ceilTerm k) h)

theorem magnitude_chunk_fits_int64 (e : Int) (xs : List Rat)
    (hlen : xs.length ≤ 2 ^ 23 - 1) (hx : ∀ x ∈ xs, x.abs ≤ twoPow e) :
    int64Min ≤ (xs.map (ceilTerm ((40 : Int) - 2 * e))).sum ∧
      (xs.map (ceilTerm ((40 : Int) - 2 * e))).sum ≤ int64Max := by
  refine norm40_length_fits_int64 (xs.map (ceilTerm ((40 : Int) - 2 * e))) ?_ ?_ ?_
  · simpa using hlen
  · intro t ht
    rcases List.mem_map.mp ht with ⟨x, hxmem, rfl⟩
    exact ceilTerm_nonneg _ x
  · intro t ht
    rcases List.mem_map.mp ht with ⟨x, hxmem, rfl⟩
    exact magnitude_ceil_le_pow 40 e x (hx x hxmem)
