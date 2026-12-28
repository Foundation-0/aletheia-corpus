import CodingHomology.Field
/-
Finite sums over `Fin n`, with values in a field, in the integers or in the natural numbers.
-/
namespace CodingHomology

/-- Sum over `Fin n`. -/
def sum {R : Type} [CommSemiring R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + sum fun i => f i.succ

/-- Sum of `f 0, ..., f (n - 1)`. -/
def psum {R : Type} [CommSemiring R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => psum f n + f n

section General
variable {R : Type} [CommSemiring R] {n m : Nat}

theorem sum_congr {f g : Fin n → R} (h : ∀ i, f i = g i) : sum f = sum g := by rw [funext h]

theorem sum_zero : sum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind

theorem sum_add (f g : Fin n → R) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_mul_left (c : R) (f : Fin n → R) : sum (fun i => c * f i) = c * sum f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_mul_right (c : R) (f : Fin n → R) : sum (fun i => f i * c) = sum f * c := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_comm (f : Fin n → Fin m → R) : sum (fun i => sum (f i)) = sum fun j => sum fun i => f i j := by
  induction n with
  | zero => simp only [sum, sum_zero]
  | succ n ih => simp only [sum, ih, sum_add]

/-- A sum with at most one term other than 0. -/
theorem sum_single (i : Fin n) (f : Fin n → R) (h : ∀ j, j ≠ i → f j = 0) : sum f = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [sum]
    revert i
    refine Fin.cases (fun h => ?_) fun k h => ?_
    · rw [sum_congr (g := fun _ => 0) fun j => h j.succ (Fin.succ_ne_zero j), sum_zero]; grind
    · rw [h 0 (Fin.succ_ne_zero k).symm, ih k _ fun j hj => h j.succ fun e => hj (Fin.succ_inj.1 e)]; grind

/-- Picking one term. -/
theorem sum_pick (i : Fin n) (f : Fin n → R) : sum (fun j => (if i = j then 1 else 0) * f j) = f i := by
  rw [sum_single i]
  · rw [ite_eq_left rfl]; grind
  · intro j hj; rw [ite_eq_right fun e => hj e.symm]; grind

theorem psum_congr {f g : Nat → R} (h : ∀ k, k < n → f k = g k) : psum f n = psum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum]; rw [ih fun k hk => h k (by omega), h n (by omega)]

theorem psum_zero : psum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]; grind

theorem psum_add (f g : Nat → R) : psum (fun k => f k + g k) n = psum f n + psum g n := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_mul_left (c : R) (f : Nat → R) : psum (fun k => c * f k) n = c * psum f n := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_head (f : Nat → R) (n : Nat) : psum f (n + 1) = f 0 + psum (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => rw [psum, ih, psum]; grind

theorem psum_split (f : Nat → R) (n k : Nat) : psum f (n + k) = psum f n + psum (fun j => f (n + j)) k := by
  induction k with
  | zero => simp only [psum, Nat.add_zero]; grind
  | succ k ih => rw [← Nat.add_assoc]; simp only [psum, ih]; grind

/-- A long sum in rows of `n` terms. -/
theorem psum_rows (f : Nat → R) (m n : Nat) : psum f (m * n) = psum (fun i => psum (fun j => f (i * n + j)) n) m := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, psum_split, ih]; rfl

theorem sum_val (f : Nat → R) (n : Nat) : sum (fun i : Fin n => f i.val) = psum f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [psum_head, ← ih]; rfl

/-- The function on natural numbers that is 0 from `n` on. -/
def extend (f : Fin n → R) (k : Nat) : R := if h : k < n then f ⟨k, h⟩ else 0

theorem extend_val (f : Fin n → R) (i : Fin n) : extend f i.val = f i := dite_eq_left i.isLt

theorem sum_extend (f : Fin n → R) : sum f = psum (extend f) n := by
  rw [← sum_val]; exact sum_congr fun i => (extend_val f i).symm

theorem sum_psum (f : Fin n → Nat → R) (k : Nat) : sum (fun i => psum (f i) k) = psum (fun j => sum fun i => f i j) k := by
  induction k with
  | zero => simp only [psum, sum_zero]
  | succ k ih => simp only [psum, sum_add, ih]
end General

section Ring
variable {R : Type} [CommRing R] {n : Nat}

theorem sum_sub (f g : Fin n → R) : sum (fun i => f i - g i) = sum f - sum g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_neg (f : Fin n → R) : sum (fun i => -f i) = -sum f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind
end Ring

/-! ### Two lists of numbers behind each other, and a table read row by row -/

section Shapes
variable {α : Type} {m n : Nat}

/-- The entries of `x`, then those of `y`. -/
def join (x : Fin m → α) (y : Fin n → α) : Fin (m + n) → α :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else y ⟨i.val - m, by omega⟩

/-- The first `m` entries. -/
def left (z : Fin (m + n) → α) : Fin m → α := fun i => z ⟨i.val, by omega⟩

/-- The last `n` entries. -/
def right (z : Fin (m + n) → α) : Fin n → α := fun i => z ⟨m + i.val, by omega⟩

theorem left_join (x : Fin m → α) (y : Fin n → α) : left (join x y) = x := by
  funext i; exact dite_eq_left i.isLt

theorem right_join (x : Fin m → α) (y : Fin n → α) : right (join x y) = y := by
  funext i
  have h : ¬ m + i.val < m := by omega
  show (if h : m + i.val < m then _ else _) = _
  rw [dite_eq_right h]
  congr 1; exact Fin.ext (by simp only []; omega)

theorem join_left_right (z : Fin (m + n) → α) : join (left z) (right z) = z := by
  funext i
  unfold join left right
  by_cases h : i.val < m
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]; congr 1; exact Fin.ext (by simp only []; omega)

/-- The position of entry `(i, j)` in a table with rows of length `n`. -/
def place (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
    have h2 := j.isLt
    rw [Nat.succ_mul] at h1; omega⟩

/-- The row of a position. -/
def rowOf (k : Fin (m * n)) : Fin m := ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ k.isLt)⟩

theorem width_pos (k : Fin (m * n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · have := k.isLt; subst h; omega
  · exact h

/-- The column of a position. -/
def colOf (k : Fin (m * n)) : Fin n := ⟨k.val % n, Nat.mod_lt _ (width_pos k)⟩

theorem rowOf_place (i : Fin m) (j : Fin n) : rowOf (place i j) = i := by
  refine Fin.ext ?_
  have h : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  show (i.val * n + j.val) / n = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem colOf_place (i : Fin m) (j : Fin n) : colOf (place i j) = j := by
  refine Fin.ext ?_
  show (i.val * n + j.val) % n = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem place_row_col (k : Fin (m * n)) : place (rowOf k) (colOf k) = k := by
  refine Fin.ext ?_
  show k.val / n * n + k.val % n = k.val
  rw [Nat.mul_comm]; exact Nat.div_add_mod _ _

theorem place_inj {i i' : Fin m} {j j' : Fin n} : place i j = place i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h; exact ⟨by rw [← rowOf_place i j, h, rowOf_place], by rw [← colOf_place i j, h, colOf_place]⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A table written as one list, row by row. -/
def flat (t : Fin m → Fin n → α) : Fin (m * n) → α := fun k => t (rowOf k) (colOf k)

/-- A list read as a table. -/
def table (v : Fin (m * n) → α) : Fin m → Fin n → α := fun i j => v (place i j)

theorem table_flat (t : Fin m → Fin n → α) : table (flat t) = t := by
  funext i j; unfold table flat; rw [rowOf_place, colOf_place]

theorem flat_table (v : Fin (m * n) → α) : flat (table v) = v := by
  funext k; show v (place (rowOf k) (colOf k)) = v k; rw [place_row_col]

variable {R : Type} [CommSemiring R]

theorem sum_join (x : Fin m → R) (y : Fin n → R) : sum (join x y) = sum x + sum y := by
  rw [sum_extend, psum_split, sum_extend x, sum_extend y]
  congr 1
  · refine psum_congr fun k hk => ?_
    unfold extend join; rw [dite_eq_left (by omega), dite_eq_left hk, dite_eq_left hk]
  · refine psum_congr fun k hk => ?_
    unfold extend join
    rw [dite_eq_left (by omega), dite_eq_right (by show ¬ m + k < m; omega), dite_eq_left hk]
    congr 1; exact Fin.ext (by simp only []; omega)

theorem sum_split (z : Fin (m + n) → R) : sum z = sum (left z) + sum (right z) := by
  rw [← sum_join, join_left_right]

theorem sum_table (v : Fin (m * n) → R) : sum v = sum fun i => sum fun j => v (place i j) := by
  rw [sum_extend, psum_rows, ← sum_val]
  refine sum_congr fun i => ?_
  rw [← sum_val]
  refine sum_congr fun j => ?_
  exact extend_val v (place i j)

theorem sum_flat (t : Fin m → Fin n → R) : sum (flat t) = sum fun i => sum (t i) := by
  rw [sum_table]
  exact sum_congr fun i => sum_congr fun j => congrFun (congrFun (table_flat t) i) j
end Shapes

/-! ### Sums of natural numbers -/

section Nat
variable {n : Nat}

theorem sum_le {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [sum]; exact Nat.add_le_add (h 0) (ih fun i => h i.succ)

theorem sum_const (c : Nat) : sum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp only [sum]; omega
  | succ n ih => simp only [sum, ih, Nat.succ_mul]; omega

theorem term_le_sum (f : Fin n → Nat) (i : Fin n) : f i ≤ sum f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [sum]
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := ih (fun i => f i.succ) j; omega

theorem sum_eq_zero {f : Fin n → Nat} : sum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i; have := term_le_sum f i; omega
  · intro h; rw [sum_congr h, sum_zero]

/-- Two different terms together are at most the sum. -/
theorem two_terms_le_sum (f : Fin n → Nat) {i j : Fin n} (h : i ≠ j) : f i + f j ≤ sum f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [sum]
    revert h
    refine Fin.cases (Fin.cases ?_ fun j => ?_) (fun i => Fin.cases ?_ fun j => ?_) i j
    · intro h; exact absurd rfl h
    · intro _; have := term_le_sum (fun i => f i.succ) j; omega
    · intro _; have := term_le_sum (fun i => f i.succ) i; omega
    · intro h; have := ih (fun i => f i.succ) (i := i) (j := j) fun e => h (by rw [e]); omega
end Nat

end CodingHomology
