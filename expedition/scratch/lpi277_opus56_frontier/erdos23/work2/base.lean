/-
Exact finite certificates for the bounds in REPORT_ERDOS23.md. No imports.
Scope: this file checks the algebra (matrix positivity, combined flag rows, polynomial signs).
The sampling argument that turns these facts into graph theorems is proved in the report.
-/
namespace Erdos23

/-! ## Finite sums and a Gram certificate for positive semidefiniteness -/

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; rfl

theorem sum_add (n : Nat) (f g : Nat → Int) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mul (n : Nat) (c : Int) (f : Nat → Int) : sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.mul_add]

theorem sum_swap (m n : Nat) (f : Nat → Nat → Int) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sum]; exact (sum_zero n).symm
  | succ m ih => simp only [sum, ih]; rw [← sum_add]

theorem sum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sum]
    exact Int.add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sum_square (n : Nat) (f : Nat → Int) :
    sum n (fun i => sum n (fun j => f i * f j)) = sum n f * sum n f := by
  have h : ∀ i, i < n → sum n (fun j => f i * f j) = sum n f * f i := by
    intro i _
    rw [sum_mul, Int.mul_comm]
  rw [sum_congr n _ _ h, sum_mul]

def ent (P : List (List Int)) (i j : Nat) : Int := (P.getD i []).getD j 0

/-- The quadratic form of an integer matrix. -/
def quad (n : Nat) (P : List (List Int)) (v : Nat → Int) : Int :=
  sum n fun i => sum n fun j => ent P i j * (v i * v j)

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem allBelow_spec (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.1
    · exact ih h.2 i (by omega)

/-- Checks `c > 0`, `D ≥ 0` and `c * P = Σ_k D_k L_k L_kᵀ`. -/
def gramCheck (n m : Nat) (c : Int) (P : List (List Int)) (D : List Int) (L : List (List Int)) : Bool :=
  decide (0 < c) && (allBelow m (fun k => decide (0 ≤ D.getD k 0)) &&
    allBelow n fun i => allBelow n fun j =>
      decide (c * ent P i j = sum m fun k => D.getD k 0 * (ent L k i * ent L k j)))

theorem psd_of_check (n m : Nat) (c : Int) (P : List (List Int)) (D : List Int) (L : List (List Int))
    (h : gramCheck n m c P D L = true) (v : Nat → Int) : 0 ≤ quad n P v := by
  simp only [gramCheck, Bool.and_eq_true] at h
  have hc : 0 < c := of_decide_eq_true h.1
  have hD : ∀ k, k < m → 0 ≤ D.getD k 0 := fun k hk => of_decide_eq_true (allBelow_spec _ _ h.2.1 k hk)
  have hP : ∀ i, i < n → ∀ j, j < n →
      c * ent P i j = sum m fun k => D.getD k 0 * (ent L k i * ent L k j) := fun i hi j hj =>
    of_decide_eq_true (allBelow_spec _ _ (allBelow_spec _ _ h.2.2 i hi) j hj)
  have key : c * quad n P v = sum m fun k => D.getD k 0 *
      (sum n (fun i => ent L k i * v i) * sum n (fun i => ent L k i * v i)) := by
    have e1 : c * quad n P v = sum n fun i => sum n fun j => sum m fun k =>
        D.getD k 0 * ((ent L k i * v i) * (ent L k j * v j)) := by
      unfold quad
      rw [← sum_mul]
      apply sum_congr; intro i hi
      rw [← sum_mul]
      apply sum_congr; intro j hj
      rw [← Int.mul_assoc, hP i hi j hj, Int.mul_comm, ← sum_mul]
      apply sum_congr; intro k _
      grind
    rw [e1]
    have e2 : ∀ i, i < n → (sum n fun j => sum m fun k =>
        D.getD k 0 * ((ent L k i * v i) * (ent L k j * v j))) =
        sum m fun k => sum n fun j => D.getD k 0 * ((ent L k i * v i) * (ent L k j * v j)) :=
      fun i _ => sum_swap n m _
    rw [sum_congr n _ _ e2, sum_swap n m]
    apply sum_congr; intro k _
    rw [← sum_square, ← sum_mul]
    apply sum_congr; intro i _
    rw [sum_mul]
  have hn : 0 ≤ c * quad n P v := by
    rw [key]
    apply sum_nonneg; intro k hk
    apply Int.mul_nonneg (hD k hk)
    rcases Int.le_total 0 (sum n fun i => ent L k i * v i) with q | q
    · exact Int.mul_nonneg q q
    · exact Int.mul_nonneg_of_nonpos_of_nonpos q q
  exact Int.nonneg_of_mul_nonneg_right hn hc

/-! ## Theorem A: the six matrices -/

--@BLOCKS

/-! ## Theorem A: the combined row on every colouring -/

--@CERT

/-! ## Quadratic and Bernstein lemmas used in Round 1 and in Theorem 3 -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with q | q
  · exact Int.mul_nonneg q q
  · exact Int.mul_nonneg_of_nonpos_of_nonpos q q

/-- Homogeneous form of `B d - A d^2 ≤ B^2 / (4 A)`. -/
theorem concave_max (A B d : Int) : 4 * A * (B * d - A * (d * d)) ≤ B * B := by
  have h := sq_nonneg (2 * A * d - B)
  have e : (2 * A * d - B) * (2 * A * d - B) = B * B - 4 * A * (B * d - A * (d * d)) := by
    grind
  omega

/-- Homogeneous Bernstein value with coefficient list `c` (binomials already absorbed). -/
def bern : List Int → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: r, x, y => a * y ^ (r.length + 1) + x * bern (b :: r) x y

/-- Nonpositive Bernstein coefficients give a nonpositive polynomial on the simplex. -/
theorem bern_nonpos (c : List Int) (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a ∈ c, a ≤ 0) : bern c x y ≤ 0 := by
  induction c with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    cases t with
    | nil => exact h a (by simp)
    | cons b r =>
      have h1 : a * y ^ (r.length + 1) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (h a (by simp)) (Int.pow_nonneg hy)
      have h2 : x * bern (b :: r) x y ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hx (ih fun q hq => h q (List.mem_cons_of_mem a hq))
      simp only [bern]
      omega

/-- Edges kept inside the two colour classes of the seven-cycle. -/
def c7Mono (s : Nat) : Nat :=
  (List.range 7).foldr (fun i t => (if (s >>> i) % 2 = (s >>> ((i + 1) % 7)) % 2 then 1 else 0) + t) 0

/-- Every two-colouring of the seven-cycle keeps a monochromatic edge, and one is attained. -/
theorem c7_sharp : (∀ s : Fin 128, 1 ≤ c7Mono s.val) ∧ c7Mono 42 = 1 := by decide +kernel

--@POLY

end Erdos23

