import CodingHomology.Sum
/-
Vectors and matrices over a commutative ring: products, transposes, blocks and tables.
-/
namespace CodingHomology

/-! ### Vectors -/

abbrev Vec (R : Type) (n : Nat) := Fin n → R

instance {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun x y => decidable_of_iff (∀ i, x i = y i) ⟨funext, fun h i => congrFun h i⟩

instance {ι α : Type} [Add α] : Add (ι → α) := ⟨fun x y i => x i + y i⟩
instance {ι α : Type} [Sub α] : Sub (ι → α) := ⟨fun x y i => x i - y i⟩
instance {ι α : Type} [Neg α] : Neg (ι → α) := ⟨fun x i => -x i⟩
instance {ι α : Type} [Zero α] : Zero (ι → α) := ⟨fun _ => 0⟩

@[simp] theorem add_at {ι α : Type} [Add α] (x y : ι → α) (i : ι) : (x + y) i = x i + y i := rfl
@[simp] theorem sub_at {ι α : Type} [Sub α] (x y : ι → α) (i : ι) : (x - y) i = x i - y i := rfl
@[simp] theorem neg_at {ι α : Type} [Neg α] (x : ι → α) (i : ι) : (-x) i = -x i := rfl
@[simp] theorem zero_at {ι α : Type} [Zero α] (i : ι) : (0 : ι → α) i = 0 := rfl

section Vectors
variable {R : Type} [CommRing R] {n : Nat}

/-- `c ∙ x` multiplies every entry of `x` by the number `c`. -/
def scale (c : R) (x : Vec R n) : Vec R n := fun i => c * x i
infixr:73 " ∙ " => scale

@[simp] theorem scale_at (c : R) (x : Vec R n) (i : Fin n) : (c ∙ x) i = c * x i := rfl

/-- The scalar product. -/
def dot (x y : Vec R n) : R := sum fun i => x i * y i

/-- The vector with 1 at position `i` and 0 elsewhere. -/
def unit (i : Fin n) : Vec R n := fun j => if i = j then 1 else 0

theorem dot_comm (x y : Vec R n) : dot x y = dot y x := sum_congr fun i => by grind
theorem dot_add (x y z : Vec R n) : dot x (y + z) = dot x y + dot x z := by
  unfold dot; rw [← sum_add]; exact sum_congr fun i => by simp only [add_at]; grind
theorem dot_sub (x y z : Vec R n) : dot x (y - z) = dot x y - dot x z := by
  unfold dot; rw [← sum_sub]; exact sum_congr fun i => by simp only [sub_at]; grind
theorem dot_neg (x y : Vec R n) : dot x (-y) = -dot x y := by
  unfold dot; rw [← sum_neg]; exact sum_congr fun i => by simp only [neg_at]; grind
theorem dot_scale (x : Vec R n) (c : R) (y : Vec R n) : dot x (c ∙ y) = c * dot x y := by
  unfold dot; rw [← sum_mul_left]; exact sum_congr fun i => by simp only [scale_at]; grind
theorem add_dot (x y z : Vec R n) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add, dot_comm z x, dot_comm z y]
theorem sub_dot (x y z : Vec R n) : dot (x - y) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub, dot_comm z x, dot_comm z y]
theorem neg_dot (x y : Vec R n) : dot (-x) y = -dot x y := by rw [dot_comm, dot_neg, dot_comm]
theorem scale_dot (c : R) (x y : Vec R n) : dot (c ∙ x) y = c * dot x y := by
  rw [dot_comm, dot_scale, dot_comm]
theorem dot_zero (x : Vec R n) : dot x 0 = 0 := by
  unfold dot; rw [← sum_zero (n := n)]; exact sum_congr fun i => by simp only [zero_at]; grind
theorem zero_dot (x : Vec R n) : dot 0 x = 0 := by rw [dot_comm, dot_zero]
theorem unit_dot (i : Fin n) (x : Vec R n) : dot (unit i) x = x i := sum_pick i x
theorem dot_unit (x : Vec R n) (i : Fin n) : dot x (unit i) = x i := by rw [dot_comm, unit_dot]
theorem unit_self (i : Fin n) : (unit i : Vec R n) i = 1 := ite_eq_left rfl

theorem unit_ne {i j : Fin n} (h : i ≠ j) : (unit i : Vec R n) j = 0 := ite_eq_right h
theorem sum_unit (i : Fin n) : sum (unit i : Vec R n) = 1 :=
  (sum_single i _ fun _ hj => ite_eq_right fun e => hj e.symm).trans (unit_self i)

/-- A vector is determined by its scalar products. -/
theorem vec_ext {x y : Vec R n} (h : ∀ z, dot z x = dot z y) : x = y := by
  funext i; rw [← unit_dot i x, h, unit_dot]

theorem vec_add_comm (x y : Vec R n) : x + y = y + x := by funext i; simp only [add_at]; grind
theorem vec_add_assoc (x y z : Vec R n) : x + y + z = x + (y + z) := by funext i; simp only [add_at]; grind
theorem vec_add_zero (x : Vec R n) : x + 0 = x := by funext i; simp only [add_at, zero_at]; grind
theorem vec_zero_add (x : Vec R n) : 0 + x = x := by funext i; simp only [add_at, zero_at]; grind
theorem vec_sub_self (x : Vec R n) : x - x = 0 := by funext i; simp only [sub_at, zero_at]; grind
theorem vec_sub_zero (x : Vec R n) : x - 0 = x := by funext i; simp only [sub_at, zero_at]; grind
theorem vec_sub_add (x y : Vec R n) : x - y + y = x := by funext i; simp only [sub_at, add_at]; grind
theorem vec_add_sub (x y : Vec R n) : x + y - y = x := by funext i; simp only [sub_at, add_at]; grind
theorem vec_sub_eq_zero {x y : Vec R n} : x - y = 0 ↔ x = y := by
  constructor
  · intro h; funext i; have := congrFun h i; simp only [sub_at, zero_at] at this; grind
  · rintro rfl; exact vec_sub_self x
theorem scale_zero (c : R) : c ∙ (0 : Vec R n) = 0 := by funext i; simp only [scale_at, zero_at]; grind
theorem zero_scale (x : Vec R n) : (0 : R) ∙ x = 0 := by funext i; simp only [scale_at, zero_at]; grind
theorem one_scale (x : Vec R n) : (1 : R) ∙ x = x := by funext i; simp only [scale_at]; grind
theorem neg_one_scale (x : Vec R n) : (-1 : R) ∙ x = -x := by funext i; simp only [scale_at, neg_at]; grind

theorem dot_join {m : Nat} (x x' : Vec R m) (y y' : Vec R n) :
    dot (join x y) (join x' y') = dot x x' + dot y y' := by
  unfold dot
  rw [← sum_join]
  refine sum_congr fun i => ?_
  unfold join
  by_cases h : i.val < m
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]
end Vectors

/-! ### Matrices -/

/-- Matrices with `m` rows and `n` columns. -/
abbrev Mat (R : Type) (m n : Nat) := Fin m → Vec R n

/-- The transpose. -/
def tr {R : Type} {m n : Nat} (A : Mat R m n) : Mat R n m := fun j i => A i j

section Matrices
variable {R : Type} [CommRing R] {m n p q : Nat}

/-- Matrix times vector. -/
def mv (A : Mat R m n) (x : Vec R n) : Vec R m := fun i => dot (A i) x

/-- Matrix times matrix. -/
def mm (A : Mat R m n) (B : Mat R n p) : Mat R m p := fun i j => sum fun k => A i k * B k j

/-- The identity matrix. -/
def one (R : Type) [CommRing R] (n : Nat) : Mat R n n := fun i j => if i = j then 1 else 0

theorem mv_add (A : Mat R m n) (x y : Vec R n) : mv A (x + y) = mv A x + mv A y := by
  funext i; simp only [mv, add_at, dot_add]
theorem mv_sub (A : Mat R m n) (x y : Vec R n) : mv A (x - y) = mv A x - mv A y := by
  funext i; simp only [mv, sub_at, dot_sub]
theorem mv_neg (A : Mat R m n) (x : Vec R n) : mv A (-x) = -mv A x := by
  funext i; simp only [mv, neg_at, dot_neg]
theorem mv_scale (A : Mat R m n) (c : R) (x : Vec R n) : mv A (c ∙ x) = c ∙ mv A x := by
  funext i; simp only [mv, scale_at, dot_scale]
theorem mv_zero (A : Mat R m n) : mv A 0 = 0 := by funext i; simp only [mv, zero_at, dot_zero]
theorem add_mv (A B : Mat R m n) (x : Vec R n) : mv (A + B) x = mv A x + mv B x := by
  funext i; simp only [mv, add_at]; rw [← add_dot]
theorem sub_mv (A B : Mat R m n) (x : Vec R n) : mv (A - B) x = mv A x - mv B x := by
  funext i; simp only [mv, sub_at]; rw [← sub_dot]
theorem zero_mv (x : Vec R n) : mv (0 : Mat R m n) x = 0 := by funext i; exact zero_dot x
theorem one_mv (x : Vec R n) : mv (one R n) x = x := by funext i; exact sum_pick i x
theorem mv_unit (A : Mat R m n) (j : Fin n) : mv A (unit j) = fun i => A i j := by
  funext i; exact dot_unit (A i) j

omit [CommRing R] in
theorem tr_tr (A : Mat R m n) : tr (tr A) = A := rfl

/-- Moving a matrix across the scalar product. -/
theorem dot_mv (y : Vec R m) (A : Mat R m n) (x : Vec R n) : dot y (mv A x) = dot (mv (tr A) y) x := by
  unfold mv dot tr
  have h1 : ∀ i, y i * sum (fun j => A i j * x j) = sum fun j => y i * (A i j * x j) :=
    fun i => (sum_mul_left _ _).symm
  rw [sum_congr h1, sum_comm]
  refine sum_congr fun j => ?_
  rw [← sum_mul_right]
  exact sum_congr fun i => by grind

theorem mm_mv (A : Mat R m n) (B : Mat R n p) (x : Vec R p) : mv (mm A B) x = mv A (mv B x) := by
  funext i
  unfold mv mm dot
  have h1 : ∀ k, A i k * sum (fun j => B k j * x j) = sum fun j => A i k * (B k j * x j) :=
    fun k => (sum_mul_left _ _).symm
  rw [sum_congr h1, sum_comm]
  refine sum_congr fun j => ?_
  rw [← sum_mul_right]
  exact sum_congr fun k => by grind

/-- A matrix is determined by its action on vectors. -/
theorem mat_ext {A B : Mat R m n} (h : ∀ x, mv A x = mv B x) : A = B := by
  funext i
  refine vec_ext fun z => ?_
  rw [dot_comm z, dot_comm z]
  exact congrFun (h z) i

theorem mm_assoc (A : Mat R m n) (B : Mat R n p) (C : Mat R p q) : mm (mm A B) C = mm A (mm B C) :=
  mat_ext fun x => by simp only [mm_mv]
theorem one_mm (A : Mat R m n) : mm (one R m) A = A := mat_ext fun x => by rw [mm_mv, one_mv]
theorem mm_one (A : Mat R m n) : mm A (one R n) = A := mat_ext fun x => by rw [mm_mv, one_mv]
theorem mm_zero (A : Mat R m n) : mm A (0 : Mat R n p) = 0 := mat_ext fun x => by rw [mm_mv, zero_mv, mv_zero, zero_mv]
theorem zero_mm (A : Mat R n p) : mm (0 : Mat R m n) A = 0 := mat_ext fun x => by rw [mm_mv, zero_mv, zero_mv]
theorem add_mm (A B : Mat R m n) (C : Mat R n p) : mm (A + B) C = mm A C + mm B C :=
  mat_ext fun x => by simp only [mm_mv, add_mv]
theorem sub_mm (A B : Mat R m n) (C : Mat R n p) : mm (A - B) C = mm A C - mm B C :=
  mat_ext fun x => by simp only [mm_mv, sub_mv]
theorem mm_add (A : Mat R m n) (B C : Mat R n p) : mm A (B + C) = mm A B + mm A C :=
  mat_ext fun x => by simp only [mm_mv, add_mv, mv_add]
theorem mm_sub (A : Mat R m n) (B C : Mat R n p) : mm A (B - C) = mm A B - mm A C :=
  mat_ext fun x => by simp only [mm_mv, sub_mv, mv_sub]

theorem tr_mm (A : Mat R m n) (B : Mat R n p) : tr (mm A B) = mm (tr B) (tr A) := by
  funext j i; exact sum_congr fun k => by simp only [tr]; grind
theorem tr_one : tr (one R n) = one R n := by funext i j; simp only [tr, one, eq_comm]
theorem tr_zero : tr (0 : Mat R m n) = 0 := rfl

/-- A column of a product. -/
theorem mm_column (A : Mat R m n) (B : Mat R n p) (j : Fin p) : (fun i => mm A B i j) = mv A fun k => B k j := rfl

/-- A row of a product. -/
theorem mm_row (A : Mat R m n) (B : Mat R n p) (i : Fin m) : mm A B i = mv (tr B) (A i) := by
  funext j; exact dot_comm _ _

/-- The product of two matrices is 0 iff every image of the second lies in the kernel of the first. -/
theorem mm_eq_zero {A : Mat R m n} {B : Mat R n p} : mm A B = 0 ↔ ∀ x, mv A (mv B x) = 0 := by
  constructor
  · intro h x; rw [← mm_mv, h, zero_mv]
  · intro h; exact mat_ext fun x => by rw [mm_mv, h, zero_mv]

/-! ### Blocks -/

/-- Two matrices side by side. -/
def beside (A : Mat R m n) (B : Mat R m p) : Mat R m (n + p) := fun i => join (A i) (B i)

theorem beside_mv (A : Mat R m n) (B : Mat R m p) (x : Vec R n) (y : Vec R p) :
    mv (beside A B) (join x y) = mv A x + mv B y := by
  funext i; exact dot_join _ _ _ _

theorem tr_beside_mv (A : Mat R m n) (B : Mat R m p) (y : Vec R m) :
    mv (tr (beside A B)) y = join (mv (tr A) y) (mv (tr B) y) := by
  funext k
  unfold mv tr beside join
  by_cases h : k.val < n
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]

end Matrices

/-! ### Kronecker products -/

section Kronecker
variable {R : Type} [CommRing R] {m n p q : Nat}

/-- The Kronecker product: entry `(i i', j j')` is `A i j * B i' j'`. -/
def kron (A : Mat R m n) (B : Mat R p q) : Mat R (m * p) (n * q) :=
  fun i j => A (rowOf i) (rowOf j) * B (colOf i) (colOf j)

theorem tr_kron (A : Mat R m n) (B : Mat R p q) : tr (kron A B) = kron (tr A) (tr B) := rfl

/-- On tables the Kronecker product multiplies by `A` from the left and by `Bᵀ` from the right. -/
theorem kron_flat (A : Mat R m n) (B : Mat R p q) (X : Mat R n q) :
    mv (kron A B) (flat X) = flat (mm (mm A X) (tr B)) := by
  funext k
  show sum (fun j => kron A B k j * flat X j) = mm (mm A X) (tr B) (rowOf k) (colOf k)
  rw [sum_table]
  simp only [kron, flat, rowOf_place, colOf_place]
  unfold mm tr
  rw [sum_comm]
  refine sum_congr fun j => ?_
  rw [← sum_mul_right]
  exact sum_congr fun i => by grind

theorem flat_zero : flat (0 : Mat R m n) = 0 := rfl
theorem flat_add (X Y : Mat R m n) : flat (X + Y) = flat X + flat Y := rfl
theorem flat_sub (X Y : Mat R m n) : flat (X - Y) = flat X - flat Y := rfl
theorem flat_inj {α : Type} {X Y : Fin m → Fin n → α} (h : flat X = flat Y) : X = Y := by
  rw [← table_flat X, h, table_flat]

theorem dot_flat (X Y : Mat R m n) : dot (flat X) (flat Y) = sum fun i => dot (X i) (Y i) :=
  sum_flat fun i j => X i j * Y i j
end Kronecker

end CodingHomology
