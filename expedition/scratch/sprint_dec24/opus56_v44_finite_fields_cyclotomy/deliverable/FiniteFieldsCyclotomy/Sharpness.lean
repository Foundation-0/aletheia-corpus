import FiniteFieldsCyclotomy.Wedderburn

/-!
# The hypotheses of Wedderburn's theorem are needed

The rational quaternions are a division ring that is not commutative, so finiteness is needed. The
`2 × 2` matrices over the field with two elements form a finite ring with 16 elements that is not
commutative, so the absence of zero divisors is needed.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u

/-! ## Rational quaternions -/

/-- The quaternion `a + b i + c j + d k` with rational coordinates. -/
@[ext] structure Quat where
  /-- The real part. -/
  a : Rat
  /-- The coordinate of `i`. -/
  b : Rat
  /-- The coordinate of `j`. -/
  c : Rat
  /-- The coordinate of `k`. -/
  d : Rat
  deriving DecidableEq

namespace Quat

instance : Add Quat := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Quat := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul Quat := ⟨fun x y => ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
  x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c, x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
  x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩⟩

/-- A rational number as a quaternion. -/
def ofRat (r : Rat) : Quat := ⟨r, 0, 0, 0⟩

instance : NatCast Quat := ⟨fun n => ofRat n⟩
instance : IntCast Quat := ⟨fun n => ofRat n⟩
instance (n : Nat) : OfNat Quat n := ⟨ofRat (OfNat.ofNat n)⟩

/-- Powers. -/
def npow (x : Quat) : Nat → Quat
  | 0 => 1
  | n + 1 => npow x n * x

instance : HPow Quat Nat Quat := ⟨npow⟩

theorem add_def (x y : Quat) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
theorem neg_def (x : Quat) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
theorem mul_def (x y : Quat) : x * y = ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
  x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c, x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
  x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩ := rfl
theorem zero_def : (0 : Quat) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : Quat) = ⟨1, 0, 0, 0⟩ := rfl

instance : Ring Quat where
  nsmul := ⟨fun n x => (n : Quat) * x⟩
  zsmul := ⟨fun n x => (n : Quat) * x⟩
  add_zero x := by simp only [add_def, zero_def]; ext <;> grind
  add_comm x y := by simp only [add_def]; ext <;> grind
  add_assoc x y z := by simp only [add_def]; ext <;> grind
  mul_assoc x y z := by simp only [mul_def]; ext <;> grind
  mul_one x := by simp only [mul_def, one_def]; ext <;> grind
  one_mul x := by simp only [mul_def, one_def]; ext <;> grind
  left_distrib x y z := by simp only [mul_def, add_def]; ext <;> grind
  right_distrib x y z := by simp only [mul_def, add_def]; ext <;> grind
  zero_mul x := by simp only [mul_def, zero_def]; ext <;> grind
  mul_zero x := by simp only [mul_def, zero_def]; ext <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show ofRat (OfNat.ofNat (n + 1)) = ofRat (OfNat.ofNat n) + ⟨1, 0, 0, 0⟩
    rw [Semiring.ofNat_succ]; simp only [ofRat, add_def]; ext <;> grind
  ofNat_eq_natCast n := congrArg ofRat (Semiring.ofNat_eq_natCast n)
  neg_add_cancel x := by simp only [neg_def, add_def, zero_def]; ext <;> grind
  sub x y := x + -y
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := by
    show ofRat ((-i : Int) : Rat) * x = -(ofRat (i : Rat) * x)
    simp only [mul_def, neg_def, ofRat, Rat.intCast_neg]; ext <;> grind
  zsmul_natCast_eq_nsmul n x := rfl
  intCast_ofNat n := congrArg ofRat (Ring.intCast_ofNat n)
  intCast_neg i := by
    show ofRat _ = -ofRat _
    simp only [neg_def, ofRat, Rat.intCast_neg]; ext <;> grind

/-- The norm `a² + b² + c² + d²`. -/
def norm (x : Quat) : Rat := x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d

/-- The conjugate `a - b i - c j - d k`. -/
def conj (x : Quat) : Quat := ⟨x.a, -x.b, -x.c, -x.d⟩

theorem sq_nonneg (r : Rat) : 0 ≤ r * r := by
  rcases Rat.le_total (a := 0) (b := r) with h | h
  · exact Rat.mul_nonneg h h
  · have : r * r = -r * -r := by grind
    rw [this]; exact Rat.mul_nonneg (by grind) (by grind)

theorem norm_eq_zero {x : Quat} (h : norm x = 0) : x = 0 := by
  have h1 := sq_nonneg x.a
  have h2 := sq_nonneg x.b
  have h3 := sq_nonneg x.c
  have h4 := sq_nonneg x.d
  have key : ∀ r : Rat, r * r = 0 → r = 0 := fun r hr => (Rat.mul_eq_zero.1 hr).elim id id
  rw [norm] at h
  rw [zero_def]
  ext
  · exact key _ (by grind)
  · exact key _ (by grind)
  · exact key _ (by grind)
  · exact key _ (by grind)

/-- `x x̄ = N(x)`. -/
theorem mul_conj (x : Quat) : x * conj x = ofRat (norm x) := by
  simp only [mul_def, conj, ofRat, norm]; ext <;> grind

/-- **The rational quaternions form a division ring.** The inverse of `x` is `x̄ / N(x)`. -/
instance : DivRing Quat where
  inv x := conj x * ofRat (norm x)⁻¹
  one_ne_zero := by decide
  mul_inv x hx := by
    show x * (conj x * ofRat (norm x)⁻¹) = 1
    rw [← Semiring.mul_assoc, mul_conj]
    have h : norm x * (norm x)⁻¹ = 1 := Rat.mul_inv_cancel _ fun h => hx (norm_eq_zero h)
    simp only [mul_def, ofRat, one_def, h]; ext <;> grind

/-- The unit `i`. -/
def i : Quat := ⟨0, 1, 0, 0⟩
/-- The unit `j`. -/
def j : Quat := ⟨0, 0, 1, 0⟩
/-- The unit `k`. -/
def k : Quat := ⟨0, 0, 0, 1⟩

theorem ij_eq : i * j = k ∧ j * i = -k ∧ k ≠ -k := by decide +kernel

end Quat

/-- **Finiteness is needed:** a division ring that is not commutative. -/
theorem quaternions_not_commutative : ¬ ∀ x y : Quat, x * y = y * x := fun h =>
  Quat.ij_eq.2.2 ((Quat.ij_eq.1.symm.trans (h Quat.i Quat.j)).trans Quat.ij_eq.2.1)

/-- Hence the rational quaternions are not a finite type. -/
theorem quaternions_infinite : ¬ Nonempty (Fintype Quat) := fun ⟨h⟩ =>
  quaternions_not_commutative (@wedderburn Quat _ h)

/-! ## Two by two matrices -/

/-- A `2 × 2` matrix with rows `(a, b)` and `(c, d)`. -/
@[ext] structure Mat (R : Type u) where
  /-- Row 1, column 1. -/
  a : R
  /-- Row 1, column 2. -/
  b : R
  /-- Row 2, column 1. -/
  c : R
  /-- Row 2, column 2. -/
  d : R
  deriving DecidableEq

namespace Mat

variable {R : Type u} [CommRing R]

instance : Add (Mat R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg (Mat R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul (Mat R) := ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
  x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩

/-- A scalar matrix. -/
def scalar (r : R) : Mat R := ⟨r, 0, 0, r⟩

instance : NatCast (Mat R) := ⟨fun n => scalar n⟩
instance : IntCast (Mat R) := ⟨fun n => scalar n⟩
instance (n : Nat) : OfNat (Mat R) n := ⟨scalar (OfNat.ofNat n)⟩

/-- Powers. -/
def npow (x : Mat R) : Nat → Mat R
  | 0 => 1
  | n + 1 => npow x n * x

instance : HPow (Mat R) Nat (Mat R) := ⟨npow⟩

theorem add_def (x y : Mat R) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
theorem neg_def (x : Mat R) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
theorem mul_def (x y : Mat R) : x * y = ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
  x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩ := rfl
theorem zero_def : (0 : Mat R) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : Mat R) = ⟨1, 0, 0, 1⟩ := rfl

/-- The `2 × 2` matrices over a commutative ring form a ring. -/
instance : Ring (Mat R) where
  nsmul := ⟨fun n x => (n : Mat R) * x⟩
  zsmul := ⟨fun n x => (n : Mat R) * x⟩
  add_zero x := by simp only [add_def, zero_def]; ext <;> grind
  add_comm x y := by simp only [add_def]; ext <;> grind
  add_assoc x y z := by simp only [add_def]; ext <;> grind
  mul_assoc x y z := by simp only [mul_def]; ext <;> grind
  mul_one x := by simp only [mul_def, one_def]; ext <;> grind
  one_mul x := by simp only [mul_def, one_def]; ext <;> grind
  left_distrib x y z := by simp only [mul_def, add_def]; ext <;> grind
  right_distrib x y z := by simp only [mul_def, add_def]; ext <;> grind
  zero_mul x := by simp only [mul_def, zero_def]; ext <;> grind
  mul_zero x := by simp only [mul_def, zero_def]; ext <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show scalar (OfNat.ofNat (n + 1) : R) = scalar (OfNat.ofNat n : R) + ⟨1, 0, 0, 1⟩
    rw [Semiring.ofNat_succ]; simp only [scalar, add_def]; ext <;> grind
  ofNat_eq_natCast n := congrArg scalar (Semiring.ofNat_eq_natCast n)
  neg_add_cancel x := by simp only [neg_def, add_def, zero_def]; ext <;> grind
  sub x y := x + -y
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := by
    show scalar ((-i : Int) : R) * x = -(scalar (i : R) * x)
    simp only [mul_def, neg_def, scalar, Ring.intCast_neg]; ext <;> grind
  zsmul_natCast_eq_nsmul n x := by
    show scalar ((n : Int) : R) * x = scalar (n : R) * x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg scalar (Ring.intCast_ofNat n)
  intCast_neg i := by
    show scalar _ = -scalar _
    simp only [neg_def, scalar, Ring.intCast_neg]; ext <;> grind

/-- The matrices over a finite type form a finite type. -/
instance {R : Type u} [Fintype R] : Fintype (Mat R) where
  elems := (Fintype.elems (α := (R × R) × R × R)).map fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  nodup := nodup_map_of_inj Fintype.nodup fun p q _ _ e => by
    injection e with e1 e2 e3 e4
    exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
  complete x := List.mem_map.2 ⟨((x.a, x.b), x.c, x.d), Fintype.complete _, rfl⟩

end Mat

theorem size_mat_two : size (Mat (Fin 2)) = 16 := by decide +kernel

/-- **The absence of zero divisors is needed:** the ring of `2 × 2` matrices over the field with two
elements has 16 elements and is not commutative. Two nonzero matrices with product zero are given. -/
theorem matrices_not_commutative :
    (⟨1, 1, 0, 1⟩ : Mat (Fin 2)) * ⟨1, 0, 1, 1⟩ ≠ ⟨1, 0, 1, 1⟩ * ⟨1, 1, 0, 1⟩ ∧
    ((⟨1, 0, 0, 0⟩ : Mat (Fin 2)) * ⟨0, 0, 0, 1⟩ = 0 ∧ (⟨1, 0, 0, 0⟩ : Mat (Fin 2)) ≠ 0 ∧
      (⟨0, 0, 0, 1⟩ : Mat (Fin 2)) ≠ 0) := by decide +kernel

/-- Over every commutative ring with `1 ≠ 0` the `2 × 2` matrices do not commute. -/
theorem mat_not_commutative {R : Type u} [CommRing R] (h : (1 : R) ≠ 0) : ¬ ∀ x y : Mat R, x * y = y * x := by
  intro hc
  have h1 := congrArg Mat.a (hc ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  simp only [Mat.mul_def] at h1
  refine h (Eq.trans ?_ (h1.trans ?_)) <;> grind

end FiniteFieldsCyclotomy
