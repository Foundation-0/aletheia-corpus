import Door29.Matrix

/-! # The endomorphism ring in coordinates -/

namespace Door25.LA

open Lean.Grind
open Semiring CommSemiring Ring

structure Sq (K : Type) (n : Nat) where
  val : Mat K n n

namespace Sq
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] {n : Nat}

omit [Field K] in
theorem ext {a b : Sq K n} (h : ∀ i j, a.val i j = b.val i j) : a = b := by
  cases a
  cases b
  exact congrArg Sq.mk (funext fun i => funext (h i))

instance : Add (Sq K n) := ⟨fun a b => ⟨fun i j => a.val i j + b.val i j⟩⟩
instance : Mul (Sq K n) := ⟨fun a b => ⟨mm a.val b.val⟩⟩
instance : Neg (Sq K n) := ⟨fun a => ⟨fun i j => -a.val i j⟩⟩
instance : Sub (Sq K n) := ⟨fun a b => a + -b⟩

def scalar (x : K) : Sq K n := ⟨fun i j => x * ident i j⟩

instance (r : Nat) : OfNat (Sq K n) r := ⟨scalar (OfNat.ofNat r)⟩
instance : NatCast (Sq K n) := ⟨fun r => scalar (OfNat.ofNat r)⟩
instance : IntCast (Sq K n) := ⟨fun r => scalar (Int.cast r)⟩
instance : SMul Nat (Sq K n) := ⟨fun r a => OfNat.ofNat r * a⟩
instance : SMul Int (Sq K n) := ⟨fun r a => ⟨fun i j => Int.cast r * a.val i j⟩⟩

def power (a : Sq K n) : Nat → Sq K n
  | 0 => 1
  | k+1 => power a k * a

instance : HPow (Sq K n) Nat (Sq K n) := ⟨power⟩

theorem val_add (a b : Sq K n) : (a+b).val = fun i j => a.val i j + b.val i j := rfl
theorem val_mul (a b : Sq K n) : (a*b).val = mm a.val b.val := rfl
theorem val_neg (a : Sq K n) : (-a).val = fun i j => -a.val i j := rfl
theorem val_ofNat (r : Nat) : (OfNat.ofNat r : Sq K n).val =
    fun i j => OfNat.ofNat r * ident i j := rfl
theorem val_zero : (0 : Sq K n).val = fun _ _ => 0 := by
  funext i j
  exact zero_mul _
theorem val_one : (1 : Sq K n).val = ident := by
  funext i j
  exact one_mul _

theorem val_scalar_mul (x : K) (a : Sq K n) :
    (scalar x * a).val = fun i j => x * a.val i j := by
  funext i j
  change fsum (fun k => x * ident i k * a.val k j) = _
  simp only [mul_assoc, fsum_mul_left, fsum_ident]

instance : Semiring (Sq K n) where
  add_zero := by intro a; apply ext; simp only [val_add, val_zero, add_zero, implies_true]
  add_comm := by intro a b; apply ext; intro i j; exact add_comm _ _
  add_assoc := by intro a b c; apply ext; intro i j; exact add_assoc _ _ _
  mul_assoc := by intro a b c; exact congrArg Sq.mk (mm_assoc a.val b.val c.val)
  mul_one := by intro a; apply ext; simp only [val_mul, val_one, mm_ident, implies_true]
  one_mul := by intro a; apply ext; simp only [val_mul, val_one, ident_mm, implies_true]
  left_distrib := by
    intro a b c; apply ext; intro i j
    simp only [val_mul, val_add, mm, left_distrib, fsum_add]
  right_distrib := by
    intro a b c; apply ext; intro i j
    simp only [val_mul, val_add, mm, right_distrib, fsum_add]
  zero_mul := by
    intro a; apply ext; intro i j
    simp only [val_mul, val_zero, mm, zero_mul, fsum_zero]
  mul_zero := by
    intro a; apply ext; intro i j
    simp only [val_mul, val_zero, mm, mul_zero, fsum_zero]
  pow_zero := by intro a; rfl
  pow_succ := by intro a r; rfl
  ofNat_succ := by
    intro r; apply ext; intro i j
    simp only [val_add, val_ofNat, Semiring.ofNat_succ r, right_distrib, val_one, one_mul]

instance : Ring (Sq K n) where
  neg_add_cancel := by
    intro a; apply ext; intro i j
    simp only [val_add, val_neg, neg_add_cancel, val_zero]
  sub_eq_add_neg := by intro a b; rfl
  neg_zsmul := by
    intro z a; apply ext; intro i j
    change Int.cast (-z) * a.val i j = -(Int.cast z * a.val i j)
    rw [Ring.intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by
    intro r a; apply ext; intro i j
    change Int.cast (r : Int) * a.val i j = (scalar (OfNat.ofNat r) * a).val i j
    rw [Ring.intCast_natCast, ← ofNat_eq_natCast, val_scalar_mul]
  intCast_ofNat := by
    intro r
    exact congrArg scalar (Ring.intCast_ofNat r)
  intCast_neg := by
    intro r; apply ext; intro i j
    change Int.cast (-r) * ident i j = -(Int.cast r * ident i j : K)
    rw [Ring.intCast_neg, neg_mul]

end Sq
end Door25.LA
