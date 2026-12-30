import Door29.Coxeter

/-! # Frobenius in any commutative ring of prime characteristic -/
namespace Door21.Torus
open Lean.Grind Semiring CommSemiring
open AddCommMonoid (zero_add add_left_comm)

def bin : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_succ (n k : Nat) : bin (n+1) (k+1) = bin n k + bin n (k+1) := rfl

theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

theorem bin_past (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin, ih k (by omega), ih (k+1) (by omega)]

theorem bin_diag (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin, ih, bin_past n (n+1) (by omega)]

theorem bin_weight (n k : Nat) :
    (k+1)*bin (n+1) (k+1) = (n+1)*bin n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [bin_past 1 _ (by omega), bin_past 0 _ (by omega), Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [bin_succ (n+1) 0, bin_zero, Nat.one_mul, Nat.mul_one]
      have t := ih 0
      rw [Nat.one_mul, bin_zero, Nat.mul_one] at t
      omega
    | succ k =>
      rw [bin, Nat.mul_add, ih (k+1), Nat.succ_mul (k+1), ih k,
        Nat.succ_mul (n+1), bin_succ n k, Nat.mul_add]
      omega

theorem bin_dvd {p : Nat} (hp : Prime p) {k : Nat} (pos : 0 < k) (lt : k < p) :
    p ∣ bin p k := by
  have w : p ∣ k * bin p k := by
    cases k with
    | zero => omega
    | succ k =>
      cases p with
      | zero => omega
      | succ p =>
        rw [bin_weight]
        exact Nat.dvd_mul_right _ _
  exact (hp.2 k (bin p k) w).resolve_left (fun t => Nat.not_le_of_lt lt (Nat.le_of_dvd pos t))

variable {R : Type} [CommRing R]

def accum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_succ (f : Nat → R) (n : Nat) : accum f (n+1) = accum f n + f n := rfl

theorem accum_head (f : Nat → R) (n : Nat) :
    accum f (n+1) = f 0 + accum (fun k => f (k+1)) n := by
  induction n with
  | zero => rw [accum, accum, accum, zero_add, add_zero]
  | succ n ih => rw [accum, ih, accum_succ (fun k => f (k+1)), add_assoc]

theorem accum_mul (f : Nat → R) (a : R) (n : Nat) :
    accum f n * a = accum (fun k => f k * a) n := by
  induction n with
  | zero => rw [accum, accum, zero_mul]
  | succ n ih => rw [accum, right_distrib, ih, accum_succ (fun k => f k * a)]

theorem accum_congr (f g : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    accum f n = accum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accum, accum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem accum_add (f g : Nat → R) (n : Nat) :
    accum f n + accum g n = accum (fun k => f k + g k) n := by
  induction n with
  | zero => rw [accum, accum, accum, zero_add]
  | succ n ih =>
    rw [accum, accum_succ g, accum_succ (fun k => f k + g k), ← ih,
      add_assoc, add_assoc, add_left_comm (f n)]

theorem accum_zero (f : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    accum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum, ih (fun i hi => h i (by omega)), h n (by omega), zero_add]

attribute [local instance] Semiring.natCast

def bt (x y : R) (n k : Nat) : R := (OfNat.ofNat (α := R) (bin n k)) * x^k * y^(n-k)

theorem bt_first (x y : R) (n : Nat) : bt x y n 0 = y^n := by
  rw [bt, bin_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]

theorem bt_last (x y : R) (n : Nat) : bt x y n n = x^n := by
  rw [bt, bin_diag, one_mul, Nat.sub_self, pow_zero, mul_one]

theorem bt_middle (x y : R) (n k : Nat) (h : k < n) :
    bt x y n (k+1) * y + bt x y n k * x = bt x y (n+1) (k+1) := by
  unfold bt
  rw [bin_succ, ofNat_add, right_distrib, right_distrib,
    Nat.add_sub_add_right, add_comm _ (_ * x)]
  have e : n - k = n - (k+1) + 1 := by omega
  rw [mul_assoc _ (y ^ (n - (k+1))) y, ← pow_succ, ← e, pow_succ x k]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem binomial (x y : R) (n : Nat) :
    (x + y)^n = accum (bt x y n) (n+1) := by
  induction n with
  | zero => rw [pow_zero, accum_succ, accum, zero_add, bt_first, pow_zero]
  | succ n ih =>
    rw [pow_succ, ih, add_comm x y, left_distrib, accum_mul, accum_mul,
      accum_head (fun k => bt x y n k * y) n, accum_succ (fun k => bt x y n k * x) n,
      accum_succ (bt x y (n+1)) (n+1), accum_head (bt x y (n+1)) n,
      bt_first, bt_last, bt_first, bt_last, pow_succ x n, pow_succ y n,
      ← add_assoc, add_assoc (y ^ n * y) (accum _ n) (accum _ n), accum_add]
    rw [accum_congr _ _ n (bt_middle x y n)]

theorem frobenius {p : Nat} (hp : Prime p) [IsCharP R p] (x y : R) :
    (x+y)^p = x^p + y^p := by
  rw [binomial, accum_succ, bt_last, add_comm]
  have h : accum (bt x y p) p = y^p := by
    have hp2 := hp.1
    have en : p = (p-1)+1 := by omega
    calc
      _ = accum (bt x y p) ((p-1)+1) := congrArg (accum (bt x y p)) en
      _ = _ := by
        rw [accum_head, bt_first, accum_zero, add_zero]
        intro i hi
        have hy : (OfNat.ofNat (α := R) (bin p (i+1))) = 0 :=
          (IsCharP.ofNat_eq_zero_iff p _).mpr
            (Nat.dvd_iff_mod_eq_zero.mp (bin_dvd hp (by omega) (by omega)))
        rw [bt, hy, zero_mul, zero_mul]
  rw [h]

end Door21.Torus
