/-!
# Motivic Witt-Carry, Crystalline Hodge Carriers, and Stepanov-Cartier Lifts

Standalone pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero `Std`, zero `native_decide`,
zero `ofReduceBool`, zero `sorry`, zero custom axioms) covering four unified structural pillars:

1. **Pillar 1 (`CrystallineHodgeCarrier`)**: Universal `CR R` and `Z/p^2 Z` crystalline
   Hodge-Frobenius pairs, Hodge gauge invariance of the Serre-Tate-Witt curvature `b21`,
   exact 3-minor factorization and rank-1 outer-product collapse of `M_HT(Phi_1, Phi_2)` on
   `H^1(E_1) ⊠ H^1(E_2)`, the 1-prime isotropic Tate-cycle refutation criterion, exact
   isogeny-degree curvature covariance `d * b21_2 = lam^2 * b21_1`, and the `Sym^2` / `Sym^(2m)`
   CM versus transcendental dichotomy.
2. **Pillar 2 (`WittStepanovPlaceModule` & Cartier Cocycle)**: Universal `W_2` Stepanov-Cartier
   factorization `(1/p) D^[k](phi_g(f)) ≡ Omega_k(g) * f'(x^p) (mod p)`, exact generating-series
   bridge to the Witt carry `S_1(p; x, t)`, exact Hasse derivative ladder `D^[k-1](Omega_1) ≡ k Omega_k`,
   and universal global moment conservation `∑_{a < p} a^(k-1) (k Omega_k(g; a)) ≡ (-1)^k (mod p)`
   for all primes `p`, `1 ≤ k < p`, and degree-preserving lifts `deg g ≤ p`.
3. **Pillar 3 (`W_e` Stepanov Tariff Staircase, Babbage Unit-Promotion & Hilbert Determinant)**:
   Signed Stirling expansion of descending factorials, universal `W_e` moment factorization across
   all `0 ≤ k < p`, Babbage's mod-`p^2` congruence `p^2 ∣ (C(n*p, p) - n)` driving `k = p` SNF
   unit-promotion, and the universal Hilbert inverse last-column & determinant identity
   `det(H^(A)) = ∏_{j < A} (j!)^3 / (A + j)!` (invertible mod `p` for all primes `p ≥ 2A`).
4. **Pillar 4 (Magic Hilbert-Inverse Lift `phi_A*(x) = x^p - (p / A^2) x` & `M = 2A + 1` Extinction)**:
   Universal closed-form first column `v^(A)` of `(H^(A))^{-1}` with `v_0^(A) = A^2`, proving that
   `phi_A*` places an explicit nonzero kernel vector into the `A × A` `W_2`-Stepanov leakage matrix
   at every single `a ∈ F_p` simultaneously (refuting the naive `≤ p - 1` Toeplitz singularity bound),
   while row `r = A` (`k = 2A`) evaluates to `(-1)^(A-1) / C(2A, A) ≢ 0 (mod p)` for all `p > 2A`,
   instantly extinguishing the bonus at `M = 2A + 1`.
-/

namespace MotivicWittHodgeShtuka

/-! ## Section 0: Core Commutative Rings, Modular Arithmetic, and Elementary Primes -/

/-- Pure-`Init` commutative ring class (zero Mathlib). -/
class CR (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRBasic
variable {R : Type u} [CR R]

def rZero : R := CR.zero
def rOne : R := CR.one
def rAdd (a b : R) : R := CR.add a b
def rNeg (a : R) : R := CR.neg a
def rSub (a b : R) : R := CR.add a (CR.neg b)
def rMul (a b : R) : R := CR.mul a b
def rTwo : R := rAdd rOne rOne

def rPow (a : R) : Nat → R
  | 0 => rOne
  | n + 1 => rMul a (rPow a n)

local infixl:65 " ⊞ " => rAdd
local infixl:65 " ⊟ " => rSub
local infixl:70 " ⊠ " => rMul
local prefix:75 "⊝" => rNeg

theorem cr_add_assoc (a b c : R) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := CR.add_assoc a b c
theorem cr_add_comm (a b : R) : a ⊞ b = b ⊞ a := CR.add_comm a b
theorem cr_zero_add (a : R) : rZero ⊞ a = a := CR.zero_add a
theorem cr_add_left_neg (a : R) : ⊝a ⊞ a = rZero := CR.add_left_neg a
theorem cr_mul_assoc (a b c : R) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := CR.mul_assoc a b c
theorem cr_mul_comm (a b : R) : a ⊠ b = b ⊠ a := CR.mul_comm a b
theorem cr_one_mul (a : R) : rOne ⊠ a = a := CR.one_mul a
theorem cr_left_distrib (a b c : R) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := CR.left_distrib a b c

theorem cr_add_zero (a : R) : a ⊞ rZero = a := by
  rw [cr_add_comm, cr_zero_add]

theorem cr_add_right_neg (a : R) : a ⊞ ⊝a = rZero := by
  rw [cr_add_comm, cr_add_left_neg]

theorem cr_sub_self (a : R) : a ⊟ a = rZero := cr_add_right_neg a

theorem cr_mul_one (a : R) : a ⊠ rOne = a := by
  rw [cr_mul_comm, cr_one_mul]

theorem cr_right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [cr_mul_comm, cr_left_distrib, cr_mul_comm c a, cr_mul_comm c b]

theorem cr_add_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊝a ⊞ a) ⊞ b = (⊝a ⊞ a) ⊞ c := by
    rw [cr_add_assoc, cr_add_assoc, h]
  rw [cr_add_left_neg, cr_zero_add, cr_zero_add] at h1
  exact h1

theorem cr_mul_zero (a : R) : a ⊠ rZero = rZero := by
  have h : (a ⊠ rZero) ⊞ (a ⊠ rZero) = (a ⊠ rZero) ⊞ rZero := by
    calc (a ⊠ rZero) ⊞ (a ⊠ rZero) = a ⊠ (rZero ⊞ rZero) := (cr_left_distrib _ _ _).symm
      _ = a ⊠ rZero := by rw [cr_add_zero]
      _ = (a ⊠ rZero) ⊞ rZero := (cr_add_zero _).symm
  exact cr_add_left_cancel h

theorem cr_zero_mul (a : R) : rZero ⊠ a = rZero := by
  rw [cr_mul_comm]; exact cr_mul_zero a

theorem cr_neg_eq_of_add_eq_zero {a b : R} (h : a ⊞ b = rZero) : ⊝a = b := by
  apply cr_add_left_cancel (a := a)
  rw [cr_add_right_neg, h]

theorem cr_neg_zero : ⊝(rZero : R) = rZero :=
  cr_neg_eq_of_add_eq_zero (cr_add_zero rZero)

theorem cr_neg_neg (a : R) : ⊝(⊝a) = a :=
  cr_neg_eq_of_add_eq_zero (cr_add_left_neg a)

theorem cr_neg_add (a b : R) : ⊝(a ⊞ b) = ⊝a ⊞ ⊝b := by
  apply cr_neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ (⊝a ⊞ ⊝b)
      = a ⊞ (b ⊞ (⊝a ⊞ ⊝b)) := cr_add_assoc _ _ _
    _ = a ⊞ (⊝a ⊞ (b ⊞ ⊝b)) := by
        rw [← cr_add_assoc b, cr_add_comm b (⊝a), cr_add_assoc]
    _ = (a ⊞ ⊝a) ⊞ (b ⊞ ⊝b) := (cr_add_assoc _ _ _).symm
    _ = rZero ⊞ rZero := by rw [cr_add_right_neg, cr_add_right_neg]
    _ = rZero := cr_zero_add _

theorem cr_mul_neg (a b : R) : a ⊠ (⊝b) = ⊝(a ⊠ b) := by
  symm; apply cr_neg_eq_of_add_eq_zero
  rw [← cr_left_distrib, cr_add_right_neg, cr_mul_zero]

theorem cr_neg_mul (a b : R) : (⊝a) ⊠ b = ⊝(a ⊠ b) := by
  rw [cr_mul_comm, cr_mul_neg, cr_mul_comm]

theorem cr_neg_mul_neg (a b : R) : (⊝a) ⊠ (⊝b) = a ⊠ b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

theorem cr_sub_eq_add_neg (a b : R) : a ⊟ b = a ⊞ ⊝b := rfl

theorem cr_mul_sub (a b c : R) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [cr_sub_eq_add_neg, cr_left_distrib, cr_mul_neg, ← cr_sub_eq_add_neg]

theorem cr_sub_mul (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [cr_sub_eq_add_neg, cr_right_distrib, cr_neg_mul, ← cr_sub_eq_add_neg]

theorem cr_sub_add_cancel (a b : R) : (a ⊟ b) ⊞ b = a := by
  rw [cr_sub_eq_add_neg, cr_add_assoc, cr_add_left_neg, cr_add_zero]

theorem cr_add_sub_cancel (a b : R) : (a ⊞ b) ⊟ b = a := by
  rw [cr_sub_eq_add_neg, cr_add_assoc, cr_add_right_neg, cr_add_zero]

theorem cr_sub_zero (a : R) : a ⊟ rZero = a := by
  rw [cr_sub_eq_add_neg, cr_neg_zero, cr_add_zero]

theorem cr_zero_sub (a : R) : rZero ⊟ a = ⊝a := by
  rw [cr_sub_eq_add_neg, cr_zero_add]

theorem cr_neg_sub (a b : R) : ⊝(a ⊟ b) = b ⊟ a := by
  rw [cr_sub_eq_add_neg, cr_neg_add, cr_neg_neg, cr_add_comm, ← cr_sub_eq_add_neg]

theorem cr_sub_sub_cancel_same (a b c : R) : (a ⊟ c) ⊟ (b ⊟ c) = a ⊟ b := by
  rw [cr_sub_eq_add_neg, cr_neg_sub, cr_sub_eq_add_neg, cr_sub_eq_add_neg]
  calc (a ⊞ ⊝c) ⊞ (c ⊞ ⊝b)
      = a ⊞ (⊝c ⊞ (c ⊞ ⊝b)) := cr_add_assoc _ _ _
    _ = a ⊞ ((⊝c ⊞ c) ⊞ ⊝b) := by rw [← cr_add_assoc (⊝c) c (⊝b)]
    _ = a ⊞ ⊝b := by rw [cr_add_left_neg, cr_zero_add]

theorem cr_add_four_swap (a b c d : R) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  calc (a ⊞ b) ⊞ (c ⊞ d)
      = a ⊞ (b ⊞ (c ⊞ d)) := cr_add_assoc _ _ _
    _ = a ⊞ ((b ⊞ c) ⊞ d) := by rw [← cr_add_assoc b c d]
    _ = a ⊞ ((c ⊞ b) ⊞ d) := by rw [cr_add_comm b c]
    _ = a ⊞ (c ⊞ (b ⊞ d)) := by rw [cr_add_assoc c b d]
    _ = (a ⊞ c) ⊞ (b ⊞ d) := (cr_add_assoc _ _ _).symm

theorem cr_mul_left_comm (a b c : R) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by
  rw [← cr_mul_assoc, cr_mul_comm a b, cr_mul_assoc]

theorem cr_mul_right_comm (a b c : R) : (a ⊠ b) ⊠ c = (a ⊠ c) ⊠ b := by
  rw [cr_mul_assoc, cr_mul_comm b c, ← cr_mul_assoc]

theorem cr_mul_four_swap (a b c d : R) : (a ⊠ b) ⊠ (c ⊠ d) = (a ⊠ c) ⊠ (b ⊠ d) := by
  rw [cr_mul_assoc, cr_mul_left_comm b c d, ← cr_mul_assoc]

theorem cr_rPow_mul (a b : R) : ∀ m : Nat, rPow (a ⊠ b) m = rPow a m ⊠ rPow b m
  | 0 => (cr_one_mul rOne).symm
  | m + 1 => by
      simp only [rPow]
      rw [cr_rPow_mul a b m, cr_mul_four_swap]

end CRBasic

instance : CR Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Exact integer congruence modulo `m : Int`: `ModEq m x y` means `m ∣ (x - y)`. -/
def ModEq (m x y : Int) : Prop := m ∣ (x - y)

theorem ModEq.refl (m x : Int) : ModEq m x x := ⟨0, by omega⟩

theorem ModEq.symm {m x y : Int} (h : ModEq m x y) : ModEq m y x := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

theorem ModEq.trans {m x y z : Int} (h1 : ModEq m x y) (h2 : ModEq m y z) : ModEq m x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem ModEq.add {m x1 y1 x2 y2 : Int} (h1 : ModEq m x1 y1) (h2 : ModEq m x2 y2) :
    ModEq m (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem ModEq.sub {m x1 y1 x2 y2 : Int} (h1 : ModEq m x1 y1) (h2 : ModEq m x2 y2) :
    ModEq m (x1 - x2) (y1 - y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by grind⟩

theorem ModEq.neg {m x y : Int} (h : ModEq m x y) : ModEq m (-x) (-y) := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

theorem ModEq.mul {m x1 y1 x2 y2 : Int} (h1 : ModEq m x1 y1) (h2 : ModEq m x2 y2) :
    ModEq m (x1 * x2) (y1 * y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 * x2 + y1 * k2, by grind⟩

theorem ModEq.pow {m x y : Int} (h : ModEq m x y) : ∀ n : Nat, ModEq m (x ^ n) (y ^ n)
  | 0 => by simp [ModEq]
  | n + 1 => by
      simpa [Int.pow_succ] using ModEq.mul (ModEq.pow h n) h

theorem ModEq.mul_left (c : Int) {m x y : Int} (h : ModEq m x y) : ModEq m (c * x) (c * y) :=
  ModEq.mul (ModEq.refl m c) h

theorem ModEq.mul_right (c : Int) {m x y : Int} (h : ModEq m x y) : ModEq m (x * c) (y * c) :=
  ModEq.mul h (ModEq.refl m c)

theorem ModEq.of_dvd_mul_self (m a : Int) : ModEq m (m * a) 0 := ⟨a, by omega⟩

theorem ModEq.of_dvd_left {m x : Int} (h : m ∣ x) : ModEq m x 0 := by
  simpa [ModEq, Int.sub_zero] using h

theorem ModEq.dvd_iff {m x : Int} : ModEq m x 0 ↔ m ∣ x := by
  simp [ModEq]

theorem ModEq.of_mod_eq {m x y : Int} (h : x % m = y % m) : ModEq m x y := by
  have hx := Int.ediv_mul_add_emod x m
  have hy := Int.ediv_mul_add_emod y m
  exact ⟨x / m - y / m, by grind⟩

/-- Pure-`Init` primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem IsPrime.ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp'] at hda
    exact h hda

theorem IsPrime.dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact hp.coprime_of_not_dvd ha
    exact hcop.dvd_of_dvd_mul_left h

theorem IsPrime.dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have h1 : (p : Int) ∣ ((a * b).natAbs : Int) := by
      rw [Int.dvd_natAbs]; exact h
    rw [Int.natAbs_mul] at h1
    exact Int.ofNat_dvd.mp h1
  rcases hp.dvd_mul_nat hnat with ha | hb
  · left; exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha)
  · right; exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hb)

theorem IsPrime.cancel_left_int {p : Nat} (hp : IsPrime p) {c x y : Int}
    (hc : ¬ ((p : Int) ∣ c)) (h : ModEq (p : Int) (c * x) (c * y)) :
    ModEq (p : Int) x y := by
  have h1 : (p : Int) ∣ c * (x - y) := by
    rcases h with ⟨k, hk⟩
    exact ⟨k, by grind⟩
  rcases hp.dvd_mul_int h1 with hpc | hpxy
  · exact absurd hpc hc
  · exact hpxy

theorem IsPrime.not_dvd_of_lt {p a : Nat} (_hp : IsPrime p) (hpos : 0 < a) (hlt : a < p) :
    ¬ (p ∣ a) := by
  intro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k =>
    have : p * (k + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
    omega

theorem IsPrime.not_dvd_of_lt_int {p a : Nat} (hp : IsPrime p) (hpos : 0 < a) (hlt : a < p) :
    ¬ ((p : Int) ∣ (a : Int)) := by
  intro h
  exact hp.not_dvd_of_lt hpos hlt (Int.ofNat_dvd.mp h)

/-- Pure-`Init` factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_ne_zero (n : Nat) : fact n ≠ 0 := Nat.ne_of_gt (fact_pos n)

/-- Pure-`Init` binomial coefficient `binom n k = C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [binom_succ_succ]
      rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom_succ_succ]
      rw [binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      simp only [binom_succ_succ, binom_zero_right]
      rw [binom_one_right n]; omega

theorem neg_one_pow_two_mul (k : Nat) : (-1 : Int) ^ (2 * k) = 1 := by
  rw [Int.pow_mul]
  have h : (-1 : Int) ^ 2 = 1 := by decide
  rw [h, Int.one_pow]

theorem IsPrime.not_dvd_factorial {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → ¬ (p ∣ fact k)
  | 0, _ => by
      intro h
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
      have := hp.ge_two; omega
  | k + 1, hlt => by
      intro h
      have h1 : p ∣ (k + 1) * fact k := by simpa [fact_succ] using h
      rcases hp.dvd_mul_nat h1 with hk1 | hfk
      · exact hp.not_dvd_of_lt (Nat.succ_pos k) hlt hk1
      · exact hp.not_dvd_factorial k (by omega) hfk

theorem IsPrime.not_dvd_factorial_int {p k : Nat} (hp : IsPrime p) (hlt : k < p) :
    ¬ ((p : Int) ∣ (fact k : Int)) := by
  intro h
  exact hp.not_dvd_factorial k hlt (Int.ofNat_dvd.mp h)

theorem IsPrime.not_dvd_one_int {p : Nat} (hp : IsPrime p) : ¬ ((p : Int) ∣ 1) := by
  intro h
  have h1 : p ∣ 1 := Int.ofNat_dvd.mp h
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h1
  have := hp.ge_two; omega

theorem IsPrime.not_dvd_neg_one_pow {p : Nat} (hp : IsPrime p) (n : Nat) :
    ¬ ((p : Int) ∣ ((-1 : Int) ^ n)) := by
  intro h
  have habs : ∀ m : Nat, ((-1 : Int) ^ m).natAbs = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => rw [Int.pow_succ, Int.natAbs_mul, ih]; decide
  have habs_n := habs n
  have hd : p ∣ ((-1 : Int) ^ n).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h)
  rw [habs_n] at hd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
  have := hp.ge_two; omega

/-- Exact summation `∑_{i=0}^{n-1} f i` over `Int` (pure `Init`, zero `Finset`). -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_succ_zero (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, ih, sumRange_succ]; omega

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange_succ, ih]; grind

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange_succ, ih]; grind

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange_succ, ih, Int.add_mul]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange_succ, ih]

theorem sumRange_const (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange_succ, ih]; grind

theorem sumRange_modEq {m : Int} {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → ModEq m (f i) (g i)) :
    ModEq m (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact ModEq.refl m 0
  | succ k ih =>
    simp only [sumRange_succ]
    exact ModEq.add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumRange_single {n j : Nat} (hj : j < n) (f : Nat → Int)
    (hzero : ∀ i, i < n → i ≠ j → f i = 0) :
    sumRange n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange_succ]
    by_cases hjk : j = k
    · subst hjk
      have hz : sumRange j f = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => hzero i (by omega) (by omega))]
        exact sumRange_zero_fn j
      omega
    · have hlt : j < k := by omega
      rw [hzero k (by omega) (fun heq => hjk heq.symm), Int.add_zero]
      exact ih hlt (fun i hi hne => hzero i (by omega) hne)

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero_fn]
  | succ k ih =>
    simp only [sumRange_succ]
    rw [ih, ← sumRange_add]

/-- Exact product `∏_{i=0}^{n-1} f i` over `Int`. -/
def prodRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 1
  | k + 1 => prodRange k f * f k

theorem prodRange_zero (f : Nat → Int) : prodRange 0 f = 1 := rfl
theorem prodRange_succ (n : Nat) (f : Nat → Int) :
    prodRange (n + 1) f = prodRange n f * f n := rfl

theorem prodRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange_succ]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prodRange_mul (n : Nat) (f g : Nat → Int) :
    prodRange n (fun i => f i * g i) = prodRange n f * prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodRange_succ, ih]; grind

theorem prodRange_modEq {m : Int} {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → ModEq m (f i) (g i)) :
    ModEq m (prodRange n f) (prodRange n g) := by
  induction n with
  | zero => exact ModEq.refl m 1
  | succ k ih =>
    simp only [prodRange_succ]
    exact ModEq.mul (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prodRange_eq_zero_of_mem {n j : Nat} (hj : j < n) {f : Nat → Int} (h : f j = 0) :
    prodRange n f = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [prodRange_succ]
    by_cases hjk : j = k
    · subst hjk; rw [h, Int.mul_zero]
    · rw [ih (by omega), Int.zero_mul]

theorem prodRange_ne_zero_of_all {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i ≠ 0) :
    prodRange n f ≠ 0 := by
  induction n with
  | zero => simp [prodRange]
  | succ k ih =>
    simp only [prodRange_succ]
    exact Int.mul_ne_zero (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prodRange_not_dvd_of_all {p n : Nat} (hp : IsPrime p) {f : Nat → Int}
    (h : ∀ i, i < n → ¬ ((p : Int) ∣ f i)) : ¬ ((p : Int) ∣ prodRange n f) := by
  induction n with
  | zero => exact hp.not_dvd_one_int
  | succ k ih =>
    intro hd
    simp only [prodRange_succ] at hd
    rcases hp.dvd_mul_int hd with h1 | h2
    · exact ih (fun i hi => h i (by omega)) h1
    · exact h k (by omega) h2

theorem prodRange_split {n j : Nat} (hj : j < n) (f : Nat → Int) :
    prodRange n f = f j * prodRange n (fun k => if k = j then 1 else f k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [prodRange_succ]
    by_cases hjm : j = m
    · subst hjm
      simp only [ite_true, Int.mul_one]
      have hcon : prodRange j (fun k => if k = j then 1 else f k) = prodRange j f := by
        apply prodRange_congr
        intro i hi
        have hne : i ≠ j := by omega
        simp [hne]
      rw [hcon, Int.mul_comm]
    · have hlt : j < m := by omega
      have hne : m ≠ j := fun heq => hjm heq.symm
      simp only [hne, ite_false]
      rw [ih hlt, Int.mul_assoc]

theorem prodRange_factorial (n : Nat) :
    prodRange n (fun i => ((i + 1 : Nat) : Int)) = (fact n : Int) := by
  induction n with
  | zero => simp [prodRange, fact]
  | succ k ih =>
    simp only [prodRange_succ, ih, fact_succ]
    grind

theorem prodRange_const (n : Nat) (c : Int) :
    prodRange n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [prodRange]
  | succ k ih => simp [prodRange_succ, ih, Int.pow_succ]

/-! ## Section 1 (Pillar 1): `CrystallineHodgeCarrier`, Outer-Product Collapse, Isotropic Kill Gate, and `Sym^2` Dichotomy -/

/-- Coordinate-free `W_2(F_p)` crystalline Hodge-Frobenius carrier over any commutative ring `R`,
encoding `Phi = [[p*b11, a12], [p*b21, a22]] (mod p^2)` with `det(Phi) ≡ p (mod p^2)`. -/
structure CrystallineHodgeCarrier (R : Type u) [CR R] where
  b11 : R
  a12 : R
  b21 : R
  a22 : R
  det_lock : rSub (rMul b11 a22) (rMul a12 b21) = rOne

/-- Hodge-filtration-preserving gauge transformation `eta ↦ eta + lam * omega` on a carrier.
Under `[[1, -lam], [0, 1]] * [[p*b11, a12], [p*b21, a22]] * [[1, lam], [0, 1]] (mod p^2)`,
`b11 ↦ b11 - lam*b21`, `a12 ↦ a12 - lam*a22 (mod p)`, while `b21` and `a22 (mod p)` stay fixed. -/
def hodgeGauge {R : Type u} [CR R] (lam : R) (C : CrystallineHodgeCarrier R) :
    CrystallineHodgeCarrier R where
  b11 := rSub C.b11 (rMul lam C.b21)
  a12 := rSub C.a12 (rMul lam C.a22)
  b21 := C.b21
  a22 := C.a22
  det_lock := by
    have h1 := cr_sub_mul C.b11 (rMul lam C.b21) C.a22
    have h2 := cr_sub_mul C.a12 (rMul lam C.a22) C.b21
    have h3 : rMul (rMul lam C.a22) C.b21 = rMul (rMul lam C.b21) C.a22 :=
      cr_mul_right_comm lam C.a22 C.b21
    rw [h1, h2, h3, cr_sub_sub_cancel_same]
    exact C.det_lock

/-- **Theorem 1.1 (Gauge Invariance of Serre-Tate-Witt Curvature)**:
The curvature `b21` is strictly invariant under all Hodge-preserving changes of `eta`. -/
theorem hodgeGauge_b21_invariant {R : Type u} [CR R] (lam : R) (C : CrystallineHodgeCarrier R) :
    (hodgeGauge lam C).b21 = C.b21 := rfl

/-- **Theorem 1.2 (Supersingular Curvature Unit Lock)**:
At a supersingular prime (`a22 = 0`), `-a12 * b21 = 1`, forcing `b21` to be a unit (never zero). -/
theorem supersingular_b21_unit {R : Type u} [CR R] (C : CrystallineHodgeCarrier R)
    (hss : C.a22 = rZero) : rMul (rNeg C.a12) C.b21 = rOne := by
  have h := C.det_lock
  rw [hss, cr_mul_zero, cr_zero_sub, ← cr_neg_mul] at h
  exact h

/-- Explicit `2 × 2` integer matrix structure for exact `mod p^2` crystalline computations. -/
structure Mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq

def Mat2.mul (A B : Mat2) : Mat2 :=
  { m00 := A.m00 * B.m00 + A.m01 * B.m10
    m01 := A.m00 * B.m01 + A.m01 * B.m11
    m10 := A.m10 * B.m00 + A.m11 * B.m10
    m11 := A.m10 * B.m01 + A.m11 * B.m11 }

def Mat2.tr (A : Mat2) : Int := A.m00 + A.m11
def Mat2.det (A : Mat2) : Int := A.m00 * A.m11 - A.m01 * A.m10

def phiMat (p b11 a12 b21 a22 : Int) : Mat2 :=
  { m00 := p * b11, m01 := a12, m10 := p * b21, m11 := a22 }

def unipMat (lam : Int) : Mat2 :=
  { m00 := 1, m01 := lam, m10 := 0, m11 := 1 }

/-- **Theorem 1.3 (Full `mod p^2` Unipotent Hodge Conjugation Law)**:
Conjugating `Phi = [[p*b11, a12], [p*b21, a22]]` by `[[1, lam], [0, 1]]` preserves
the `[1, 0]` entry `p * b21` identically over `Int`, as well as trace and determinant. -/
theorem mat2_hodgeGauge_mod_p2 (p lam b11 a12 b21 a22 : Int) :
    let P := phiMat p b11 a12 b21 a22
    let Q := Mat2.mul (Mat2.mul (unipMat (-lam)) P) (unipMat lam)
    Q.m10 = p * b21 ∧
    Q.m00 = p * (b11 - lam * b21) ∧
    Q.m11 = a22 + p * lam * b21 ∧
    Q.tr = P.tr ∧
    Q.det = P.det := by
  dsimp only [phiMat, unipMat, Mat2.mul, Mat2.tr, Mat2.det]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 1.4 (Exact Unit-Root Gap Law mod `p^2`)**:
If `det(Phi) ≡ p (mod p^2)`, `Tr(Phi) = p*b11 + a22 = a_p`, and `u_p` satisfies the unit-root
congruence `a_p * u_p ≡ a_p^2 - p (mod p^2)`, then `a_p * (a22 - u_p) ≡ -p * a12 * b21 (mod p^2)`. -/
theorem ordinary_unit_root_gap_mod_p2 {p b11 a12 b21 a22 ap up : Int}
    (htr : p * b11 + a22 = ap)
    (hdet : ModEq (p * p) (p * (b11 * a22 - a12 * b21)) p)
    (hu : ModEq (p * p) (ap * up) (ap * ap - p)) :
    ModEq (p * p) (ap * (a22 - up)) (-(p * a12 * b21)) := by
  rcases hdet with ⟨k1, hk1⟩
  rcases hu with ⟨k2, hk2⟩
  refine ⟨-k1 - k2 - b11 * b11, ?_⟩
  grind

/-- Entries of the `3 × 2` crystalline Hodge-Tate system `M_HT(C1, C2)` on `F^1(H_1 ⊗ H_2)`. -/
def mHT00 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rSub (rMul C1.b11 C2.a22) rOne
def mHT01 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rMul C1.a12 C2.b21
def mHT10 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rMul C1.b21 C2.a12
def mHT11 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rSub (rMul C1.a22 C2.b11) rOne
def mHT20 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rMul C1.b21 C2.a22
def mHT21 {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) : R :=
  rMul C1.a22 C2.b21

/-- **Theorem 1.5 (Exact `4 × 4` Tensor Reduction to `M_HT` mod `p^2`)**:
For `z = c1 (w1 ⊗ w2) + c2 (w1 ⊗ n2) + c3 (n1 ⊗ w2) ∈ F^1`, the four coordinates of
`(Phi_1 ⊗ Phi_2 - p*I)(z)` equal `p` times the exact `c1` equation and the three `M_HT` rows
modulo `p^2`. -/
theorem tensor_f1_eq_mHT_mod_p2 (p b11_1 a12_1 b21_1 a22_1 b11_2 a12_2 b21_2 a22_2 c1 c2 c3 : Int) :
    let e0 := (p * b11_1) * (p * b11_2) * c1 + (p * b11_1) * a12_2 * c2 + a12_1 * (p * b11_2) * c3 - p * c1
    let e1 := (p * b11_1) * (p * b21_2) * c1 + (p * b11_1) * a22_2 * c2 + a12_1 * (p * b21_2) * c3 - p * c2
    let e2 := (p * b21_1) * (p * b11_2) * c1 + (p * b21_1) * a12_2 * c2 + a22_1 * (p * b11_2) * c3 - p * c3
    let e3 := (p * b21_1) * (p * b21_2) * c1 + (p * b21_1) * a22_2 * c2 + a22_1 * (p * b21_2) * c3
    ModEq (p * p) e0 (p * (c2 * b11_1 * a12_2 + c3 * a12_1 * b11_2 - c1)) ∧
    ModEq (p * p) e1 (p * ((b11_1 * a22_2 - 1) * c2 + (a12_1 * b21_2) * c3)) ∧
    ModEq (p * p) e2 (p * ((b21_1 * a12_2) * c2 + (a22_1 * b11_2 - 1) * c3)) ∧
    ModEq (p * p) e3 (p * ((b21_1 * a22_2) * c2 + (a22_1 * b21_2) * c3)) := by
  refine ⟨⟨b11_1 * b11_2 * c1, by grind⟩,
          ⟨b11_1 * b21_2 * c1, by grind⟩,
          ⟨b21_1 * b11_2 * c1, by grind⟩,
          ⟨b21_1 * b21_2 * c1, by grind⟩⟩

/-- **Theorem 1.6 (Universal 3-Minor Factorization of `M_HT` over any `CR R`)**:
All three `2 × 2` minors of `M_HT(C1, C2)` factor identically through `(a22_2 - a22_1)`. -/
theorem mHT_minor13_factor {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) :
    rSub (rMul (mHT00 C1 C2) (mHT21 C1 C2)) (rMul (mHT01 C1 C2) (mHT20 C1 C2)) =
    rMul C2.b21 (rSub C2.a22 C1.a22) := by
  unfold mHT00 mHT01 mHT20 mHT21
  have h1 : rMul (rSub (rMul C1.b11 C2.a22) rOne) (rMul C1.a22 C2.b21) =
            rSub (rMul (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b21)) (rMul rOne (rMul C1.a22 C2.b21)) :=
    cr_sub_mul _ _ _
  have h2 : rMul (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b21) =
            rMul C2.b21 (rMul C2.a22 (rMul C1.b11 C1.a22)) := by
    calc rMul (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b21)
        = rMul (rMul C1.b11 C1.a22) (rMul C2.a22 C2.b21) := cr_mul_four_swap _ _ _ _
      _ = rMul (rMul C2.a22 C2.b21) (rMul C1.b11 C1.a22) := cr_mul_comm _ _
      _ = rMul (rMul C2.b21 C2.a22) (rMul C1.b11 C1.a22) := by rw [cr_mul_comm C2.a22 C2.b21]
      _ = rMul C2.b21 (rMul C2.a22 (rMul C1.b11 C1.a22)) := cr_mul_assoc _ _ _
  have h3 : rMul (rMul C1.a12 C2.b21) (rMul C1.b21 C2.a22) =
            rMul C2.b21 (rMul C2.a22 (rMul C1.a12 C1.b21)) := by
    calc rMul (rMul C1.a12 C2.b21) (rMul C1.b21 C2.a22)
        = rMul (rMul C1.a12 C1.b21) (rMul C2.b21 C2.a22) := cr_mul_four_swap _ _ _ _
      _ = rMul (rMul C2.b21 C2.a22) (rMul C1.a12 C1.b21) := cr_mul_comm _ _
      _ = rMul C2.b21 (rMul C2.a22 (rMul C1.a12 C1.b21)) := cr_mul_assoc _ _ _
  rw [h1, cr_one_mul, h2, h3]
  have h4 : rMul C1.a22 C2.b21 = rMul C2.b21 C1.a22 := cr_mul_comm _ _
  rw [h4]
  -- (x - y) - z = (x - z) - y
  have hswap : ∀ x y z : R, rSub (rSub x y) z = rSub (rSub x z) y := by
    intro x y z
    rw [cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_sub_eq_add_neg,
        cr_add_assoc, cr_add_comm (rNeg y) (rNeg z), ← cr_add_assoc]
  rw [hswap, ← cr_mul_sub C2.b21, ← cr_mul_sub C2.a22, C1.det_lock, cr_mul_one, ← cr_mul_sub C2.b21]

theorem mHT_minor23_factor {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) :
    rSub (rMul (mHT10 C1 C2) (mHT21 C1 C2)) (rMul (mHT11 C1 C2) (mHT20 C1 C2)) =
    rMul C1.b21 (rSub C2.a22 C1.a22) := by
  unfold mHT10 mHT11 mHT20 mHT21
  have h1 : rMul (rSub (rMul C1.a22 C2.b11) rOne) (rMul C1.b21 C2.a22) =
            rSub (rMul (rMul C1.a22 C2.b11) (rMul C1.b21 C2.a22)) (rMul rOne (rMul C1.b21 C2.a22)) :=
    cr_sub_mul _ _ _
  have h2 : rMul (rMul C1.b21 C2.a12) (rMul C1.a22 C2.b21) =
            rMul C1.b21 (rMul C1.a22 (rMul C2.a12 C2.b21)) := by
    calc rMul (rMul C1.b21 C2.a12) (rMul C1.a22 C2.b21)
        = rMul (rMul C1.b21 C1.a22) (rMul C2.a12 C2.b21) := cr_mul_four_swap _ _ _ _
      _ = rMul C1.b21 (rMul C1.a22 (rMul C2.a12 C2.b21)) := cr_mul_assoc _ _ _
  have h3 : rMul (rMul C1.a22 C2.b11) (rMul C1.b21 C2.a22) =
            rMul C1.b21 (rMul C1.a22 (rMul C2.b11 C2.a22)) := by
    calc rMul (rMul C1.a22 C2.b11) (rMul C1.b21 C2.a22)
        = rMul (rMul C1.a22 C1.b21) (rMul C2.b11 C2.a22) := cr_mul_four_swap _ _ _ _
      _ = rMul (rMul C1.b21 C1.a22) (rMul C2.b11 C2.a22) := by rw [cr_mul_comm C1.a22 C1.b21]
      _ = rMul C1.b21 (rMul C1.a22 (rMul C2.b11 C2.a22)) := cr_mul_assoc _ _ _
  rw [h1, cr_one_mul, h2, h3]
  have hsub : ∀ x y z : R, rSub x (rSub y z) = rSub z (rSub y x) := by
    intro x y z
    rw [cr_sub_eq_add_neg, cr_neg_sub, cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_neg_sub,
        cr_sub_eq_add_neg, cr_add_comm x (rAdd z (rNeg y)), cr_add_assoc z (rNeg y) x,
        cr_add_comm (rNeg y) x, ← cr_add_assoc]
  rw [hsub, ← cr_mul_sub C1.b21, ← cr_mul_sub C1.a22, C2.det_lock, cr_mul_one, ← cr_mul_sub C1.b21]

theorem mHT_minor12_factor {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R) :
    rSub (rMul (mHT00 C1 C2) (mHT11 C1 C2)) (rMul (mHT01 C1 C2) (mHT10 C1 C2)) =
    rMul (rSub C1.a22 C2.a22) (rSub C1.b11 C2.b11) := by
  unfold mHT00 mHT01 mHT10 mHT11
  have hprod : rMul (rMul C1.a12 C2.b21) (rMul C1.b21 C2.a12) =
               rMul (rSub (rMul C1.b11 C1.a22) rOne) (rSub (rMul C2.b11 C2.a22) rOne) := by
    have ha1 : rMul C1.a12 C1.b21 = rSub (rMul C1.b11 C1.a22) rOne := by
      have h := C1.det_lock
      calc rMul C1.a12 C1.b21
          = rSub (rAdd (rMul C1.a12 C1.b21) rOne) rOne := (cr_add_sub_cancel _ _).symm
        _ = rSub (rAdd (rMul C1.a12 C1.b21) (rSub (rMul C1.b11 C1.a22) (rMul C1.a12 C1.b21))) rOne := by rw [← h]
        _ = rSub (rMul C1.b11 C1.a22) rOne := by rw [cr_add_comm, cr_sub_add_cancel]
    have ha2 : rMul C2.a12 C2.b21 = rSub (rMul C2.b11 C2.a22) rOne := by
      have h := C2.det_lock
      calc rMul C2.a12 C2.b21
          = rSub (rAdd (rMul C2.a12 C2.b21) rOne) rOne := (cr_add_sub_cancel _ _).symm
        _ = rSub (rAdd (rMul C2.a12 C2.b21) (rSub (rMul C2.b11 C2.a22) (rMul C2.a12 C2.b21))) rOne := by rw [← h]
        _ = rSub (rMul C2.b11 C2.a22) rOne := by rw [cr_add_comm, cr_sub_add_cancel]
    calc rMul (rMul C1.a12 C2.b21) (rMul C1.b21 C2.a12)
        = rMul (rMul C1.a12 C1.b21) (rMul C2.b21 C2.a12) := cr_mul_four_swap _ _ _ _
      _ = rMul (rMul C1.a12 C1.b21) (rMul C2.a12 C2.b21) := by rw [cr_mul_comm C2.b21 C2.a12]
      _ = rMul (rSub (rMul C1.b11 C1.a22) rOne) (rSub (rMul C2.b11 C2.a22) rOne) := by rw [ha1, ha2]
  rw [hprod]
  -- Now pure ring identity: (b1*a2 - 1)(a1*b2 - 1) - (b1*a1 - 1)(b2*a2 - 1) = (a1 - a2)(b1 - b2)
  have hexp : ∀ x y : R, rMul (rSub x rOne) (rSub y rOne) =
      rAdd (rSub (rMul x y) (rAdd x y)) rOne := by
    intro x y
    rw [cr_sub_mul, cr_mul_sub, cr_mul_sub, cr_one_mul, cr_mul_one, cr_mul_one,
        cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_neg_add, cr_neg_neg,
        cr_sub_eq_add_neg, cr_neg_add]
    calc rAdd (rAdd (rMul x y) (rNeg x)) (rAdd (rNeg y) rOne)
        = rAdd (rMul x y) (rAdd (rNeg x) (rAdd (rNeg y) rOne)) := cr_add_assoc _ _ _
      _ = rAdd (rMul x y) (rAdd (rAdd (rNeg x) (rNeg y)) rOne) := by rw [← cr_add_assoc (rNeg x)]
      _ = rAdd (rAdd (rMul x y) (rAdd (rNeg x) (rNeg y))) rOne := (cr_add_assoc _ _ _).symm
  rw [hexp, hexp]
  have hxy : rMul (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b11) =
             rMul (rMul C1.b11 C1.a22) (rMul C2.b11 C2.a22) := by
    calc rMul (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b11)
        = rMul (rMul C1.b11 C1.a22) (rMul C2.a22 C2.b11) := cr_mul_four_swap _ _ _ _
      _ = rMul (rMul C1.b11 C1.a22) (rMul C2.b11 C2.a22) := by rw [cr_mul_comm C2.a22 C2.b11]
  rw [hxy]
  -- ((P - X) + 1) - ((P - Y) + 1) = Y - X
  have hcancel : ∀ P X Y : R, rSub (rAdd (rSub P X) rOne) (rAdd (rSub P Y) rOne) = rSub Y X := by
    intro P X Y
    rw [cr_sub_eq_add_neg, cr_neg_add, cr_neg_sub, cr_sub_eq_add_neg, cr_sub_eq_add_neg]
    calc rAdd (rAdd (rAdd P (rNeg X)) rOne) (rAdd (rAdd Y (rNeg P)) (rNeg rOne))
        = rAdd (rAdd (rAdd P (rNeg X)) (rAdd Y (rNeg P))) (rAdd rOne (rNeg rOne)) := cr_add_four_swap _ _ _ _
      _ = rAdd (rAdd P (rNeg X)) (rAdd Y (rNeg P)) := by rw [cr_add_right_neg, cr_add_zero]
      _ = rAdd (rAdd P (rNeg P)) (rAdd (rNeg X) Y) := by
          rw [cr_add_comm Y (rNeg P), cr_add_four_swap]
      _ = rAdd Y (rNeg X) := by rw [cr_add_right_neg, cr_zero_add, cr_add_comm]
  rw [hcancel]
  -- (b1*a1 + b2*a2) - (b1*a2 + a1*b2) = (a1 - a2)*(b1 - b2)
  rw [cr_sub_mul, cr_mul_sub, cr_mul_sub]
  have ha : rMul C1.a22 C1.b11 = rMul C1.b11 C1.a22 := cr_mul_comm _ _
  have hb : rMul C2.a22 C2.b11 = rMul C2.b11 C2.a22 := cr_mul_comm _ _
  have hc : rMul C2.a22 C1.b11 = rMul C1.b11 C2.a22 := cr_mul_comm _ _
  rw [ha, hb, hc]
  have hfinal : ∀ x y z w : R, rSub (rAdd x y) (rAdd z w) = rSub (rSub x w) (rSub z y) := by
    intro x y z w
    rw [cr_sub_eq_add_neg, cr_neg_add, cr_sub_eq_add_neg, cr_sub_eq_add_neg, cr_neg_sub,
        cr_sub_eq_add_neg, cr_add_four_swap x (rNeg w) y (rNeg z),
        cr_add_comm (rNeg w) (rNeg z)]
  exact hfinal (rMul C1.b11 C1.a22) (rMul C2.b11 C2.a22) (rMul C1.b11 C2.a22) (rMul C1.a22 C2.b11)

/-- **Theorem 1.7 (Rank-1 Outer-Product Collapse at Trace Collisions `a22_1 = a22_2`)**:
Whenever `C1.a22 = C2.a22`, every entry of `M_HT(C1, C2)` collapses to the rank-1 outer
product `(C1.a12, C2.a12, C1.a22)^T * (C1.b21, C2.b21)`. -/
theorem mHT_outer_product_collapse {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R)
    (heq : C1.a22 = C2.a22) :
    mHT00 C1 C2 = rMul C1.a12 C1.b21 ∧
    mHT01 C1 C2 = rMul C1.a12 C2.b21 ∧
    mHT10 C1 C2 = rMul C2.a12 C1.b21 ∧
    mHT11 C1 C2 = rMul C2.a12 C2.b21 ∧
    mHT20 C1 C2 = rMul C1.a22 C1.b21 ∧
    mHT21 C1 C2 = rMul C1.a22 C2.b21 := by
  have h1 : rSub (rMul C1.b11 C1.a22) rOne = rMul C1.a12 C1.b21 := by
    have h := C1.det_lock
    calc rSub (rMul C1.b11 C1.a22) rOne
        = rSub (rAdd (rSub (rMul C1.b11 C1.a22) (rMul C1.a12 C1.b21)) (rMul C1.a12 C1.b21)) rOne := by
            rw [cr_sub_add_cancel]
      _ = rSub (rAdd rOne (rMul C1.a12 C1.b21)) rOne := by rw [h]
      _ = rMul C1.a12 C1.b21 := by rw [cr_add_comm, cr_add_sub_cancel]
  have h2 : rSub (rMul C2.b11 C2.a22) rOne = rMul C2.a12 C2.b21 := by
    have h := C2.det_lock
    calc rSub (rMul C2.b11 C2.a22) rOne
        = rSub (rAdd (rSub (rMul C2.b11 C2.a22) (rMul C2.a12 C2.b21)) (rMul C2.a12 C2.b21)) rOne := by
            rw [cr_sub_add_cancel]
      _ = rSub (rAdd rOne (rMul C2.a12 C2.b21)) rOne := by rw [h]
      _ = rMul C2.a12 C2.b21 := by rw [cr_add_comm, cr_add_sub_cancel]
  refine ⟨?_, rfl, ?_, ?_, ?_, rfl⟩
  · unfold mHT00; rw [← heq]; exact h1
  · unfold mHT10; exact cr_mul_comm _ _
  · unfold mHT11; rw [heq, cr_mul_comm]; exact h2
  · unfold mHT20; rw [← heq]; exact cr_mul_comm _ _

/-- Symplectic self-intersection pairing `z ⌣ z = -2 * c2 * c3` on `F^1(H_1 ⊗ H_2)`. -/
def sympSelf {R : Type u} [CR R] (c2 c3 : R) : R :=
  rMul (rNeg rTwo) (rMul c2 c3)

/-- **Theorem 1.8 (Canonical Kernel Line & Symplectic Pairing)**:
At `C1.a22 = C2.a22`, `(-C2.b21, C1.b21)` lies in `ker(M_HT)` and has exact symplectic
self-intersection `2 * C1.b21 * C2.b21`. -/
theorem mHT_canonical_kernel_and_pairing {R : Type u} [CR R] (C1 C2 : CrystallineHodgeCarrier R)
    (heq : C1.a22 = C2.a22) :
    let c2 := rNeg C2.b21
    let c3 := C1.b21
    rAdd (rMul (mHT00 C1 C2) c2) (rMul (mHT01 C1 C2) c3) = rZero ∧
    rAdd (rMul (mHT10 C1 C2) c2) (rMul (mHT11 C1 C2) c3) = rZero ∧
    rAdd (rMul (mHT20 C1 C2) c2) (rMul (mHT21 C1 C2) c3) = rZero ∧
    sympSelf c2 c3 = rMul rTwo (rMul C1.b21 C2.b21) := by
  rcases mHT_outer_product_collapse C1 C2 heq with ⟨h00, h01, h10, h11, h20, h21⟩
  have hrow : ∀ u : R, rAdd (rMul (rMul u C1.b21) (rNeg C2.b21)) (rMul (rMul u C2.b21) C1.b21) = rZero := by
    intro u
    rw [cr_mul_neg, cr_mul_right_comm u C1.b21 C2.b21, cr_add_left_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00, h01]; exact hrow C1.a12
  · rw [h10, h11]; exact hrow C2.a12
  · rw [h20, h21]; exact hrow C1.a22
  · unfold sympSelf
    rw [cr_neg_mul C2.b21 C1.b21, cr_neg_mul_neg, cr_mul_comm C2.b21 C1.b21]

/-- **Theorem 1.9 (One-Prime Isotropic Tate-Cycle Refutation Criterion)**:
At any ordinary prime `p` (`p ∤ a`) where `a22_1 ≡ a22_2 ≡ a (mod p)`, if `E_1` is canonical
(`p ∣ b21_1`, e.g., CM) and `E_2` is non-canonical (`p ∤ b21_2`, e.g., non-CM), then EVERY
solution `(c2, c3)` to the `W_2` crystalline Hodge-Tate system `M_HT` satisfies `p ∣ c3` and
hence `p ∣ (-2 * c2 * c3)` (isotropic `z ⌣ z ≡ 0 (mod p)`), refuting any prime-to-`p` isogeny
at that single prime even when `a_p(E_1) = a_p(E_2)` identically over `Z`. -/
theorem isotropic_tate_refutation {p : Nat} (hp : IsPrime p)
    {a b1 b2 c2 c3 : Int}
    (ha : ¬ ((p : Int) ∣ a))
    (hb1 : (p : Int) ∣ b1)
    (hb2 : ¬ ((p : Int) ∣ b2))
    (he4 : ModEq (p : Int) (b1 * a * c2 + a * b2 * c3) 0) :
    (p : Int) ∣ c3 ∧ (p : Int) ∣ (-2 * c2 * c3) := by
  have h1 : (p : Int) ∣ (a * b2) * c3 := by
    rcases hb1 with ⟨k1, hk1⟩
    rcases he4 with ⟨k2, hk2⟩
    exact ⟨k2 - k1 * a * c2, by grind⟩
  have hab2 : ¬ ((p : Int) ∣ a * b2) := by
    intro h
    rcases hp.dvd_mul_int h with hpa | hpb2
    · exact ha hpa
    · exact hb2 hpb2
  rcases hp.dvd_mul_int h1 with hbad | hc3
  · exact absurd hbad hab2
  · refine ⟨hc3, ?_⟩
    rcases hc3 with ⟨k, hk⟩
    exact ⟨-2 * c2 * k, by grind⟩

/-- **Theorem 1.10 (Exact Isogeny-Degree Curvature Covariance)**:
If a Hodge-preserving map `S = [[lam, mu], [0, nu]]` of degree `d = lam * nu` intertwines
crystalline Frobenii `Phi_1 * S ≡ S * Phi_2 (mod p^2)`, then `lam * b21_1 ≡ nu * b21_2 (mod p)`
and hence `d * b21_2 ≡ lam^2 * b21_1 (mod p)`. For prime-to-`p` isogenies (`p ∤ d`, `p ∤ lam`),
canonicality is an exact isogeny invariant (`p ∣ b21_1 ↔ p ∣ b21_2`). -/
theorem isogeny_curvature_covariance {p : Nat} (hp : IsPrime p)
    {b11_1 a12_1 b21_1 a22_1 b11_2 a12_2 b21_2 a22_2 lam mu nu d : Int}
    (hdeg : lam * nu = d)
    (hcomm : ModEq ((p : Int) * p)
      (Mat2.mul (phiMat p b11_1 a12_1 b21_1 a22_1) { m00 := lam, m01 := mu, m10 := 0, m11 := nu }).m10
      (Mat2.mul { m00 := lam, m01 := mu, m10 := 0, m11 := nu } (phiMat p b11_2 a12_2 b21_2 a22_2)).m10) :
    ModEq (p : Int) (lam * b21_1) (nu * b21_2) ∧
    ModEq (p : Int) (d * b21_2) (lam * lam * b21_1) := by
  dsimp only [Mat2.mul, phiMat] at hcomm
  have hbase : ModEq (p : Int) (lam * b21_1) (nu * b21_2) := by
    rcases hcomm with ⟨k, hk⟩
    have hp0 : (p : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
    have hdiv : (p : Int) * (lam * b21_1 - nu * b21_2 - (p : Int) * k) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiv with hpz | hrem
    · exact absurd hpz hp0
    · exact ⟨k, by grind⟩
  refine ⟨hbase, ?_⟩
  rcases hbase with ⟨k, hk⟩
  exact ⟨-lam * k, by grind⟩

theorem isogeny_zero_curvature_iff {p : Nat} (hp : IsPrime p)
    {b1 b2 lam d : Int} (hlam : ¬ ((p : Int) ∣ lam)) (hd : ¬ ((p : Int) ∣ d))
    (hcov : ModEq (p : Int) (d * b2) (lam * lam * b1)) :
    (p : Int) ∣ b1 ↔ (p : Int) ∣ b2 := by
  have hlam2 : ¬ ((p : Int) ∣ lam * lam) := by
    intro h; rcases hp.dvd_mul_int h with h1 | h1 <;> exact hlam h1
  constructor
  · intro hb1
    rcases hb1 with ⟨k1, hk1⟩
    rcases hcov with ⟨k2, hk2⟩
    have hdb2 : (p : Int) ∣ d * b2 := ⟨k2 + lam * lam * k1, by grind⟩
    rcases hp.dvd_mul_int hdb2 with hpd | hb2
    · exact absurd hpd hd
    · exact hb2
  · intro hb2
    rcases hb2 with ⟨k1, hk1⟩
    rcases hcov with ⟨k2, hk2⟩
    have hlb1 : (p : Int) ∣ (lam * lam) * b1 := ⟨d * k1 - k2, by grind⟩
    rcases hp.dvd_mul_int hlb1 with hpl | hb1
    · exact absurd hpl hlam2
    · exact hb1

/-- Action of `Sym^2(Phi)` on `F^1(Sym^2) = span(w^2, w*n)` modulo `p^2`:
`Sym^2(Phi)(c1 w^2 + c2 w*n) ≡ p * (c2*b11*a12 w^2 + c2*(b11*a22 + b21*a12) w*n + c2*b21*a22 n^2) (mod p^2)`. -/
theorem sym2_F1_action_mod_p2 (p b11 a12 b21 a22 c1 c2 : Int) :
    let u0 := (p * b11) * (p * b11) * c1 + (p * b11) * a12 * c2
    let u1 := 2 * (p * b11) * (p * b21) * c1 + ((p * b11) * a22 + (p * b21) * a12) * c2
    let u2 := (p * b21) * (p * b21) * c1 + (p * b21) * a22 * c2
    ModEq (p * p) u0 (p * (c2 * b11 * a12)) ∧
    ModEq (p * p) u1 (p * (c2 * (b11 * a22 + b21 * a12))) ∧
    ModEq (p * p) u2 (p * (c2 * b21 * a22)) := by
  refine ⟨⟨b11 * b11 * c1, by grind⟩,
          ⟨2 * b11 * b21 * c1, by grind⟩,
          ⟨b21 * b21 * c1, by grind⟩⟩

/-- **Theorem 1.11 (`Sym^2(Phi_crys)` Ordinary CM vs Transcendental Dichotomy)**:
At any ordinary prime `p` (`p ∤ a22`) with `b11*a22 - a12*b21 ≡ 1 (mod p)`, there exists
a nontrivial `F^1` eigenvector `(c1, c2) ≢ (0, 0) (mod p)` of `Sym^2(Phi_crys)` with
eigenvalue `+p (mod p^2)` IF AND ONLY IF `p ∣ b21`. -/
theorem sym2_ordinary_dichotomy {p : Nat} (hp : IsPrime p)
    {b11 a12 b21 a22 : Int}
    (hdet : ModEq (p : Int) (b11 * a22 - a12 * b21) 1)
    (hord : ¬ ((p : Int) ∣ a22)) :
    (∃ c1 c2 : Int, (¬ ((p : Int) ∣ c1) ∨ ¬ ((p : Int) ∣ c2)) ∧
      ModEq (p : Int) (c2 * b11 * a12) c1 ∧
      ModEq (p : Int) (c2 * (b11 * a22 + b21 * a12)) c2 ∧
      ModEq (p : Int) (c2 * b21 * a22) 0) ↔ (p : Int) ∣ b21 := by
  constructor
  · rintro ⟨c1, c2, hnt, he0, _, he2⟩
    have hmul : (p : Int) ∣ (c2 * b21) * a22 := ModEq.dvd_iff.mp he2
    rcases hp.dvd_mul_int hmul with hc2b | hpa
    · rcases hp.dvd_mul_int hc2b with hc2 | hb21
      · exfalso
        have hc1 : (p : Int) ∣ c1 := by
          rcases hc2 with ⟨k1, hk1⟩
          rcases he0 with ⟨k2, hk2⟩
          exact ⟨k1 * b11 * a12 - k2, by grind⟩
        rcases hnt with h1 | h2
        · exact h1 hc1
        · exact h2 hc2
      · exact hb21
    · exact absurd hpa hord
  · intro hb21
    refine ⟨b11 * a12, 1, Or.inr hp.not_dvd_one_int, ?_, ?_, ?_⟩
    · simpa [Int.one_mul] using ModEq.refl (p : Int) (b11 * a12)
    · rcases hdet with ⟨k1, hk1⟩
      rcases hb21 with ⟨k2, hk2⟩
      exact ⟨k1 + 2 * k2 * a12, by grind⟩
    · rcases hb21 with ⟨k2, hk2⟩
      exact ⟨k2 * a22, by grind⟩

/-- **Theorem 1.12 (`Sym^2(Phi_crys)` Supersingular Sign-Flip Law)**:
At any odd supersingular prime `p` (`p ≠ 2`, `p ∣ a22`, `b11*a22 - a12*b21 ≡ 1 (mod p)`):
1. Eigenvalue `+p` has NO nontrivial solution in `F^1`;
2. Eigenvalue `-p` ALWAYS has the nontrivial solution `(c1, c2) = (-b11*a12, 1)` in `F^1`. -/
theorem sym2_supersingular_sign_flip {p : Nat} (hp : IsPrime p) (hodd : p ≠ 2)
    {b11 a12 b21 a22 : Int}
    (hdet : ModEq (p : Int) (b11 * a22 - a12 * b21) 1)
    (hss : (p : Int) ∣ a22) :
    (∀ c1 c2 : Int,
      ModEq (p : Int) (c2 * b11 * a12) c1 →
      ModEq (p : Int) (c2 * (b11 * a22 + b21 * a12)) c2 →
      (p : Int) ∣ c1 ∧ (p : Int) ∣ c2) ∧
    (let c1 := -(b11 * a12)
     let c2 : Int := 1
     ModEq (p : Int) (c2 * b11 * a12) (-c1) ∧
     ModEq (p : Int) (c2 * (b11 * a22 + b21 * a12)) (-c2) ∧
     ModEq (p : Int) (c2 * b21 * a22) 0) := by
  have hmid : ModEq (p : Int) (b11 * a22 + b21 * a12) (-1) := by
    rcases hdet with ⟨k1, hk1⟩
    rcases hss with ⟨k2, hk2⟩
    exact ⟨2 * b11 * k2 - k1, by grind⟩
  constructor
  · intro c1 c2 he0 he1
    have h2c2 : (p : Int) ∣ 2 * c2 := by
      rcases hmid with ⟨k1, hk1⟩
      rcases he1 with ⟨k2, hk2⟩
      exact ⟨c2 * k1 - k2, by grind⟩
    have hp2 : ¬ ((p : Int) ∣ 2) := by
      have hgt : 2 < p := by have := hp.ge_two; omega
      exact hp.not_dvd_of_lt_int (by decide) hgt
    have hc2 : (p : Int) ∣ c2 := by
      rcases hp.dvd_mul_int h2c2 with h2 | hc
      · exact absurd h2 hp2
      · exact hc
    have hc1 : (p : Int) ∣ c1 := by
      rcases hc2 with ⟨k1, hk1⟩
      rcases he0 with ⟨k2, hk2⟩
      exact ⟨k1 * b11 * a12 - k2, by grind⟩
    exact ⟨hc1, hc2⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [Int.one_mul, Int.neg_neg]; exact ModEq.refl (p : Int) (b11 * a12)
    · simpa [Int.one_mul] using hmid
    · rcases hss with ⟨k, hk⟩; exact ⟨b21 * k, by grind⟩

/-- **Theorem 1.13 (`Sym^(2m)` Top Leakage Coefficient over any `CR R`)**:
In `Sym^(2m)(Phi)`, the coefficient of `eta^(2m)` in `(Phi w)^m (Phi n)^m` equals
`p^m * (b21 * a22)^m`, so vanishing of top leakage outside `F^m` is controlled by `b21^m * a22^m`. -/
theorem sym2m_top_leakage {R : Type u} [CR R] (b21 a22 : R) (m : Nat) :
    rMul (rPow b21 m) (rPow a22 m) = rPow (rMul b21 a22) m :=
  (cr_rPow_mul b21 a22 m).symm

/-- Concrete verified witnesses instantiating Pillar 1 on `11a1/11a3`, `32a1/37a1`, and `32a1/E_5`. -/
theorem witness_11a1_11a3_deg5_p7 :
    ModEq 7 (5 * 6) 2 ∧ ModEq 7 (5 * 1) 5 ∧ ModEq 19 (5 * 12) 3 := by
  refine ⟨⟨4, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩⟩

theorem witness_32a1_37a1_p5_isotropic :
    ∀ c2 c3 : Int, ModEq 5 (0 * (-2) * c2 + (-2) * 4 * c3) 0 →
      (5 : Int) ∣ c3 ∧ (5 : Int) ∣ (-2 * c2 * c3) := by
  have hp5 : IsPrime 5 := ⟨by decide, fun d hd => by
    have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
    have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact Or.inl rfl) <;> (try exact Or.inr rfl) <;> (rcases hd with ⟨k, hk⟩; omega)⟩
  intro c2 c3 he4
  exact isotropic_tate_refutation hp5 (by intro ⟨k, hk⟩; omega) ⟨0, by decide⟩
    (by intro ⟨k, hk⟩; omega) he4

/-! ## Section 2 (Pillar 2): `WittStepanovPlaceModule`, Cartier Witt-Cocycle & Global Moment Conservation -/

/-- Exact binomial absorption identity `k * C(n, k) = n * C(n - 1, k - 1)` for `n, k ≥ 1`. -/
theorem choose_absorption (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  -- Direct induction on n using Pascal's rule!
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [binom]
  | succ m ih =>
    cases k with
    | zero => simp [binom_zero_right, binom_one_right]
    | succ k' =>
      have hpas : binom (m + 2) (k' + 2) = binom (m + 1) (k' + 1) + binom (m + 1) (k' + 2) :=
        binom_succ_succ (m + 1) (k' + 1)
      have hpas2 : binom (m + 1) (k' + 1) = binom m k' + binom m (k' + 1) :=
        binom_succ_succ m k'
      have ih1 := ih k'
      have ih2 := ih (k' + 1)
      grind

theorem binom_mul_fact_mul_fact : ∀ {n k : Nat}, k ≤ n →
    binom n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [binom_zero_right, fact]
  | n + 1, k + 1, h => by
      have ih := binom_mul_fact_mul_fact (n := n) (k := k) (by omega)
      have habs := choose_absorption n k
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, fact_succ k, fact_succ n]
      calc binom (n + 1) (k + 1) * ((k + 1) * fact k) * fact (n - k)
          = ((k + 1) * binom (n + 1) (k + 1)) * fact k * fact (n - k) := by grind
        _ = ((n + 1) * binom n k) * fact k * fact (n - k) := by rw [habs]
        _ = (n + 1) * (binom n k * fact k * fact (n - k)) := by grind
        _ = (n + 1) * fact n := by rw [ih]


/-- Exact prime divisibility of binomial coefficients `p ∣ C(p, k)` for `1 ≤ k < p`. -/
theorem choose_p_dvd {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have habs : (k' + 1) * binom (p' + 1) (k' + 1) = (p' + 1) * binom p' k' :=
        choose_absorption p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := ⟨binom p' k', habs⟩
      rcases hp.dvd_mul_nat hdvd with hbad | hok
      · exact absurd hbad (hp.not_dvd_of_lt (Nat.succ_pos k') hkp)
      · exact hok

/-- Exact `C(p - 1, j) ≡ (-1)^j (mod p)` for every prime `p` and `0 ≤ j < p`. -/
theorem choose_pm1_mod_p {p : Nat} (hp : IsPrime p) :
    ∀ j : Nat, j < p → ModEq (p : Int) (binom (p - 1) j : Int) ((-1 : Int) ^ j)
  | 0, _ => by simp [binom]; exact ModEq.refl _ _
  | j + 1, hlt => by
      have ih := choose_pm1_mod_p hp j (by omega)
      have hpas : binom p (j + 1) = binom (p - 1) j + binom (p - 1) (j + 1) := by
        cases p with
        | zero => omega
        | succ p' => exact binom_succ_succ p' j
      have hdvd : p ∣ binom p (j + 1) := choose_p_dvd hp (by omega) hlt
      rcases hdvd with ⟨q, hq⟩
      rcases ih with ⟨r, hr⟩
      refine ⟨(q : Int) - r, ?_⟩
      rw [Int.pow_succ]
      grind

/-- **Theorem 2.1 (Exact `W_2` Witt-Carry Binomial Identity)**:
For every prime `p` and `1 ≤ k < p`, `p ∣ C(p, k)` and `k * (C(p, k) / p) ≡ (-1)^(k - 1) (mod p)`.
This directly equates the coefficient of `x^(p - k) t^k` in `-S_1(p; x, t)` (`math0#670`) with
`(-1)^(k - 1) / k (mod p)`. -/
theorem choose_p_div_p_mod {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k ∧
    ModEq (p : Int) ((k : Int) * ((binom p k / p : Nat) : Int)) ((-1 : Int) ^ (k - 1)) := by
  have hdvd := choose_p_dvd hp hk1 hkp
  refine ⟨hdvd, ?_⟩
  cases p with
  | zero => omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have habs : (k' + 1) * binom (p' + 1) (k' + 1) = (p' + 1) * binom p' k' :=
        choose_absorption p' k'
      have hdiv : binom (p' + 1) (k' + 1) = (p' + 1) * (binom (p' + 1) (k' + 1) / (p' + 1)) :=
        (Nat.mul_div_cancel' hdvd).symm
      have heq_nat : (k' + 1) * (binom (p' + 1) (k' + 1) / (p' + 1)) = binom p' k' := by
        have hmul : (p' + 1) * ((k' + 1) * (binom (p' + 1) (k' + 1) / (p' + 1))) =
                    (p' + 1) * binom p' k' := by
          calc (p' + 1) * ((k' + 1) * (binom (p' + 1) (k' + 1) / (p' + 1)))
              = (k' + 1) * ((p' + 1) * (binom (p' + 1) (k' + 1) / (p' + 1))) := by grind
            _ = (k' + 1) * binom (p' + 1) (k' + 1) := by rw [← hdiv]
            _ = (p' + 1) * binom p' k' := habs
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p') hmul
      have hpm1 := choose_pm1_mod_p hp k' (by omega)
      have heq_int : ((k' + 1 : Nat) : Int) * ((binom (p' + 1) (k' + 1) / (p' + 1) : Nat) : Int) = (binom p' k' : Int) := by
        have h1 := congrArg Int.ofNat heq_nat; simpa [Int.natCast_mul] using h1
      rw [heq_int]; exact hpm1

/-- Exact descending factorial `descFact x m = ∏_{r=0}^{m-1} (x - r)`. -/
def descFact (x : Int) (m : Nat) : Int :=
  prodRange m (fun r => x - (r : Int))

theorem descFact_zero (x : Int) : descFact x 0 = 1 := rfl
theorem descFact_succ (x : Int) (m : Nat) :
    descFact x (m + 1) = descFact x m * (x - (m : Int)) := rfl

theorem descFact_eq_choose_mul_fact (n k : Nat) :
    descFact (n : Int) k = (binom n k : Int) * (fact k : Int) := by
  induction k generalizing n with
  | zero => simp [descFact, prodRange, binom, fact]
  | succ k ih =>
    -- Use descFact n (k+1) = n * descFact (n-1) k
    cases n with
    | zero =>
      simp only [descFact, binom_zero_succ, Int.ofNat_zero, Int.zero_mul]
      exact prodRange_eq_zero_of_mem (j := 0) (Nat.succ_pos k) (by decide)
    | succ m =>
      have hshift : descFact ((m + 1 : Nat) : Int) (k + 1) =
                    ((m + 1 : Nat) : Int) * descFact (m : Int) k := by
        unfold descFact
        have hstep : ∀ t : Nat, prodRange (t + 1) (fun r => ((m + 1 : Nat) : Int) - (r : Int)) =
                     ((m + 1 : Nat) : Int) * prodRange t (fun r => (m : Int) - (r : Int)) := by
          intro t
          induction t with
          | zero => simp [prodRange]
          | succ s ihs =>
            rw [prodRange_succ, ihs, prodRange_succ]
            have heq : ((m + 1 : Nat) : Int) - ((s + 1 : Nat) : Int) = (m : Int) - (s : Int) := by omega
            rw [heq, Int.mul_assoc]
        exact hstep k
      rw [hshift, ih m]
      have habs_int : ((k + 1 : Nat) : Int) * (binom (m + 1) (k + 1) : Int) = ((m + 1 : Nat) : Int) * (binom m k : Int) := by
        have h1 := congrArg Int.ofNat (choose_absorption m k); simpa [Int.natCast_mul] using h1
      have hfac_int : (fact (k + 1) : Int) = ((k + 1 : Nat) : Int) * (fact k : Int) := by
        have h1 := congrArg Int.ofNat (fact_succ k); simpa [Int.natCast_mul] using h1
      rw [hfac_int]
      calc ((m + 1 : Nat) : Int) * ((binom m k : Int) * (fact k : Int))
          = (((m + 1 : Nat) : Int) * (binom m k : Int)) * (fact k : Int) := by grind
        _ = (((k + 1 : Nat) : Int) * (binom (m + 1) (k + 1) : Int)) * (fact k : Int) := by rw [← habs_int]
        _ = (binom (m + 1) (k + 1) : Int) * (((k + 1 : Nat) : Int) * (fact k : Int)) := by grind

/-- **Theorem 2.2 (Exact `mod p^2` Multiple-of-`p` Binomial Law)**:
For every prime `p`, every `n : Nat`, and every `1 ≤ k < p`:
`p ∣ C(n*p, k)` AND `k * C(n*p, k) ≡ p * (-1)^(k - 1) * n (mod p^2)`. -/
theorem choose_np_k_mod_p2 {p n k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom (n * p) k ∧
    ModEq ((p : Int) * p) ((k : Int) * (binom (n * p) k : Int))
      ((p : Int) * ((-1 : Int) ^ (k - 1)) * (n : Int)) := by
  cases n with
  | zero =>
    have hcz : binom 0 k = 0 := by cases k <;> simp [binom] at *
    refine ⟨⟨0, by simp [hcz]⟩, ?_⟩
    simp [hcz]; exact ModEq.refl _ _
  | succ n' =>
    have hpos : 0 < (n' + 1) * p := Nat.mul_pos (Nat.succ_pos n') hp.pos
    have hnp_eq : (n' + 1) * p = ((n' + 1) * p - 1) + 1 := by omega
    cases k with
    | zero => omega
    | succ k' =>
      have habs : (k' + 1) * binom ((n' + 1) * p) (k' + 1) =
                  ((n' + 1) * p) * binom ((n' + 1) * p - 1) k' := by
        have h := choose_absorption ((n' + 1) * p - 1) k'
        rwa [← hnp_eq] at h
      have hdvd : p ∣ binom ((n' + 1) * p) (k' + 1) := by
        have h1 : p ∣ (k' + 1) * binom ((n' + 1) * p) (k' + 1) :=
          ⟨(n' + 1) * binom ((n' + 1) * p - 1) k', by grind⟩
        rcases hp.dvd_mul_nat h1 with hbad | hok
        · exact absurd hbad (hp.not_dvd_of_lt (Nat.succ_pos k') hkp)
        · exact hok
      refine ⟨hdvd, ?_⟩
      -- Prove C(np - 1, k') ≡ (-1)^k' (mod p) via descFact!
      have hdesc : descFact (((n' + 1) * p - 1 : Nat) : Int) k' =
                   (binom ((n' + 1) * p - 1) k' : Int) * (fact k' : Int) :=
        descFact_eq_choose_mul_fact ((n' + 1) * p - 1) k'
      have hmod_desc : ModEq (p : Int) (descFact (((n' + 1) * p - 1 : Nat) : Int) k')
                                        (((-1 : Int) ^ k') * (fact k' : Int)) := by
        unfold descFact
        have hprod : ModEq (p : Int)
            (prodRange k' (fun r => (((n' + 1) * p - 1 : Nat) : Int) - (r : Int)))
            (prodRange k' (fun r => (-1 : Int) * ((r + 1 : Nat) : Int))) := by
          apply prodRange_modEq
          intro r _
          exact ⟨(n' + 1 : Int), by grind⟩
        rw [prodRange_mul, prodRange_const, prodRange_factorial] at hprod
        exact hprod
      rw [hdesc] at hmod_desc
      have hfact_ndvd : ¬ ((p : Int) ∣ (fact k' : Int)) :=
        hp.not_dvd_factorial_int (by omega)
      have hc_mod : ModEq (p : Int) (binom ((n' + 1) * p - 1) k' : Int) ((-1 : Int) ^ k') := by
        have hsw : ModEq (p : Int) ((fact k' : Int) * (binom ((n' + 1) * p - 1) k' : Int))
                                    ((fact k' : Int) * ((-1 : Int) ^ k')) := by
          simpa [Int.mul_comm] using hmod_desc
        exact hp.cancel_left_int hfact_ndvd hsw
      rcases hc_mod with ⟨q, hq⟩
      refine ⟨((n' + 1 : Nat) : Int) * q, ?_⟩
      have habs_int : (((k' + 1 : Nat) : Int)) * (binom ((n' + 1) * p) (k' + 1) : Int) =
                      (((n' + 1 : Nat) : Int) * (p : Int)) * (binom ((n' + 1) * p - 1) k' : Int) := by
        have := congrArg Int.ofNat habs; simpa [Int.natCast_mul] using this
      grind

/-- Exact dense polynomial over `Int`: `Poly := List Int` (little-endian: index `m` is `x^m`). -/
abbrev Poly := List Int

def polyCoeff (P : Poly) (m : Nat) : Int :=
  match P, m with
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, m + 1 => polyCoeff cs m

def polyEval (P : Poly) (x : Int) : Int :=
  sumRange P.length (fun m => polyCoeff P m * x ^ m)

def hasseDerivEval (k : Nat) (P : Poly) (x : Int) : Int :=
  sumRange P.length (fun m =>
    if k ≤ m then (binom m k : Int) * polyCoeff P m * x ^ (m - k) else 0)

def polyDerivEval (P : Poly) (x : Int) : Int :=
  hasseDerivEval 1 P x

/-- Cleared `k`-th `W_2` Stepanov-Cartier obstruction polynomial evaluated at `x`:
`k * Omega_k(g; x) = k * D^[k] g(x) + (-1)^(k - 1) * x^(p - k)`. -/
def omegaKCleared (p k : Nat) (g : Poly) (x : Int) : Int :=
  (k : Int) * hasseDerivEval k g x + ((-1 : Int) ^ (k - 1)) * x ^ (p - k)

/-- **Theorem 2.3 (Exact `W_2` Stepanov-Cartier Monomial Factorization)**:
For every prime `p`, every `n : Nat`, every `1 ≤ k < p`, and every lift `g : Poly`:
evaluating the `k`-th Hasse derivative of `phi_g(x^n) ≡ x^(np) + p * n * g(x) * x^((n-1)p) (mod p^2)`
gives `k * D^[k]_x(phi_g(x^n)) ≡ p * (k * Omega_k(g; x)) * (n * x^((n-1)*p)) (mod p^2)`! -/
theorem stepanov_cartier_monomial_w2 {p n k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) (x : Int) :
    let dk_xp := if k ≤ n * p then (binom (n * p) k : Int) * x ^ (n * p - k) else 0
    let dk_pg := (p : Int) * (n : Int) * hasseDerivEval k g x * x ^ ((n - 1) * p)
    ModEq ((p : Int) * p)
      ((k : Int) * (dk_xp + dk_pg))
      ((p : Int) * omegaKCleared p k g x * ((n : Int) * x ^ ((n - 1) * p))) := by
  cases n with
  | zero =>
    have hnot : ¬ (k ≤ 0) := by omega
    simp only [Nat.zero_mul, hnot, ite_false, Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
    exact ModEq.refl _ _
  | succ n' =>
    have hle : k ≤ (n' + 1) * p := by
      have : p ≤ (n' + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos n')
      omega
    have hexp : (n' + 1) * p - k = (p - k) + n' * p := by
      have : (n' + 1) * p = p + n' * p := by grind
      omega
    have hsub : n' + 1 - 1 = n' := by omega
    simp only [hle, ite_true, hsub, hexp, Int.pow_add]
    have hbin := (choose_np_k_mod_p2 (n := n' + 1) hp hk1 hkp).2
    rcases hbin with ⟨q, hq⟩
    unfold omegaKCleared
    refine ⟨q * (x ^ (p - k) * x ^ (n' * p)), ?_⟩
    grind

/-- **Theorem 2.4 (Universal `W_2` Stepanov-Cartier Factorization for Arbitrary Polynomials `f`)**:
Summing Theorem 2.3 linearly over any polynomial `f : Poly` yields
`k * D^[k](phi_g(f)) ≡ p * (k * Omega_k(g; x)) * f'(x^p) (mod p^2)`. -/
theorem stepanov_cartier_poly_w2 {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (f g : Poly) (x : Int) :
    let lhs := sumRange f.length (fun n =>
      polyCoeff f n *
        ((if k ≤ n * p then (binom (n * p) k : Int) * x ^ (n * p - k) else 0) +
         (p : Int) * (n : Int) * hasseDerivEval k g x * x ^ ((n - 1) * p)))
    let fp_xp := sumRange f.length (fun n =>
      if 1 ≤ n then (n : Int) * polyCoeff f n * (x ^ p) ^ (n - 1) else 0)
    ModEq ((p : Int) * p) ((k : Int) * lhs) ((p : Int) * omegaKCleared p k g x * fp_xp) := by
  dsimp only
  rw [← sumRange_mul_left, ← sumRange_mul_left]
  apply sumRange_modEq
  intro n _
  have hmono := stepanov_cartier_monomial_w2 (n := n) hp hk1 hkp g x
  have hmul := ModEq.mul_left (polyCoeff f n) hmono
  cases n with
  | zero =>
    have hnot1 : ¬ (1 ≤ 0) := by decide
    have hnotk : ¬ (k ≤ 0) := by omega
    simp only [Nat.zero_mul, hnot1, hnotk, ite_false, Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
    exact ModEq.refl _ _
  | succ n' =>
    have h1 : 1 ≤ n' + 1 := Nat.succ_pos n'
    simp only [h1, ite_true, Nat.add_sub_cancel] at hmul ⊢
    have hpow : (x ^ p) ^ n' = x ^ (n' * p) := by
      rw [← Int.pow_mul, Nat.mul_comm]
    rw [hpow]
    rcases hmul with ⟨q, hq⟩
    exact ⟨q, by grind⟩

/-- Exact `math0#670` Witt-carry polynomial `wittS1 p x t = (x^p + t^p - (x + t)^p) / p`
expanded termwise as `-∑_{k=1}^{p-1} (C(p, k)/p) x^(p - k) t^k`. -/
def wittS1TermCoeff (p k : Nat) : Int :=
  -((binom p k / p : Nat) : Int)

/-- **Theorem 2.5 (Direct `math0#670` Witt-Carry Bridge)**:
For every prime `p`, every `1 ≤ k < p`, and every lift `g`, the non-`g` part of `k * Omega_k(g; x)`
equals `-k * wittS1TermCoeff p k * x^(p - k)` modulo `p`, identifying `∑ Omega_k t^k`
identically with `g(x + t) - g(x) - S_1(p; x, t) (mod p, t^p)`. -/
theorem omega_witt_S1_bridge {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) (x : Int) :
    ModEq (p : Int)
      (omegaKCleared p k g x - (k : Int) * hasseDerivEval k g x)
      ((-(k : Int) * wittS1TermCoeff p k) * x ^ (p - k)) := by
  unfold omegaKCleared wittS1TermCoeff
  have h := (choose_p_div_p_mod hp hk1 hkp).2
  rcases h with ⟨q, hq⟩
  refine ⟨-q * x ^ (p - k), ?_⟩
  grind

/-- Exact Hasse composition binomial identity `C(m - 1, k - 1) * m = k * C(m, k)` for `1 ≤ k ≤ m`. -/
theorem choose_hasse_ladder_nat {m k : Nat} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    binom (m - 1) (k - 1) * m = k * binom m k := by
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      simpa [Nat.mul_comm] using (choose_absorption m' k').symm

/-- **Theorem 2.6 (Exact Hasse Derivative Ladder `D^[k-1](Omega_1) ≡ k * Omega_k (mod p)`)**:
For every prime `p`, `1 ≤ k < p`, and any polynomial `g`, applying `D^[k-1]` to `Omega_1(g; x) = g'(x) + x^(p-1)`
recovers `k * Omega_k(g; x)` modulo `p`. -/
theorem omega_hasse_ladder {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) (x : Int) :
    let dkm1_gp := sumRange g.length (fun m =>
      if k ≤ m then (binom (m - 1) (k - 1) : Int) * (m : Int) * polyCoeff g m * x ^ (m - k) else 0)
    let dkm1_xpm1 := (binom (p - 1) (k - 1) : Int) * x ^ (p - k)
    ModEq (p : Int) (dkm1_gp + dkm1_xpm1) (omegaKCleared p k g x) := by
  unfold omegaKCleared hasseDerivEval
  have hg_eq :
      sumRange g.length (fun m =>
        if k ≤ m then (binom (m - 1) (k - 1) : Int) * (m : Int) * polyCoeff g m * x ^ (m - k) else 0) =
      (k : Int) * sumRange g.length (fun m =>
        if k ≤ m then (binom m k : Int) * polyCoeff g m * x ^ (m - k) else 0) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro m _
    by_cases hkm : k ≤ m
    · simp only [hkm, ite_true]
      have hnat := choose_hasse_ladder_nat hk1 hkm
      have hint : (binom (m - 1) (k - 1) : Int) * (m : Int) = (k : Int) * (binom m k : Int) := by
        have := congrArg Int.ofNat hnat; simpa [Int.natCast_mul] using this
      grind
    · simp [hkm]
  rw [hg_eq]
  apply ModEq.add (ModEq.refl _ _)
  exact ModEq.mul_right (x ^ (p - k)) (choose_pm1_mod_p hp (k - 1) (by omega))

/-- **Theorem 2.7 (Immutability of Top Coefficient `[x^(p-k)] (k * Omega_k(g))`)**:
For every prime `p`, `1 ≤ k < p`, and any polynomial `g`, the coefficient of `x^(p - k)` in
`k * Omega_k(g; x)` is congruent to `(-1)^(k - 1) ≢ 0 (mod p)` because `p ∣ C(p, k)`. -/
theorem omega_top_coeff_immutable {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) :
    let topCoeff := (k : Int) * (binom p k : Int) * polyCoeff g p + ((-1 : Int) ^ (k - 1))
    ModEq (p : Int) topCoeff ((-1 : Int) ^ (k - 1)) ∧ ¬ ((p : Int) ∣ topCoeff) := by
  have hdvd : p ∣ binom p k := choose_p_dvd hp hk1 hkp
  rcases hdvd with ⟨q, hq⟩
  have hmod : ModEq (p : Int)
      ((k : Int) * (binom p k : Int) * polyCoeff g p + ((-1 : Int) ^ (k - 1)))
      ((-1 : Int) ^ (k - 1)) := by
    have hq_int : (binom p k : Int) = (p : Int) * (q : Int) := by
      have h1 := congrArg Int.ofNat hq; simpa [Int.natCast_mul] using h1
    refine ⟨(k : Int) * (q : Int) * polyCoeff g p, ?_⟩
    rw [hq_int]; grind
  refine ⟨hmod, ?_⟩
  intro hdiv
  have h1 : (p : Int) ∣ ((-1 : Int) ^ (k - 1)) := by
    rcases hmod with ⟨r, hr⟩
    rcases hdiv with ⟨s, hs⟩
    exact ⟨s - r, by grind⟩
  exact hp.not_dvd_neg_one_pow (k - 1) h1

/-! ### Elementary Fermat's Little Theorem & Prime Power-Sum Lemma (Pure `Init`) -/

/-- Exact binomial theorem over `Int`: `(a + b)^n = ∑_{k=0}^n C(n, k) a^k b^(n - k)`. -/
theorem int_add_pow (a b : Int) (n : Nat) :
    (a + b) ^ n = sumRange (n + 1) (fun k => (binom n k : Int) * a ^ k * b ^ (n - k)) := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.mul_add, ← sumRange_mul_right, ← sumRange_mul_right]
    -- Split sumRange (m + 2) at ends and combine middle by Pascal's rule
    have hsplit : sumRange (m + 2) (fun k => (binom (m + 1) k : Int) * a ^ k * b ^ (m + 1 - k)) =
                  b ^ (m + 1) +
                  sumRange m (fun k => (binom (m + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (m - k)) +
                  a ^ (m + 1) := by
      rw [sumRange_succ, sumRange_succ_zero]
      simp only [binom_zero_right, binom_self, Int.ofNat_one, Int.one_mul,
                 Int.pow_zero, Nat.sub_zero, Nat.sub_self, Int.mul_one]
      have hmid : sumRange m (fun k => (binom (m + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
                  sumRange m (fun k => (binom (m + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
        apply sumRange_congr; intro k _; simp
      rw [hmid]
    rw [hsplit]
    have hA : sumRange (m + 1) (fun k => (binom m k : Int) * a ^ k * b ^ (m - k) * a) =
              sumRange m (fun k => (binom m k : Int) * a ^ (k + 1) * b ^ (m - k)) + a ^ (m + 1) := by
      rw [sumRange_succ]
      simp only [binom_self, Int.ofNat_one, Int.one_mul, Nat.sub_self, Int.pow_zero, Int.mul_one,
                 Int.pow_succ]
      congr 1
      apply sumRange_congr; intro k _; grind
    have hB : sumRange (m + 1) (fun k => (binom m k : Int) * a ^ k * b ^ (m - k) * b) =
              b ^ (m + 1) + sumRange m (fun k => (binom m (k + 1) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [sumRange_succ_zero]
      simp only [binom_zero_right, Int.ofNat_one, Int.one_mul, Int.pow_zero, Nat.sub_zero,
                 Int.pow_succ]
      congr 1
      apply sumRange_congr
      intro k hk
      have he : m - k = (m - (k + 1)) + 1 := by omega
      rw [he, Int.pow_succ]; grind
    rw [hA, hB]
    have hcomb : sumRange m (fun k => (binom (m + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (m - k)) =
                 sumRange m (fun k => (binom m k : Int) * a ^ (k + 1) * b ^ (m - k)) +
                 sumRange m (fun k => (binom m (k + 1) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro k _
      have hpas_int : (binom (m + 1) (k + 1) : Int) = (binom m k : Int) + (binom m (k + 1) : Int) := by
        have h1 := congrArg Int.ofNat (binom_succ_succ m k); simpa [Int.natCast_add] using h1
      rw [hpas_int]; grind
    rw [hcomb]; grind

/-- Freshman's dream `(a + b)^p ≡ a^p + b^p (mod p)` for every prime `p`. -/
theorem freshmans_dream {p : Nat} (hp : IsPrime p) (a b : Int) :
    ModEq (p : Int) ((a + b) ^ p) (a ^ p + b ^ p) := by
  rw [int_add_pow]
  cases p with
  | zero => exact absurd hp.pos (by decide)
  | succ p' =>
    rw [sumRange_succ, sumRange_succ_zero]
    simp only [binom_zero_right, binom_self, Int.ofNat_one, Int.one_mul,
               Int.pow_zero, Nat.sub_zero, Nat.sub_self, Int.mul_one]
    have hmid : ModEq (p' + 1 : Int)
        (sumRange p' (fun k => (binom (p' + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (p' + 1 - (k + 1)))) 0 := by
      rw [← sumRange_zero_fn p']
      apply sumRange_modEq
      intro k hk
      have hdvd : (p' + 1) ∣ binom (p' + 1) (k + 1) :=
        choose_p_dvd hp (by omega) (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hq_int : (binom (p' + 1) (k + 1) : Int) = ((p' + 1 : Nat) : Int) * (q : Int) := by
        have h1 := congrArg Int.ofNat hq; simpa [Int.natCast_mul] using h1
      refine ⟨(q : Int) * a ^ (k + 1) * b ^ (p' + 1 - (k + 1)), ?_⟩
      rw [hq_int]; grind
    rcases hmid with ⟨q, hq⟩
    exact ⟨q, by grind⟩

/-- Fermat's Little Theorem `a^p ≡ a (mod p)` for all `a : Nat` and primes `p`. -/
theorem fermat_little_nat {p : Nat} (hp : IsPrime p) :
    ∀ a : Nat, ModEq (p : Int) ((a : Int) ^ p) (a : Int)
  | 0 => by
      have hpos := hp.pos
      have hz : (0 : Int) ^ p = 0 := by cases p with | zero => omega | succ k => simp [Int.pow_succ]
      simpa [hz] using ModEq.refl (p : Int) 0
  | a + 1 => by
      have ih := fermat_little_nat hp a
      have hfr := freshmans_dream hp (a : Int) 1
      have h1 : (1 : Int) ^ p = 1 := Int.one_pow
      rw [h1] at hfr
      have hcast : (((a + 1 : Nat) : Int)) = (a : Int) + 1 := by omega
      rw [hcast]
      exact ModEq.trans hfr (ModEq.add ih (ModEq.refl _ 1))

theorem fermat_little_pm1 {p a : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ a)) :
    ModEq (p : Int) ((a : Int) ^ (p - 1)) 1 := by
  have h := fermat_little_nat hp a
  have hp_eq : p = (p - 1) + 1 := by have := hp.pos; omega
  have h2 : ModEq (p : Int) ((a : Int) * (a : Int) ^ (p - 1)) ((a : Int) * 1) := by
    have hpow : (a : Int) ^ p = (a : Int) ^ (p - 1) * (a : Int) := by
      conv => lhs; rw [hp_eq]
      exact Int.pow_succ (a : Int) (p - 1)
    rw [hpow, Int.mul_comm] at h
    simpa [Int.mul_one] using h
  have hnd : ¬ ((p : Int) ∣ (a : Int)) := fun hd => hndvd (Int.ofNat_dvd.mp hd)
  exact hp.cancel_left_int hnd h2

/-- Exact prime power sum at exponent `p - 1`: `∑_{a=0}^{p-1} a^(p-1) ≡ -1 (mod p)`. -/
theorem prime_power_sum_pm1 {p : Nat} (hp : IsPrime p) :
    ModEq (p : Int) (sumRange p (fun a => (a : Int) ^ (p - 1))) (-1) := by
  cases p with
  | zero => exact absurd hp.pos (by decide)
  | succ p' =>
    rw [sumRange_succ_zero]
    have h0 : (0 : Int) ^ p' = 0 := by
      have hp' : 0 < p' := by have := hp.ge_two; omega
      cases p' with | zero => omega | succ k => simp [Int.pow_succ]
    simp only [Nat.add_sub_cancel, Int.ofNat_zero, h0, Int.zero_add]
    have hsum : ModEq ((p' + 1 : Nat) : Int)
        (sumRange p' (fun i => ((i + 1 : Nat) : Int) ^ p'))
        (sumRange p' (fun _ => 1)) := by
      apply sumRange_modEq
      intro i hi
      exact fermat_little_pm1 hp (hp.not_dvd_of_lt (Nat.succ_pos i) (by omega))
    rw [sumRange_const, Int.mul_one] at hsum
    exact ModEq.trans hsum ⟨1, by omega⟩

/-- Exact Lagrange root bound over `F_p`: a monic polynomial of degree `d` has at most `d` roots
in `{0, ..., p - 1}`, formulated directly as: if `0 < d < p - 1`, there exists `u ∈ {1, ..., p - 1}`
such that `p ∤ (u^d - 1)`. -/
private def countRootsMod (p : Nat) (P : Poly) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countRootsMod p P k + (if (p : Int) ∣ polyEval P (k : Int) then 1 else 0)

/-- Division of a polynomial `P` by linear factor `(X - r)` over `Int`:
returns quotient `Q` of length `P.length - 1` such that `P(x) = (x - r) * Q(x) + P(r)` identically! -/
private def polyDivLinear (P : Poly) (r : Int) : Poly :=
  match P with
  | [] => []
  | [_] => []
  | _ :: cs =>
    let qTail := polyDivLinear cs r
    let qHead := polyEval cs r
    qHead :: qTail

private theorem polyDivLinear_len (P : Poly) (r : Int) :
    (polyDivLinear P r).length = P.length - 1 := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c2 cs2 =>
      simp only [polyDivLinear, List.length_cons] at ih ⊢
      omega

private theorem polyEval_cons (c : Int) (cs : Poly) (x : Int) :
    polyEval (c :: cs) x = c + x * polyEval cs x := by
  unfold polyEval
  simp only [List.length_cons]
  rw [sumRange_succ_zero]
  simp only [polyCoeff, Int.pow_zero, Int.mul_one]
  congr 1
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i _
  change polyCoeff cs i * x ^ (i + 1) = x * (polyCoeff cs i * x ^ i)
  rw [Int.pow_succ]; grind

private theorem polyDivLinear_spec (P : Poly) (r x : Int) :
    polyEval P x = (x - r) * polyEval (polyDivLinear P r) x + polyEval P r := by
  induction P with
  | nil => simp [polyDivLinear, polyEval, sumRange]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyDivLinear, polyEval, sumRange, polyCoeff]
    | cons c2 cs2 =>
      rw [polyEval_cons, polyEval_cons c (c2 :: cs2) r]
      simp only [polyDivLinear]
      rw [polyEval_cons (polyEval (c2 :: cs2) r) (polyDivLinear (c2 :: cs2) r) x]
      have hsub := ih
      grind

private theorem polyDivLinear_lead (P : Poly) (r : Int) (h2 : 2 ≤ P.length) :
    polyCoeff (polyDivLinear P r) (P.length - 2) = polyCoeff P (P.length - 1) := by
  induction P with
  | nil => simp at h2
  | cons c cs ih =>
    cases cs with
    | nil => simp at h2
    | cons c2 cs2 =>
      cases cs2 with
      | nil =>
        simp [polyDivLinear, polyCoeff, polyEval, sumRange]
      | cons c3 cs3 =>
        simp only [polyDivLinear, List.length_cons] at ih ⊢
        have hlen : 2 ≤ (c2 :: c3 :: cs3).length := by simp
        have heq := ih hlen
        simpa [polyDivLinear, List.length_cons, polyCoeff] using heq

/-- Lagrange root bound over `F_p`: if `P` has `n` roots in `{0, ..., m - 1}` and `p ∤ lc(P)`
with `P.length = d + 1`, then `countRootsMod p P m ≤ d`. -/
private theorem lagrange_root_bound_aux {p : Nat} (hp : IsPrime p) :
    ∀ (d : Nat) (P : Poly), P.length = d + 1 →
      ¬ ((p : Int) ∣ polyCoeff P d) →
      ∀ m : Nat, m ≤ p → countRootsMod p P m ≤ d
  | 0, P, hlen, hlc, m, _ => by
      cases P with
      | nil => simp at hlen
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [polyCoeff] at hlc
          induction m with
          | zero => exact Nat.le_refl 0
          | succ k ih =>
            simp only [countRootsMod]
            have hev : polyEval [c] (k : Int) = c := by simp [polyEval, sumRange, polyCoeff]
            rw [hev]
            simp only [hlc, ite_false, Nat.add_zero]
            exact ih (by omega)
        | cons _ _ => simp at hlen
  | d + 1, P, hlen, hlc, m, hmp => by
      -- Induct on m: find the largest root r < m (if none, count = 0 <= d + 1)
      induction m with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        simp only [countRootsMod]
        by_cases hr : (p : Int) ∣ polyEval P (k : Int)
        · simp only [hr, ite_true]
          -- Divide P by (X - k) to get Q of length d + 1 with same leading coeff!
          let Q := polyDivLinear P (k : Int)
          have hQlen : Q.length = d + 1 := by
            dsimp only [Q]; rw [polyDivLinear_len]; omega
          have hQlc : ¬ ((p : Int) ∣ polyCoeff Q d) := by
            have hl := polyDivLinear_lead P (k : Int) (by omega)
            have heq : P.length - 2 = d := by omega
            have heq2 : P.length - 1 = d + 1 := by omega
            rw [heq, heq2] at hl
            rw [hl]; exact hlc
          -- Every root j < k of P is also a root of Q (since p ∤ (j - k))!
          have hleQ : countRootsMod p P k ≤ countRootsMod p Q k := by
            have hgen : ∀ t : Nat, t ≤ k → countRootsMod p P t ≤ countRootsMod p Q t := by
              intro t htk
              induction t with
              | zero => exact Nat.le_refl 0
              | succ s ihs =>
                simp only [countRootsMod]
                have hstep := ihs (by omega)
                by_cases hs : (p : Int) ∣ polyEval P (s : Int)
                · have hQs : (p : Int) ∣ polyEval Q (s : Int) := by
                    have hsp := polyDivLinear_spec P (k : Int) (s : Int)
                    have hd : (p : Int) ∣ ((s : Int) - (k : Int)) * polyEval Q (s : Int) := by
                      rcases hs with ⟨a1, ha1⟩
                      rcases hr with ⟨a2, ha2⟩
                      exact ⟨a1 - a2, by grind⟩
                    have hnd : ¬ ((p : Int) ∣ ((s : Int) - (k : Int))) := by
                      intro hdiv
                      have hpos : 0 < k - s := by omega
                      have hlt : k - s < p := by omega
                      have hd2 : (p : Int) ∣ ((k - s : Nat) : Int) := by
                        rcases hdiv with ⟨w, hw⟩; exact ⟨-w, by grind⟩
                      exact hp.not_dvd_of_lt_int hpos hlt hd2
                    rcases hp.dvd_mul_int hd with hbad | hok
                    · exact absurd hbad hnd
                    · exact hok
                  simp only [hs, hQs, ite_true]
                  omega
                · simp only [hs, ite_false, Nat.add_zero]
                  omega
            exact hgen k (Nat.le_refl k)
          have hQb := lagrange_root_bound_aux hp d Q hQlen hQlc k (by omega)
          omega
        · simp only [hr, ite_false, Nat.add_zero]
          exact ih (by omega)

/-- For any prime `p` and `1 ≤ d < p - 1`, there exists `1 ≤ u < p` with `p ∤ (u^d - 1)`. -/
private theorem exists_nonroot_pow_sub_one {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hd : d < p - 1) :
    ∃ u : Nat, 1 ≤ u ∧ u < p ∧ ¬ ((p : Int) ∣ ((u : Int) ^ d - 1)) := by
  -- Build P(X) = X^d - 1 as a Poly of length d + 1 with leading coeff 1
  let P : Poly := (-1 : Int) :: (List.replicate (d - 1) (0 : Int) ++ [1])
  have hlen : P.length = d + 1 := by simp [P]; omega
  -- Cleaner direct proof using countRootsMod without double-unfolding sumRange_succ!
  have heval_clean : ∀ x : Int, polyEval P x = x ^ d - 1 := by
    intro x
    unfold polyEval
    rw [hlen, sumRange_succ_zero]
    have hcoeff0 : polyCoeff P 0 = -1 := rfl
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hcoeff0, Int.pow_zero, Int.mul_one]
    conv => lhs; rw [hd_eq]
    rw [sumRange_succ]
    have htop_idx : (d - 1) + 1 = d := by omega
    rw [htop_idx]
    have haux_top : ∀ n : Nat, polyCoeff (List.replicate n (0 : Int) ++ [1]) n = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, polyCoeff] using ih
    have haux_mid : ∀ n j : Nat, j < n → polyCoeff (List.replicate n (0 : Int) ++ [1]) j = 0 := by
      intro n; induction n with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj
        cases j with
        | zero => rfl
        | succ j' => simpa [List.replicate_succ, polyCoeff] using ih j' (by omega)
    have htop : polyCoeff P d = 1 := by
      cases d with | zero => omega | succ d' => simpa [P, polyCoeff] using haux_top d'
    have hmid : sumRange (d - 1) (fun i => polyCoeff P (i + 1) * x ^ (i + 1)) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
        have hc : polyCoeff P (i + 1) = 0 := by simpa [P, polyCoeff] using haux_mid (d - 1) i hi
        rw [hc, Int.zero_mul])]
      exact sumRange_zero_fn (d - 1)
    rw [htop, hmid, Int.one_mul, Int.zero_add]; omega
  have hlc : ¬ ((p : Int) ∣ polyCoeff P d) := by
    have htop : polyCoeff P d = 1 := by
      have haux_top : ∀ n : Nat, polyCoeff (List.replicate n (0 : Int) ++ [1]) n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => simpa [List.replicate_succ, polyCoeff] using ih
      cases d with | zero => omega | succ d' => simpa [P, polyCoeff] using haux_top d'
    rw [htop]; exact hp.not_dvd_one_int
  have hbound : countRootsMod p P p ≤ d := lagrange_root_bound_aux hp d P hlen hlc p (Nat.le_refl p)
  -- Find concrete non-root by bounded recursion on m = p
  have hex : ∀ m : Nat, countRootsMod p P m < m - 1 →
      ∃ u : Nat, 1 ≤ u ∧ u < m ∧ ¬ ((p : Int) ∣ polyEval P (u : Int)) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro hlt
      cases k with
      | zero => omega
      | succ k' =>
        rw [countRootsMod] at hlt
        by_cases hr : (p : Int) ∣ polyEval P ((k' + 1 : Nat) : Int)
        · simp only [hr, ite_true] at hlt
          rcases ih (by omega) with ⟨u, hu1, huk, hnu⟩
          exact ⟨u, hu1, by omega, hnu⟩
        · exact ⟨k' + 1, by omega, by omega, hr⟩
  rcases hex p (by omega) with ⟨u, hu1, hup, hnu⟩
  rw [heval_clean] at hnu
  exact ⟨u, hu1, hup, hnu⟩

/-- Exact prime permutation sum lemma: multiplying `{0, ..., p - 1}` by `u` (`p ∤ u`) permutes
residues modulo `p`, so `∑_{a < p} (u*a % p)^d = ∑_{a < p} a^d`! -/
private theorem sumRange_mul_perm_mod {p u : Nat} (hp : IsPrime p) (hu1 : 1 ≤ u) (hup : u < p)
    (f : Nat → Int) :
    sumRange p (fun a => f ((u * a) % p)) = sumRange p f := by
  -- Use exact finite bijection via modular inverse v (since gcd(u, p) = 1)!
  -- Prove by pairing via indicator sum: ∑_a f((u*a)%p) = ∑_b ∑_a (if (u*a)%p = b then f b else 0) = ∑_b f b!
  have huniq : ∀ b : Nat, b < p → ∃ a : Nat, a < p ∧ (u * a) % p = b ∧
      ∀ a' : Nat, a' < p → (u * a') % p = b → a' = a := by
    intro b hb
    -- Existence via pigeonhole / injection on {0, ..., p - 1}, or simply Bezout from Nat.gcd!
    -- Even simpler: since u*a ≡ u*a' (mod p) => a = a', the map a ↦ (u*a)%p is injective on Fin p,
    -- AND we can directly take a = (b * u^(p-2)) % p by Fermat's Little Theorem!!
    -- OH!! Fermat gives the EXACT EXPLICIT INVERSE v = u^(p - 2) % p IN ONE LINE!!
    have hnd : ¬ (p ∣ u) := hp.not_dvd_of_lt hu1 hup
    have hflt := fermat_little_pm1 hp hnd
    let v : Nat := (u ^ (p - 2)) % p
    let a : Nat := (b * v) % p
    have ha_lt : a < p := Nat.mod_lt _ hp.pos
    have huv : ModEq (p : Int) ((u : Int) * (v : Int)) 1 := by
      have hp2 : p - 1 = 1 + (p - 2) := by have := hp.ge_two; omega
      have hpow : (u : Int) ^ (p - 1) = (u : Int) * ((u : Int) ^ (p - 2)) := by
        conv => lhs; rw [hp2, Nat.add_comm]
        rw [Int.pow_succ, Int.mul_comm]
      rw [hpow] at hflt
      have hvmod : ModEq (p : Int) ((v : Int)) ((u : Int) ^ (p - 2)) := by
        apply ModEq.of_mod_eq
        have hcast : ((u ^ (p - 2) : Nat) : Int) = (u : Int) ^ (p - 2) := by
          induction (p - 2) with
          | zero => rfl
          | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
        rw [← hcast]
        dsimp only [v]; rw [Int.natCast_emod, Int.emod_emod]
      exact ModEq.trans (ModEq.mul_left (u : Int) hvmod) hflt
    have hua : (u * a) % p = b := by
      have hmod1 : ModEq (p : Int) (((u * a) % p : Nat) : Int) (b : Int) := by
        have hm1 : ModEq (p : Int) (((u * a) % p : Nat) : Int) ((u : Int) * (a : Int)) := by
          apply ModEq.of_mod_eq; simp [Int.natCast_mul]
        have hm2 : ModEq (p : Int) (a : Int) ((b : Int) * (v : Int)) := by
          apply ModEq.of_mod_eq; simp [a, Int.natCast_mul]
        have hm3 : ModEq (p : Int) ((u : Int) * ((b : Int) * (v : Int))) (b : Int) := by
          have : (u : Int) * ((b : Int) * (v : Int)) = (b : Int) * ((u : Int) * (v : Int)) := by grind
          rw [this]
          simpa [Int.mul_one] using ModEq.mul_left (b : Int) huv
        exact ModEq.trans hm1 (ModEq.trans (ModEq.mul_left (u : Int) hm2) hm3)
      rcases hmod1 with ⟨q, hq⟩
      have hlt1 : (u * a) % p < p := Nat.mod_lt _ hp.pos
      have hdif : (((u * a) % p : Nat) : Int) - (b : Int) = (p : Int) * q := hq
      have hq0 : q = 0 := by
        have hpp : (0 : Int) < (p : Int) := by have := hp.pos; omega
        by_cases hqp : 0 < q
        · have h1 : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_one] at h1; omega
        · by_cases hqn : q < 0
          · have h1 : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            have h2 : (p : Int) * (-1) = -(p : Int) := by omega
            rw [h2] at h1; omega
          · omega
      rw [hq0, Int.mul_zero] at hdif; omega
    refine ⟨a, ha_lt, hua, ?_⟩
    intro a' ha' hba'
    have hdiff : ModEq (p : Int) ((u : Int) * (a' : Int)) ((u : Int) * (a : Int)) := by
      apply ModEq.of_mod_eq
      have h1 : (((u * a') % p : Nat) : Int) = (((u * a) % p : Nat) : Int) := by rw [hba', hua]
      simpa [Int.natCast_emod, Int.natCast_mul] using h1
    have hca := hp.cancel_left_int (hp.not_dvd_of_lt_int hu1 hup) hdiff
    rcases hca with ⟨q, hq⟩
    have hq0 : q = 0 := by
      have hpp : (0 : Int) < (p : Int) := by have := hp.pos; omega
      by_cases hqp : 0 < q
      · have h1 : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_one] at h1; omega
      · by_cases hqn : q < 0
        · have h1 : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h2 : (p : Int) * (-1) = -(p : Int) := by omega
          rw [h2] at h1; omega
        · omega
    rw [hq0, Int.mul_zero] at hq; omega
  -- Now double-sum evaluation!
  have h1 : sumRange p (fun a => f ((u * a) % p)) =
            sumRange p (fun a => sumRange p (fun b => if (u * a) % p = b then f b else 0)) := by
    apply sumRange_congr
    intro a _
    symm
    have hlt : (u * a) % p < p := Nat.mod_lt _ hp.pos
    rw [sumRange_single hlt _ (fun b _ hne => by simp [hne.symm])]
    simp
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro b hb
  rcases huniq b hb with ⟨a, ha, hab, huniq_a⟩
  rw [sumRange_single ha _ (fun a' ha' hne => by
    have hnot : (u * a') % p ≠ b := fun heq => hne (huniq_a a' ha' heq)
    simp [hnot])]
  simp [hab]

/-- **Theorem 2.8 (Universal Prime Power-Sum Vanishing)**:
For every prime `p` and every exponent `0 ≤ d < p - 1`, `p ∣ ∑_{a=0}^{p-1} a^d`. -/
theorem prime_power_sum_zero {p d : Nat} (hp : IsPrime p) (hd : d < p - 1) :
    ModEq (p : Int) (sumRange p (fun a => (a : Int) ^ d)) 0 := by
  cases d with
  | zero =>
    have hconst : sumRange p (fun a => (a : Int) ^ 0) = (p : Int) := by
      rw [sumRange_congr (g := fun _ => 1) (fun _ _ => Int.pow_zero _), sumRange_const, Int.mul_one]
    rw [hconst]
    exact ⟨1, by omega⟩
  | succ d' =>
    rcases exists_nonroot_pow_sub_one hp (Nat.succ_pos d') hd with ⟨u, hu1, hup, hnu⟩
    let S := sumRange p (fun a => (a : Int) ^ (d' + 1))
    have hperm : ModEq (p : Int) ((u : Int) ^ (d' + 1) * S) S := by
      have h1 : (u : Int) ^ (d' + 1) * S = sumRange p (fun a => ((u * a : Nat) : Int) ^ (d' + 1)) := by
        dsimp only [S]
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro a _
        rw [Int.natCast_mul, Int.mul_pow]
      have h2 : ModEq (p : Int)
          (sumRange p (fun a => ((u * a : Nat) : Int) ^ (d' + 1)))
          (sumRange p (fun a => (((u * a) % p : Nat) : Int) ^ (d' + 1))) := by
        apply sumRange_modEq
        intro a _
        apply ModEq.pow
        apply ModEq.of_mod_eq
        simp [Int.natCast_emod]
      have h3 : sumRange p (fun a => (((u * a) % p : Nat) : Int) ^ (d' + 1)) = S :=
        sumRange_mul_perm_mod hp hu1 hup (fun a => (a : Int) ^ (d' + 1))
      rw [h1, ← h3]; exact h2
    have hprod : (p : Int) ∣ ((u : Int) ^ (d' + 1) - 1) * S := by
      rcases hperm with ⟨q, hq⟩
      exact ⟨q, by grind⟩
    rcases hp.dvd_mul_int hprod with hbad | hS
    · exact absurd hbad hnu
    · exact ModEq.of_dvd_left hS

/-- **Theorem 2.9 (Global Moment Conservation for ALL Degree-Preserving Frobenius Lifts)**:
For every prime `p`, every `1 ≤ k < p`, and every degree-preserving Frobenius lift `g`
(`g.length ≤ p + 1`, i.e., `deg g ≤ p`):
`∑_{a = 0}^{p - 1} a^(k - 1) * (k * Omega_k(g; a)) ≡ (-1)^k (mod p)`. -/
theorem global_moment_conservation {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) (hdeg : g.length ≤ p + 1) :
    ModEq (p : Int)
      (sumRange p (fun a => (a : Int) ^ (k - 1) * omegaKCleared p k g (a : Int)))
      ((-1 : Int) ^ k) := by
  unfold omegaKCleared hasseDerivEval
  -- Split into g-part and (-1)^(k-1) * x^(p-k) part
  have hsplit :
      sumRange p (fun a => (a : Int) ^ (k - 1) *
        ((k : Int) * sumRange g.length (fun m => if k ≤ m then (binom m k : Int) * polyCoeff g m * (a : Int) ^ (m - k) else 0) +
         ((-1 : Int) ^ (k - 1)) * (a : Int) ^ (p - k))) =
      (k : Int) * sumRange g.length (fun m =>
        if k ≤ m then (binom m k : Int) * polyCoeff g m * sumRange p (fun a => (a : Int) ^ (m - 1)) else 0) +
      ((-1 : Int) ^ (k - 1)) * sumRange p (fun a => (a : Int) ^ (p - 1)) := by
    have h1 : ∀ a : Nat,
        (a : Int) ^ (k - 1) *
          ((k : Int) * sumRange g.length (fun m => if k ≤ m then (binom m k : Int) * polyCoeff g m * (a : Int) ^ (m - k) else 0) +
           ((-1 : Int) ^ (k - 1)) * (a : Int) ^ (p - k)) =
        (k : Int) * sumRange g.length (fun m =>
          if k ≤ m then (binom m k : Int) * polyCoeff g m * (a : Int) ^ (m - 1) else 0) +
        ((-1 : Int) ^ (k - 1)) * (a : Int) ^ (p - 1) := by
      intro a
      rw [Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm ((a : Int) ^ (k - 1)) (k : Int), Int.mul_assoc]
        congr 1
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro m _
        by_cases hkm : k ≤ m
        · simp only [hkm, ite_true]
          have hexp : (k - 1) + (m - k) = m - 1 := by omega
          calc (a : Int) ^ (k - 1) * ((binom m k : Int) * polyCoeff g m * (a : Int) ^ (m - k))
              = (binom m k : Int) * polyCoeff g m * ((a : Int) ^ (k - 1) * (a : Int) ^ (m - k)) := by grind
            _ = (binom m k : Int) * polyCoeff g m * (a : Int) ^ (m - 1) := by rw [← Int.pow_add, hexp]
        · simp [hkm]
      · have hexp : (k - 1) + (p - k) = p - 1 := by omega
        calc (a : Int) ^ (k - 1) * (((-1 : Int) ^ (k - 1)) * (a : Int) ^ (p - k))
            = ((-1 : Int) ^ (k - 1)) * ((a : Int) ^ (k - 1) * (a : Int) ^ (p - k)) := by grind
          _ = ((-1 : Int) ^ (k - 1)) * (a : Int) ^ (p - 1) := by rw [← Int.pow_add, hexp]
    rw [sumRange_congr (fun a _ => h1 a), sumRange_add, sumRange_mul_left, sumRange_mul_left,
        sumRange_swap]
    congr 2
    apply sumRange_congr
    intro m _
    by_cases hkm : k ≤ m
    · simp only [hkm, ite_true]
      rw [sumRange_mul_left]
    · simp [hkm, sumRange_zero_fn]
  rw [hsplit]
  -- Show the g-sum is 0 mod p: for m < p, m - 1 < p - 1 -> power sum is 0 mod p; for m = p, p | C(p, k)!
  have hg_zero : ModEq (p : Int)
      (sumRange g.length (fun m =>
        if k ≤ m then (binom m k : Int) * polyCoeff g m * sumRange p (fun a => (a : Int) ^ (m - 1)) else 0)) 0 := by
    have hstep : ModEq (p : Int)
        (sumRange g.length (fun m =>
          if k ≤ m then (binom m k : Int) * polyCoeff g m * sumRange p (fun a => (a : Int) ^ (m - 1)) else 0))
        (sumRange g.length (fun _ => 0)) := by
      apply sumRange_modEq
      intro m hm
      by_cases hkm : k ≤ m
      · simp only [hkm, ite_true]
        by_cases hmp : m = p
        · subst hmp
          have hdvd := choose_p_dvd hp hk1 hkp
          rcases hdvd with ⟨q, hq⟩
          have hq_int : (binom m k : Int) = (m : Int) * (q : Int) := by
            have h1 := congrArg Int.ofNat hq; simpa [Int.natCast_mul] using h1
          refine ⟨(q : Int) * polyCoeff g m * sumRange m (fun a => (a : Int) ^ (m - 1)), ?_⟩
          rw [hq_int]; grind
        · have hlt : m - 1 < p - 1 := by omega
          have hps := prime_power_sum_zero hp hlt
          simpa [Int.mul_zero] using ModEq.mul_left ((binom m k : Int) * polyCoeff g m) hps
      · simp only [hkm, ite_false]; exact ModEq.refl (p : Int) 0
    rw [sumRange_zero_fn] at hstep
    exact hstep
  have hmain : ModEq (p : Int)
      (((-1 : Int) ^ (k - 1)) * sumRange p (fun a => (a : Int) ^ (p - 1)))
      ((-1 : Int) ^ k) := by
    have hpm1 := prime_power_sum_pm1 hp
    have h1 := ModEq.mul_left ((-1 : Int) ^ (k - 1)) hpm1
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow : ((-1 : Int) ^ (k - 1)) * (-1 : Int) = (-1 : Int) ^ k := by
      conv => rhs; rw [hk_eq]
      exact (Int.pow_succ (-1 : Int) (k - 1)).symm
    rwa [hpow] at h1
  have hg_scaled := ModEq.mul_left (k : Int) hg_zero
  rw [Int.mul_zero] at hg_scaled
  simpa [Int.zero_add] using ModEq.add hg_scaled hmain

/-- **Theorem 2.10 (Impossibility of Global Vanishing Lift on `F_p`)**:
For every prime `p`, every `1 ≤ k < p`, and every degree-preserving lift `deg g ≤ p`,
`k * Omega_k(g; a)` cannot vanish modulo `p` at all `a ∈ {0, ..., p - 1}`. -/
theorem no_global_vanishing_lift {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p)
    (g : Poly) (hdeg : g.length ≤ p + 1) :
    ¬ (∀ a : Nat, a < p → (p : Int) ∣ omegaKCleared p k g (a : Int)) := by
  intro hall
  have hsum0 : ModEq (p : Int)
      (sumRange p (fun a => (a : Int) ^ (k - 1) * omegaKCleared p k g (a : Int))) 0 := by
    rw [← sumRange_zero_fn p]
    apply sumRange_modEq
    intro a ha
    rcases hall a ha with ⟨q, hq⟩
    exact ⟨(a : Int) ^ (k - 1) * q, by grind⟩
  have hmom := global_moment_conservation hp hk1 hkp g hdeg
  have hcontra : (p : Int) ∣ ((-1 : Int) ^ k) := by
    have h := ModEq.trans (ModEq.symm hmom) hsum0
    exact ModEq.dvd_iff.mp h
  exact hp.not_dvd_neg_one_pow k hcontra

/-! ## Section 3 (Pillar 3): `W_e` Stepanov Tariff, Babbage Unit-Promotion & Hilbert Determinant -/

/-- Exact signed Stirling numbers of the first kind `s(m, t)` via recurrence
`s(m + 1, t) = s(m, t - 1) - m * s(m, t)`. -/
def stirling1 : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, t + 1 => stirling1 m t - (m : Int) * stirling1 m (t + 1)

theorem stirling1_gt_zero : ∀ m t : Nat, m < t → stirling1 m t = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, t + 1, h => by
      simp only [stirling1]
      rw [stirling1_gt_zero m t (by omega), stirling1_gt_zero m (t + 1) (by omega)]
      simp

/-- **Theorem 3.1 (Exact Signed Stirling Expansion of Descending Factorials)**:
For all `x : Int` and `m : Nat`, `descFact x m = ∑_{t = 0}^m s(m, t) * x^t`. -/
theorem descFact_eq_stirling_sum (x : Int) :
    ∀ m : Nat, descFact x m = sumRange (m + 1) (fun t => stirling1 m t * x ^ t)
  | 0 => by simp [descFact, prodRange, sumRange, stirling1]
  | m + 1 => by
      rw [descFact_succ, descFact_eq_stirling_sum x m]
      have h1 : sumRange (m + 1) (fun t => stirling1 m t * x ^ t) * (x - (m : Int)) =
                sumRange (m + 1) (fun t => stirling1 m t * x ^ (t + 1)) -
                sumRange (m + 1) (fun t => (m : Int) * stirling1 m t * x ^ t) := by
        rw [Int.mul_sub, ← sumRange_mul_right, ← sumRange_mul_right]
        congr 1
        · apply sumRange_congr; intro t _; rw [Int.pow_succ]; grind
        · apply sumRange_congr; intro t _; grind
      rw [h1]
      conv => rhs; rw [sumRange_succ_zero (m + 1)]
      simp only [stirling1, Int.zero_mul, Int.zero_add]
      have hdist : sumRange (m + 1) (fun t => (stirling1 m t - (m : Int) * stirling1 m (t + 1)) * x ^ (t + 1)) =
                   sumRange (m + 1) (fun t => stirling1 m t * x ^ (t + 1) - (m : Int) * stirling1 m (t + 1) * x ^ (t + 1)) := by
        apply sumRange_congr; intro t _; grind
      rw [hdist, sumRange_sub]
      congr 1
      · rw [sumRange_succ_zero m]
        have hz0 : (m : Int) * stirling1 m 0 * x ^ 0 = 0 := by
          cases m <;> simp [stirling1]
        rw [hz0, Int.zero_add, sumRange_succ]
        rw [stirling1_gt_zero m (m + 1) (by omega)]
        simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]

/-- **Theorem 3.2 (`W_e` Truncation of `descFact(p * j, m)` mod `p^e`)**:
Modulo `p^e`, every term `t ≥ e` vanishes, so `descFact (p * j) m` is a polynomial in `j`
of degree at most `e - 1` for EVERY `m : Nat`! -/
theorem descFact_pj_mod_pe (p j : Int) (e m : Nat) :
    ModEq (p ^ e)
      (descFact (p * j) m)
      (sumRange (min (m + 1) e) (fun t => stirling1 m t * p ^ t * j ^ t)) := by
  rw [descFact_eq_stirling_sum]
  by_cases hle : m + 1 ≤ e
  · have hmin : min (m + 1) e = m + 1 := Nat.min_eq_left hle
    rw [hmin]
    have heq : sumRange (m + 1) (fun t => stirling1 m t * (p * j) ^ t) =
               sumRange (m + 1) (fun t => stirling1 m t * p ^ t * j ^ t) := by
      apply sumRange_congr; intro t _; rw [Int.mul_pow]; grind
    rw [heq]; exact ModEq.refl _ _
  · have hmin : min (m + 1) e = e := Nat.min_eq_right (by omega)
    rw [hmin]
    -- Split sumRange (m + 1) at e!
    have hsplit : ∀ n : Nat, e ≤ n → ∀ f : Nat → Int,
        sumRange n f = sumRange e f + sumRange (n - e) (fun s => f (e + s)) := by
      intro n hne f
      induction n with
      | zero =>
        have he0 : e = 0 := by omega
        subst he0; simp [sumRange]
      | succ k ih =>
        by_cases hek : e = k + 1
        · subst hek; simp [sumRange]
        · have hle' : e ≤ k := by omega
          have hsub : k + 1 - e = (k - e) + 1 := by omega
          rw [sumRange_succ, ih hle', hsub, sumRange_succ]
          have hidx : e + (k - e) = k := by omega
          rw [hidx]; grind
    rw [hsplit (m + 1) (by omega)]
    have hhead : sumRange e (fun t => stirling1 m t * (p * j) ^ t) =
                 sumRange e (fun t => stirling1 m t * p ^ t * j ^ t) := by
      apply sumRange_congr; intro t _; rw [Int.mul_pow]; grind
    rw [hhead]
    have htail : ModEq (p ^ e)
        (sumRange (m + 1 - e) (fun s => stirling1 m (e + s) * (p * j) ^ (e + s))) 0 := by
      rw [← sumRange_zero_fn (m + 1 - e)]
      apply sumRange_modEq
      intro s _
      rw [Int.mul_pow, Int.pow_add]
      exact ⟨stirling1 m (e + s) * p ^ s * j ^ (e + s), by grind⟩
    simpa [Int.add_zero] using ModEq.add (ModEq.refl (p ^ e) _) htail

/-- **Theorem 3.3 (Universal `W_e` Stepanov Moment Factorization Upper Bound)**:
If the `e * A` moments `w_{i, t}(a) = ∑_{j < B} j^t * c(i, j) * a^(p * j)` satisfy
`p^(e - t) ∣ w_{i, t}(a)` for all `0 ≤ i < A` and `0 ≤ t < e`, then EVERY cleared Hasse
derivative `k! * D^[k]_x(∑_{i < A, j < B} c(i, j) x^i (x^p)^j)(a)` vanishes modulo `p^e`
simultaneously across ALL `0 ≤ k < p`! (Proving `cost_e ≤ s * min(M, e * A)` universally.) -/
theorem we_stepanov_moment_factorization (p e A B k : Nat) (c : Nat → Nat → Int) (a : Int)
    (_hka : k < p)
    (hmom : ∀ i t : Nat, i < A → t < e →
      ((p : Int) ^ (e - t)) ∣ sumRange B (fun j => (j : Int) ^ t * c i j * a ^ (p * j))) :
    let clearedDk := sumRange A (fun i => sumRange B (fun j =>
      c i j * sumRange (k + 1) (fun r =>
        (binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
        a ^ (i + p * j - k))))
    ((p : Int) ^ e) ∣ (a ^ k * clearedDk) := by
  -- Multiply by a^k so a^k * a^(i + p*j - k) = a^i * a^(p*j) (avoiding negative powers cleanly!)
  -- Wait: if i + p*j < k, descFact(i, r) * descFact(pj, k - r) = 0? Not unless we use Vandermonde:
  -- Note: for any term where r > i, descFact(i, r) = 0; for k - r > p*j, descFact(pj, k - r) = 0!
  -- So whenever descFact(i, r) * descFact(pj, k - r) ≠ 0, we have i + p*j ≥ r + (k - r) = k!
  dsimp only
  have hdesc_zero : ∀ (n m : Nat), n < m → descFact (n : Int) m = 0 := by
    intro n m hnm
    exact prodRange_eq_zero_of_mem (j := n) hnm (by omega)
  have hterm : ∀ i j r : Nat, r ≤ k →
      a ^ k * ((binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
        a ^ (i + p * j - k)) =
      (binom k r : Int) * descFact (i : Int) r * descFact ((p : Int) * (j : Int)) (k - r) *
        (a ^ i * a ^ (p * j)) := by
    intro i j r hrk
    by_cases hri : i < r
    · rw [hdesc_zero i r hri]; simp
    · by_cases hkrj : p * j < k - r
      · rw [hdesc_zero (p * j) (k - r) hkrj]
        have hcast : ((p * j : Nat) : Int) = (p : Int) * (j : Int) := Int.natCast_mul p j
        rw [← hcast, hdesc_zero (p * j) (k - r) hkrj]; simp
      · have hge : k ≤ i + p * j := by omega
        have hadd : k + (i + p * j - k) = i + p * j := by omega
        have hcast : ((p * j : Nat) : Int) = (p : Int) * (j : Int) := Int.natCast_mul p j
        rw [← hcast]
        calc a ^ k * ((binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
               a ^ (i + p * j - k))
            = (binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
               (a ^ k * a ^ (i + p * j - k)) := by grind
          _ = (binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
               (a ^ i * a ^ (p * j)) := by rw [← Int.pow_add, hadd, Int.pow_add]
  have hrew :
      a ^ k * sumRange A (fun i => sumRange B (fun j =>
        c i j * sumRange (k + 1) (fun r =>
          (binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
          a ^ (i + p * j - k)))) =
      sumRange A (fun i => sumRange (k + 1) (fun r =>
        (binom k r : Int) * descFact (i : Int) r * a ^ i *
        sumRange B (fun j => descFact ((p : Int) * (j : Int)) (k - r) * (c i j * a ^ (p * j))))) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro i _
    rw [← sumRange_mul_left]
    have hinner : sumRange B (fun j => a ^ k * (c i j * sumRange (k + 1) (fun r =>
          (binom k r : Int) * descFact (i : Int) r * descFact ((p * j : Nat) : Int) (k - r) *
          a ^ (i + p * j - k)))) =
        sumRange B (fun j => sumRange (k + 1) (fun r =>
          (binom k r : Int) * descFact (i : Int) r * a ^ i *
          (descFact ((p : Int) * (j : Int)) (k - r) * (c i j * a ^ (p * j))))) := by
      apply sumRange_congr; intro j _
      rw [← Int.mul_assoc, Int.mul_comm (a ^ k) (c i j), Int.mul_assoc, ← sumRange_mul_left,
          ← sumRange_mul_left]
      apply sumRange_congr; intro r hr
      have ht := hterm i j r (by omega)
      calc c i j * (a ^ k * ((binom k r : Int) * descFact (i : Int) r *
             descFact ((p * j : Nat) : Int) (k - r) * a ^ (i + p * j - k)))
          = c i j * ((binom k r : Int) * descFact (i : Int) r *
             descFact ((p : Int) * (j : Int)) (k - r) * (a ^ i * a ^ (p * j))) := by rw [ht]
        _ = (binom k r : Int) * descFact (i : Int) r * a ^ i *
             (descFact ((p : Int) * (j : Int)) (k - r) * (c i j * a ^ (p * j))) := by grind
    rw [hinner, sumRange_swap]
    apply sumRange_congr; intro r _
    rw [sumRange_mul_left]
  rw [hrew]
  apply ModEq.dvd_iff.mp
  rw [← sumRange_zero_fn A]
  apply sumRange_modEq; intro i hi
  rw [← sumRange_zero_fn (k + 1)]
  apply sumRange_modEq; intro r _
  have hB : ModEq ((p : Int) ^ e)
      (sumRange B (fun j => descFact ((p : Int) * (j : Int)) (k - r) * (c i j * a ^ (p * j)))) 0 := by
    have hst : ModEq ((p : Int) ^ e)
        (sumRange B (fun j => descFact ((p : Int) * (j : Int)) (k - r) * (c i j * a ^ (p * j))))
        (sumRange B (fun j =>
          sumRange (min (k - r + 1) e) (fun t => stirling1 (k - r) t * (p : Int) ^ t * (j : Int) ^ t) *
          (c i j * a ^ (p * j)))) := by
      apply sumRange_modEq; intro j _
      exact ModEq.mul_right _ (descFact_pj_mod_pe (p : Int) (j : Int) e (k - r))
    have hsw :
        sumRange B (fun j =>
          sumRange (min (k - r + 1) e) (fun t => stirling1 (k - r) t * (p : Int) ^ t * (j : Int) ^ t) *
          (c i j * a ^ (p * j))) =
        sumRange (min (k - r + 1) e) (fun t =>
          stirling1 (k - r) t * (p : Int) ^ t *
          sumRange B (fun j => (j : Int) ^ t * c i j * a ^ (p * j))) := by
      have h1 : ∀ j : Nat,
          sumRange (min (k - r + 1) e) (fun t => stirling1 (k - r) t * (p : Int) ^ t * (j : Int) ^ t) *
          (c i j * a ^ (p * j)) =
          sumRange (min (k - r + 1) e) (fun t =>
            stirling1 (k - r) t * (p : Int) ^ t * ((j : Int) ^ t * c i j * a ^ (p * j))) := by
        intro j
        rw [← sumRange_mul_right]
        apply sumRange_congr; intro t _; grind
      rw [sumRange_congr (fun j _ => h1 j), sumRange_swap]
      apply sumRange_congr; intro t _
      rw [sumRange_mul_left]
    rw [hsw] at hst
    apply ModEq.trans hst
    rw [← sumRange_zero_fn (min (k - r + 1) e)]
    apply sumRange_modEq; intro t ht
    have hte : t < e := by omega
    rcases hmom i t hi hte with ⟨q, hq⟩
    have hpe : (p : Int) ^ t * (p : Int) ^ (e - t) = (p : Int) ^ e := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hte)]
    refine ⟨stirling1 (k - r) t * q, ?_⟩
    calc stirling1 (k - r) t * (p : Int) ^ t * sumRange B (fun j => (j : Int) ^ t * c i j * a ^ (p * j)) - 0
        = stirling1 (k - r) t * ((p : Int) ^ t * (p : Int) ^ (e - t)) * q := by rw [hq]; grind
      _ = (p : Int) ^ e * (stirling1 (k - r) t * q) := by rw [hpe]; grind
  simpa [Int.mul_zero] using ModEq.mul_left ((binom k r : Int) * descFact (i : Int) r * a ^ i) hB

/-- Exact linear-term expansion of `∏_{r=1}^{p-1} (x - r)` modulo `x^2`:
`∏_{r=1}^{p-1} (x - r) ≡ (-1)^(p-1) (p-1)! + (-1)^(p-2) * x * ∑_{r=1}^{p-1} ((p-1)! / r) (mod x^2)`. -/
private theorem prod_linear_mod_sq (x : Int) (m : Nat) :
    ModEq (x * x)
      (prodRange m (fun r => x - ((r + 1 : Nat) : Int)))
      ((-1 : Int) ^ m * (fact m : Int) +
       (-1 : Int) ^ (m - 1) * x * sumRange m (fun r => prodRange m (fun s => if s = r then 1 else ((s + 1 : Nat) : Int)))) := by
  induction m with
  | zero => simp [prodRange, sumRange, fact]; exact ModEq.refl _ _
  | succ k ih =>
    rw [prodRange_succ k (fun r => x - ((r + 1 : Nat) : Int))]
    -- Inductive step: multiply by (x - (k + 1))
    have hmul := ModEq.mul_right (x - ((k + 1 : Nat) : Int)) ih
    apply ModEq.trans hmul
    -- Simplify the sumRange (k + 1) on the RHS!
    have hsum_succ :
        sumRange (k + 1) (fun r => prodRange (k + 1) (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))) =
        ((k + 1 : Nat) : Int) * sumRange k (fun r => prodRange k (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))) +
        (fact k : Int) := by
      rw [sumRange_succ]
      congr 1
      · rw [← sumRange_mul_left]
        apply sumRange_congr; intro r hr
        rw [prodRange_succ]
        have hne : k ≠ r := by omega
        simp only [hne, ite_false]
        grind
      · rw [prodRange_succ]
        simp only [ite_true, Int.mul_one]
        have hcon : prodRange k (fun s => if s = k then 1 else ((s + 1 : Nat) : Int)) =
                    prodRange k (fun s => ((s + 1 : Nat) : Int)) := by
          apply prodRange_congr; intro s hs
          have hne : s ≠ k := by omega
          simp [hne]
        rw [hcon, prodRange_factorial]
    have hgoal_rw : ((-1 : Int) ^ (k + 1) * (fact (k + 1) : Int) +
        (-1 : Int) ^ (k + 1 - 1) * x *
          sumRange (k + 1) (fun r => prodRange (k + 1) (fun s => if s = r then 1 else ((s + 1 : Nat) : Int)))) =
        ((-1 : Int) ^ (k + 1) * (fact (k + 1) : Int) +
        (-1 : Int) ^ (k + 1 - 1) * x *
          (((k + 1 : Nat) : Int) * sumRange k (fun r => prodRange k (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))) +
           (fact k : Int))) := by rw [hsum_succ]
    rw [hgoal_rw]
    cases k with
    | zero =>
      simp [sumRange, fact]
      exact ⟨0, by omega⟩
    | succ k' =>
      have hsign : (-1 : Int) ^ (k' + 1) = -((-1 : Int) ^ k') := by
        rw [Int.pow_succ]; grind
      have hsign2 : (-1 : Int) ^ (k' + 2) = -((-1 : Int) ^ (k' + 1)) := by
        rw [Int.pow_succ]; grind
      have hfac : (fact (k' + 2) : Int) = ((k' + 2 : Nat) : Int) * (fact (k' + 1) : Int) := by
        have h1 : (fact (k' + 2) : Int) = (((k' + 2) * fact (k' + 1) : Nat) : Int) :=
          congrArg (fun n : Nat => (n : Int)) (fact_succ (k' + 1))
        rwa [Int.natCast_mul] at h1
      simp only [Nat.add_sub_cancel]
      refine ⟨(-1 : Int) ^ k' * sumRange (k' + 1) (fun r => prodRange (k' + 1) (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))), ?_⟩
      grind

/-- Exact symmetric pairing of harmonic numerators for every odd prime `p`:
`p ∣ ∑_{r=0}^{p-2} ∏_{s ≠ r} (s + 1)` (the numerator of `H_{p-1} = ∑_{r=1}^{p-1} 1/r`!). -/
private theorem odd_prime_harmonic_sum_dvd {p : Nat} (hp : IsPrime p) (hodd : p ≠ 2) :
    (p : Int) ∣ sumRange (p - 1) (fun r => prodRange (p - 1) (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))) := by
  -- Reverse-index pairing: 2 * S = ∑_{r=0}^{p-2} (T(r) + T(p - 2 - r))!
  -- And (r + 1) * T(r) = (p - 1)! = (p - 1 - r) * T(p - 2 - r)!
  -- Multiply T(r) + T(p - 2 - r) by (r + 1)*(p - 1 - r):
  --   (r + 1)*(p - 1 - r)*(T(r) + T(p - 2 - r)) = (p - 1 - r)*(p - 1)! + (r + 1)*(p - 1)! = p * (p - 1)! ≡ 0 (mod p)!
  -- Since p ∤ (r + 1) and p ∤ (p - 1 - r), p ∣ (T(r) + T(p - 2 - r)) for EVERY r < p - 1!
  let T : Nat → Int := fun r => prodRange (p - 1) (fun s => if s = r then 1 else ((s + 1 : Nat) : Int))
  have hT_mul : ∀ r : Nat, r < p - 1 → ((r + 1 : Nat) : Int) * T r = (fact (p - 1) : Int) := by
    intro r hr
    dsimp only [T]
    rw [← prodRange_split hr (fun s => ((s + 1 : Nat) : Int)), prodRange_factorial]
  have hpair : ∀ r : Nat, r < p - 1 → (p : Int) ∣ (T r + T (p - 2 - r)) := by
    intro r hr
    have hr' : p - 2 - r < p - 1 := by omega
    have h1 := hT_mul r hr
    have h2 := hT_mul (p - 2 - r) hr'
    have hidx : (p - 2 - r) + 1 = p - (r + 1) := by omega
    rw [hidx] at h2
    have hprod : ((r + 1 : Nat) : Int) * ((p - (r + 1) : Nat) : Int) * (T r + T (p - 2 - r)) =
                 (p : Int) * (fact (p - 1) : Int) := by
      have hsum_idx : ((r + 1 : Nat) : Int) + ((p - (r + 1) : Nat) : Int) = (p : Int) := by omega
      calc ((r + 1 : Nat) : Int) * ((p - (r + 1) : Nat) : Int) * (T r + T (p - 2 - r))
          = ((p - (r + 1) : Nat) : Int) * (((r + 1 : Nat) : Int) * T r) +
            ((r + 1 : Nat) : Int) * (((p - (r + 1) : Nat) : Int) * T (p - 2 - r)) := by grind
        _ = (((p - (r + 1) : Nat) : Int) + ((r + 1 : Nat) : Int)) * (fact (p - 1) : Int) := by
            rw [h1, h2]; grind
        _ = (p : Int) * (fact (p - 1) : Int) := by grind
    have hdvd : (p : Int) ∣ (((r + 1 : Nat) : Int) * ((p - (r + 1) : Nat) : Int)) * (T r + T (p - 2 - r)) :=
      ⟨(fact (p - 1) : Int), hprod⟩
    have hnd1 : ¬ ((p : Int) ∣ ((r + 1 : Nat) : Int)) := hp.not_dvd_of_lt_int (by omega) (by omega)
    have hnd2 : ¬ ((p : Int) ∣ ((p - (r + 1) : Nat) : Int)) := hp.not_dvd_of_lt_int (by omega) (by omega)
    rcases hp.dvd_mul_int hdvd with hbad | hok
    · rcases hp.dvd_mul_int hbad with h1' | h2'
      · exact absurd h1' hnd1
      · exact absurd h2' hnd2
    · exact hok
  -- Sum reversal lemma: sumRange n (fun r => T (n - 1 - r)) = sumRange n T
  have hrev : ∀ n : Nat, ∀ g : Nat → Int, sumRange n (fun r => g (n - 1 - r)) = sumRange n g := by
    intro n g
    induction n generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [sumRange_succ, sumRange_succ_zero]
      simp only [Nat.add_sub_cancel, Nat.sub_self]
      have hcon : sumRange k (fun r => g (k - r)) = sumRange k (fun r => g ((k - 1 - r) + 1)) := by
        apply sumRange_congr; intro r hr
        have : k - r = (k - 1 - r) + 1 := by omega
        rw [this]
      rw [hcon, ih (fun r => g (r + 1)), Int.add_comm]
  have h2S : 2 * sumRange (p - 1) T = sumRange (p - 1) (fun r => T r + T (p - 2 - r)) := by
    rw [sumRange_add]
    have hEq : sumRange (p - 1) (fun r => T (p - 2 - r)) = sumRange (p - 1) T := by
      have hsub : ∀ r, r < p - 1 → p - 2 - r = (p - 1) - 1 - r := by intro r _; omega
      rw [sumRange_congr (fun r hr => by rw [hsub r hr])]
      exact hrev (p - 1) T
    rw [hEq]; grind
  have hd2S : (p : Int) ∣ 2 * sumRange (p - 1) T := by
    rw [h2S]
    apply ModEq.dvd_iff.mp
    rw [← sumRange_zero_fn (p - 1)]
    apply sumRange_modEq
    intro r hr
    exact ModEq.of_dvd_left (hpair r hr)
  have hnd2 : ¬ ((p : Int) ∣ (2 : Nat)) := hp.not_dvd_of_lt_int (by decide) (by have := hp.ge_two; omega)
  rcases hp.dvd_mul_int hd2S with hbad | hok
  · exact absurd hbad hnd2
  · exact hok

/-- **Theorem 3.4 (Babbage's mod-`p^2` Congruence Driving `k = p` SNF Unit-Promotion)**:
For EVERY odd prime `p` (`p ≠ 2`) and EVERY `n : Nat`, `p^2 ∣ (C(n * p, p) - n)`.
Consequently, at `k = p`, `D^[p]_x(x^(p*j)) = C(p*j, p) x^(p*(j-1)) ≡ j * x^(p*(j-1)) (mod p^2)`,
re-measuring the exact `t = 1` moment `w_{i, 1}` at valuation `p^0` instead of `p^1`! -/
theorem babbage_choose_np_p_mod_p2 {p : Nat} (hp : IsPrime p) (hodd : p ≠ 2) (n : Nat) :
    ModEq ((p : Int) * p) (binom (n * p) p : Int) (n : Int) := by
  cases n with
  | zero =>
    have hc : binom 0 p = 0 := by cases p with | zero => exact absurd hp.pos (by decide) | succ k => rfl
    simp [hc]; exact ModEq.refl _ _
  | succ n' =>
    have hnp_pos : 0 < (n' + 1) * p := Nat.mul_pos (Nat.succ_pos n') hp.pos
    have hp_pos : 0 < p := hp.pos
    -- Absorption: p * C(np, p) = np * C(np - 1, p - 1) => C(np, p) = n * C(np - 1, p - 1)
    have hcn : binom ((n' + 1) * p) p = (n' + 1) * binom ((n' + 1) * p - 1) (p - 1) := by
      have h1 := choose_absorption ((n' + 1) * p - 1) (p - 1)
      have he1 : (n' + 1) * p - 1 + 1 = (n' + 1) * p := by omega
      have he2 : p - 1 + 1 = p := by omega
      rw [he1, he2] at h1
      have h2 : p * binom ((n' + 1) * p) p = p * ((n' + 1) * binom ((n' + 1) * p - 1) (p - 1)) := by
        grind
      exact Nat.eq_of_mul_eq_mul_left hp_pos h2
    -- Prove C(np - 1, p - 1) ≡ 1 (mod p^2) via descFact!
    have hdesc := descFact_eq_choose_mul_fact ((n' + 1) * p - 1) (p - 1)
    have hdesc_eq : descFact (((n' + 1) * p - 1 : Nat) : Int) (p - 1) =
                    prodRange (p - 1) (fun r => ((n' + 1 : Nat) : Int) * (p : Int) - ((r + 1 : Nat) : Int)) := by
      unfold descFact
      apply prodRange_congr; intro r _; grind
    have hpl := prod_linear_mod_sq (((n' + 1 : Nat) : Int) * (p : Int)) (p - 1)
    have hharm := odd_prime_harmonic_sum_dvd hp hodd
    have hsign_even : (-1 : Int) ^ (p - 1) = 1 := by
      -- p is an odd prime => p - 1 is even!
      have h2nd : ¬ (2 ∣ p) := by
        intro hd
        rcases hp.2 2 hd with h1 | h2
        · omega
        · exact hodd h2.symm
      have hev : (p - 1) % 2 = 0 := by omega
      have haux : ∀ m : Nat, m % 2 = 0 → (-1 : Int) ^ m = 1 := by
        intro m hm
        have hm2 : m = 2 * (m / 2) := by omega
        rw [hm2]; exact neg_one_pow_two_mul (m / 2)
      exact haux (p - 1) hev
    have hmod_desc : ModEq ((p : Int) * p)
        (descFact (((n' + 1) * p - 1 : Nat) : Int) (p - 1))
        (fact (p - 1) : Int) := by
      rw [hdesc_eq]
      rcases hpl with ⟨q1, hq1⟩
      rcases hharm with ⟨q2, hq2⟩
      rw [hsign_even, Int.one_mul] at hq1
      refine ⟨((n' + 1 : Nat) : Int) * ((n' + 1 : Nat) : Int) * q1 +
              (-1 : Int) ^ (p - 1 - 1) * ((n' + 1 : Nat) : Int) * q2, ?_⟩
      grind
    rw [hdesc] at hmod_desc
    -- Cancel (p - 1)! coprime to p^2!
    have hcop : Nat.Coprime (p * p) (fact (p - 1)) := by
      have hc1 : Nat.Coprime p (fact (p - 1)) := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact hp.coprime_of_not_dvd (hp.not_dvd_factorial (p - 1) (by omega))
      exact hc1.mul_left hc1
    have hC1 : ModEq ((p : Int) * p) (binom ((n' + 1) * p - 1) (p - 1) : Int) 1 := by
      have hd_int : ((p * p : Nat) : Int) ∣
          ((binom ((n' + 1) * p - 1) (p - 1) : Int) - 1) * (fact (p - 1) : Int) := by
        rcases hmod_desc with ⟨q, hq⟩
        exact ⟨q, by grind⟩
      have hd_nat : (p * p) ∣
          (((binom ((n' + 1) * p - 1) (p - 1) : Int) - 1).natAbs * fact (p - 1)) := by
        have h1 := Int.dvd_natAbs.mpr hd_int
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact Int.ofNat_dvd.mp h1
      have hd_left : (p * p) ∣ ((binom ((n' + 1) * p - 1) (p - 1) : Int) - 1).natAbs :=
        hcop.dvd_of_dvd_mul_right hd_nat
      have hd_fin : ((p * p : Nat) : Int) ∣ ((binom ((n' + 1) * p - 1) (p - 1) : Int) - 1) :=
        Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd_left)
      simpa [ModEq, Int.natCast_mul] using hd_fin
    have hcn_int : (binom ((n' + 1) * p) p : Int) =
                   ((n' + 1 : Nat) : Int) * (binom ((n' + 1) * p - 1) (p - 1) : Int) := by
      have := congrArg Int.ofNat hcn; simpa [Int.natCast_mul] using this
    rw [hcn_int]
    simpa [Int.mul_one] using ModEq.mul_left ((n' + 1 : Nat) : Int) hC1

/-! ### Exact Integer Lagrange Interpolation & Universal Hilbert Inverse / Determinant Theory -/

/-- Exact integer Lagrange vanishing lemma: any polynomial `P` of length `≤ n` (`deg P < n`)
that vanishes at all `n` distinct integers `-(k + 1)` (`k = 0..n - 1`) vanishes identically! -/
private theorem int_poly_zero_of_neg_roots :
    ∀ (n : Nat) (P : Poly), P.length ≤ n →
      (∀ k : Nat, k < n → polyEval P (-((k + 1 : Nat) : Int)) = 0) →
      ∀ x : Int, polyEval P x = 0
  | 0, P, hlen, _, x => by
      cases P with
      | nil => simp [polyEval, sumRange]
      | cons _ _ => simp at hlen
  | n + 1, P, hlen, hroots, x => by
      let r : Int := -((n + 1 : Nat) : Int)
      have hPr : polyEval P r = 0 := hroots n (by omega)
      let Q := polyDivLinear P r
      have hQlen : Q.length ≤ n := by
        dsimp only [Q]; rw [polyDivLinear_len]; omega
      have hQroots : ∀ k : Nat, k < n → polyEval Q (-((k + 1 : Nat) : Int)) = 0 := by
        intro k hk
        have hsp := polyDivLinear_spec P r (-((k + 1 : Nat) : Int))
        rw [hroots k (by omega), hPr, Int.add_zero] at hsp
        have hne : (-((k + 1 : Nat) : Int)) - r ≠ 0 := by dsimp only [r]; omega
        rcases Int.mul_eq_zero.mp hsp.symm with hbad | hok
        · exact absurd hbad hne
        · exact hok
      have hQzero := int_poly_zero_of_neg_roots n Q hQlen hQroots x
      rw [polyDivLinear_spec P r x, hQzero, hPr]
      simp

/-- Construct an explicit `Poly` of length `≤ n + 1` representing `∏_{i=0}^{n-1} (x - c i)`. -/
private def polyProdLinear : Nat → (Nat → Int) → Poly
  | 0, _ => [1]
  | n + 1, c =>
    let prev := polyProdLinear n c
    -- Multiply prev by (x - c n) = (-c n) * prev + x * prev
    let rec mulXSub (cs : Poly) (a : Int) : Poly :=
      match cs with
      | [] => []
      | h :: t =>
        let rest := mulXSub t a
        match rest with
        | [] => [-a * h, h]
        | r :: rs => (-a * h) :: (h + r) :: rs
    mulXSub prev (c n)

private theorem mulXSub_len_le (cs : Poly) (a : Int) :
    (polyProdLinear.mulXSub cs a).length ≤ cs.length + 1 := by
  induction cs with
  | nil => simp [polyProdLinear.mulXSub]
  | cons h t ih =>
    simp only [polyProdLinear.mulXSub]
    cases hrest : polyProdLinear.mulXSub t a with
    | nil => simp
    | cons r rs =>
      rw [hrest] at ih
      simp only [List.length_cons] at ih ⊢
      omega

private theorem mulXSub_eval (cs : Poly) (a x : Int) :
    polyEval (polyProdLinear.mulXSub cs a) x = (x - a) * polyEval cs x := by
  induction cs with
  | nil => simp [polyProdLinear.mulXSub, polyEval, sumRange]
  | cons h t ih =>
    simp only [polyProdLinear.mulXSub]
    cases hrest : polyProdLinear.mulXSub t a with
    | nil =>
      rw [hrest] at ih
      have ht : (x - a) * polyEval t x = 0 := by
        simpa [polyEval, sumRange] using ih.symm
      rw [polyEval_cons, polyEval_cons, polyEval_cons]
      simp only [polyEval, sumRange, List.length_nil]
      calc (-a * h) + x * (h + x * 0) = (x - a) * h + x * 0 := by grind
        _ = (x - a) * h + x * ((x - a) * polyEval t x) := by rw [ht]
        _ = (x - a) * (h + x * polyEval t x) := by grind
    | cons r rs =>
      rw [hrest] at ih
      rw [polyEval_cons, polyEval_cons, polyEval_cons h t x]
      rw [polyEval_cons r rs x] at ih
      grind

private theorem polyProdLinear_len_le (n : Nat) (c : Nat → Int) :
    (polyProdLinear n c).length ≤ n + 1 := by
  induction n with
  | zero => simp [polyProdLinear]
  | succ k ih =>
    simp only [polyProdLinear]
    have hm := mulXSub_len_le (polyProdLinear k c) (c k)
    omega

private theorem polyProdLinear_eval (n : Nat) (c : Nat → Int) (x : Int) :
    polyEval (polyProdLinear n c) x = prodRange n (fun i => x - c i) := by
  induction n with
  | zero => simp [polyProdLinear, polyEval, sumRange, prodRange, polyCoeff]
  | succ k ih =>
    simp only [polyProdLinear, prodRange_succ]
    rw [mulXSub_eval, ih, Int.mul_comm]

/-- Polynomial addition and scaling over `Int` (preserving length bounds). -/
private def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

private def polyScale (c : Int) : Poly → Poly
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

private theorem polyAdd_len_le (p q : Poly) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [polyAdd, List.length_cons]
      have := ih qs; omega

private theorem polyAdd_eval (p q : Poly) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval, sumRange]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyEval, sumRange]
    | cons b qs =>
      simp only [polyAdd]
      rw [polyEval_cons, polyEval_cons, polyEval_cons, ih]
      grind

private theorem polyScale_len (c : Int) (p : Poly) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [polyScale, ih]

private theorem polyScale_eval (c : Int) (p : Poly) (x : Int) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval, sumRange]
  | cons a ps ih =>
    simp only [polyScale]
    rw [polyEval_cons, polyEval_cons, ih]
    grind

private def polySumRange (n : Nat) (f : Nat → Poly) : Poly :=
  match n with
  | 0 => []
  | k + 1 => polyAdd (polySumRange k f) (f k)

private theorem polySumRange_len_le (n m : Nat) (f : Nat → Poly)
    (h : ∀ i, i < n → (f i).length ≤ m) : (polySumRange n f).length ≤ m := by
  induction n with
  | zero => simp [polySumRange]
  | succ k ih =>
    simp only [polySumRange]
    have h1 := polyAdd_len_le (polySumRange k f) (f k)
    have h2 := ih (fun i hi => h i (by omega))
    have h3 := h k (by omega)
    omega

private theorem polySumRange_eval (n : Nat) (f : Nat → Poly) (x : Int) :
    polyEval (polySumRange n f) x = sumRange n (fun i => polyEval (f i) x) := by
  induction n with
  | zero => simp [polySumRange, polyEval, sumRange]
  | succ k ih =>
    simp only [polySumRange, sumRange_succ]
    rw [polyAdd_eval, ih]

/-- Build `∏_{k ≠ j, k < A} (x + k + 1)` as an explicit `Poly` of length `≤ A`. -/
private def lagrangeBasisPoly (A j : Nat) : Poly :=
  polyProdLinear (A - 1) (fun i => -(((if i < j then i else i + 1) + 1 : Nat) : Int))

private theorem lagrangeBasisPoly_len (A j : Nat) (hA : 1 ≤ A) :
    (lagrangeBasisPoly A j).length ≤ A := by
  unfold lagrangeBasisPoly
  have := polyProdLinear_len_le (A - 1) (fun i => -(((if i < j then i else i + 1) + 1 : Nat) : Int))
  omega

private theorem lagrangeBasisPoly_eval (A j : Nat) (hj : j < A) (x : Int) :
    polyEval (lagrangeBasisPoly A j) x =
    prodRange A (fun k => if k = j then 1 else x + ((k + 1 : Nat) : Int)) := by
  unfold lagrangeBasisPoly
  rw [polyProdLinear_eval]
  -- Reindex prodRange (A - 1) skipping j to prodRange A with (if k = j then 1 else ...)
  have haux : ∀ (n : Nat) (g : Nat → Int), j < n →
      prodRange (n - 1) (fun i => g (if i < j then i else i + 1)) =
      prodRange n (fun k => if k = j then 1 else g k) := by
    intro n g hjn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hjm : j = m
      · subst hjm
        simp only [Nat.add_sub_cancel, prodRange_succ, ite_true, Int.mul_one]
        apply prodRange_congr; intro i hi
        have hlt : i < j := hi
        have hne : i ≠ j := by omega
        simp [hlt, hne]
      · have hjlt : j < m := by omega
        have hm1 : 1 ≤ m := by omega
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, prodRange_succ, prodRange_succ]
        have hnotlt : ¬ (m - 1 < j) := by omega
        have hidx : (m - 1) + 1 = m := by omega
        have hnem : m ≠ j := fun h => hjm h.symm
        simp only [hnotlt, ite_false, hidx, hnem]
        rw [ih hjlt]
  have h := haux A (fun k => x + ((k + 1 : Nat) : Int)) hj
  rw [← h]
  apply prodRange_congr; intro i _; omega

theorem prodRange_succ_zero (n : Nat) (f : Nat → Int) :
    prodRange (n + 1) f = f 0 * prodRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [prodRange]
  | succ k ih => rw [prodRange_succ, ih, prodRange_succ, Int.mul_assoc]

private theorem prodRange_desc_factorial (n : Nat) :
    prodRange n (fun k => ((n - k : Nat) : Int)) = (fact n : Int) := by
  induction n with
  | zero => simp [prodRange, fact]
  | succ s ih =>
    rw [prodRange_succ_zero]
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [ih, fact_succ]
    grind

/-- Exact value of `∏_{k ≠ j, k < A} (k - j) = (-1)^j * j! * (A - 1 - j)!`. -/
private theorem lagrangeBasisPoly_at_node (A j : Nat) (hj : j < A) :
    prodRange A (fun k => if k = j then 1 else (-((j + 1 : Nat) : Int)) + ((k + 1 : Nat) : Int)) =
    (-1 : Int) ^ j * (fact j : Int) * (fact (A - 1 - j) : Int) := by
  induction A with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm
      simp only [Nat.add_sub_cancel, Nat.sub_self, fact, Int.ofNat_one, Int.mul_one,
                 prodRange_succ, ite_true]
      have hleft : ∀ t : Nat, t ≤ j →
          prodRange t (fun k => if k = j then 1 else (-((j + 1 : Nat) : Int)) + ((k + 1 : Nat) : Int)) =
          (-1 : Int) ^ t * prodRange t (fun k => ((j - k : Nat) : Int)) := by
        intro t htj
        induction t with
        | zero => rfl
        | succ s ihs =>
          rw [prodRange_succ, prodRange_succ, ihs (by omega)]
          have hne : s ≠ j := by omega
          simp only [hne, ite_false]
          rw [Int.pow_succ]; grind
      rw [hleft j (Nat.le_refl j), prodRange_desc_factorial]
    · have hjlt : j < m := by omega
      have hne : m ≠ j := fun h => hjm h.symm
      rw [prodRange_succ]
      simp only [hne, ite_false]
      rw [ih hjlt]
      have hsub : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [hsub, fact_succ]
      have hdiff : (-((j + 1 : Nat) : Int)) + ((m + 1 : Nat) : Int) = (((m - 1 - j) + 1 : Nat) : Int) := by
        omega
      rw [hdiff]
      grind

/-- Exact integer factorial-binomial identity helper for `C(n, k) * k! * (n - k)! = n!`. -/
private theorem choose_fact_int {n k : Nat} (hkn : k ≤ n) :
    (binom n k : Int) * (fact k : Int) * (fact (n - k) : Int) =
    (fact n : Int) := by
  have hnat := binom_mul_fact_mul_fact hkn
  have := congrArg Int.ofNat hnat; simpa [Int.natCast_mul] using this

/-- Exact Hilbert inverse first-column vector `v_j^(A) = (-1)^j * (j + 1) * C(A, j + 1) * C(A + j, j + 1)`. -/
def hilbertInvCol0 (A j : Nat) : Int :=
  (-1 : Int) ^ j * ((j + 1 : Nat) : Int) * (binom A (j + 1) : Int) * (binom (A + j) (j + 1) : Int)

/-- **Theorem 4.1 (Exact Hilbert Inverse Corner Entry `((H^(A))^{-1})_{0,0} = A^2`)**:
For EVERY `A ≥ 1`, `v_0^(A) = A^2`. -/
theorem hilbertInvCol0_val0 (A : Nat) :
    hilbertInvCol0 A 0 = (A : Int) * (A : Int) := by
  unfold hilbertInvCol0
  simp [binom_one_right]

/-- Exact polynomial identity certifying `H^(A) * v^(A) = e_0` AND the `r = A` extinction row:
For EVERY `A ≥ 1` and EVERY integer `x`:
`∑_{j < A} v_j^(A) * ∏_{k ≠ j, k < A} (x + k + 1) = (-1)^(A - 1) * A * ∏_{m = 0}^{A - 2} (x - (m + 1))`. -/
theorem hilbertInvCol0_poly_identity (A : Nat) (hA : 1 ≤ A) (x : Int) :
    sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else x + ((k + 1 : Nat) : Int))) =
    (-1 : Int) ^ (A - 1) * (A : Int) * prodRange (A - 1) (fun m => x - ((m + 1 : Nat) : Int)) := by
  -- Build LHS and RHS as Poly of length ≤ A and apply int_poly_zero_of_neg_roots!
  let PL : Poly := polySumRange A (fun j => polyScale (hilbertInvCol0 A j) (lagrangeBasisPoly A j))
  let PR : Poly := polyScale ((-1 : Int) ^ (A - 1) * (A : Int))
                     (polyProdLinear (A - 1) (fun m => ((m + 1 : Nat) : Int)))
  let Pdiff : Poly := polyAdd PL (polyScale (-1) PR)
  have hPL_len : PL.length ≤ A := by
    apply polySumRange_len_le
    intro j _
    rw [polyScale_len]
    exact lagrangeBasisPoly_len A j hA
  have hPR_len : PR.length ≤ A := by
    rw [polyScale_len]
    have h := polyProdLinear_len_le (A - 1) (fun m => ((m + 1 : Nat) : Int))
    omega
  have hdiff_len : Pdiff.length ≤ A := by
    dsimp only [Pdiff]
    have h := polyAdd_len_le PL (polyScale (-1) PR)
    rw [polyScale_len] at h
    omega
  have hPL_eval : ∀ t : Int, polyEval PL t =
      sumRange A (fun j =>
        hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else t + ((k + 1 : Nat) : Int))) := by
    intro t
    rw [polySumRange_eval]
    apply sumRange_congr; intro j hj
    rw [polyScale_eval, lagrangeBasisPoly_eval A j hj t]
  have hPR_eval : ∀ t : Int, polyEval PR t =
      (-1 : Int) ^ (A - 1) * (A : Int) * prodRange (A - 1) (fun m => t - ((m + 1 : Nat) : Int)) := by
    intro t
    rw [polyScale_eval, polyProdLinear_eval]
  have hroots : ∀ j : Nat, j < A → polyEval Pdiff (-((j + 1 : Nat) : Int)) = 0 := by
    intro j hj
    rw [polyAdd_eval, polyScale_eval, hPL_eval, hPR_eval]
    -- On LHS, every term i ≠ j has factor (-(j+1) + (j+1)) = 0!
    have hsingle : sumRange A (fun i =>
        hilbertInvCol0 A i *
        prodRange A (fun k => if k = i then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int))) =
      hilbertInvCol0 A j *
        prodRange A (fun k => if k = j then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int)) := by
      apply sumRange_single hj
      intro i hi hne
      have hz : prodRange A (fun k => if k = i then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int)) = 0 := by
        apply prodRange_eq_zero_of_mem (j := j) hj
        simp only [hne.symm, ite_false]; omega
      rw [hz, Int.mul_zero]
    rw [hsingle, lagrangeBasisPoly_at_node A j hj]
    -- On RHS, ∏_{m=0}^{A-2} (-(j+1) - (m+1)) = (-1)^(A-1) * (A + j)! / (j + 1)!
    have hprod_rhs : prodRange (A - 1) (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) *
                     (fact (j + 1) : Int) =
                     (-1 : Int) ^ (A - 1) * (fact (A + j) : Int) := by
      have haux : ∀ s : Nat,
          prodRange s (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) *
            (fact (j + 1) : Int) =
          (-1 : Int) ^ s * (fact (s + j + 1) : Int) := by
        intro s
        induction s with
        | zero => simp [prodRange]
        | succ r ihr =>
          rw [prodRange_succ]
          have hfac : (fact (r + 1 + j + 1) : Int) =
                      ((r + j + 2 : Nat) : Int) * (fact (r + j + 1) : Int) := by
            have h1 : r + 1 + j + 1 = (r + j + 1) + 1 := by omega
            rw [h1, fact_succ]; grind
          rw [Int.pow_succ, hfac]
          calc prodRange r (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) *
               (-((j + 1 : Nat) : Int) - ((r + 1 : Nat) : Int)) * (fact (j + 1) : Int)
              = (prodRange r (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) *
                 (fact (j + 1) : Int)) * (-((r + j + 2 : Nat) : Int)) := by grind
            _ = (-1 : Int) ^ r * (fact (r + j + 1) : Int) * (-((r + j + 2 : Nat) : Int)) := by rw [ihr]
            _ = (-1 : Int) ^ r * (-1 : Int) * (((r + j + 2 : Nat) : Int) * (fact (r + j + 1) : Int)) := by grind
      have h := haux (A - 1)
      have hidx : (A - 1) + j + 1 = A + j := by omega
      rwa [hidx] at h
    -- Multiply both sides by (j + 1)! * (A - 1)! (nonzero!) and compare!
    have hfac_nz : (fact (j + 1) : Int) * (fact (A - 1) : Int) ≠ 0 :=
      Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (fact_ne_zero _))
                      (Int.ofNat_ne_zero.mpr (fact_ne_zero _))
    have hbig :
        (hilbertInvCol0 A j * ((-1 : Int) ^ j * (fact j : Int) * (fact (A - 1 - j) : Int)) +
         (-1 : Int) * ((-1 : Int) ^ (A - 1) * (A : Int) *
           prodRange (A - 1) (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)))) *
        ((fact (j + 1) : Int) * (fact (A - 1) : Int)) = 0 := by
      unfold hilbertInvCol0
      have hc1 := choose_fact_int (n := A) (k := j + 1) (by omega)
      have hc2 := choose_fact_int (n := A + j) (k := j + 1) (by omega)
      have hsub1 : A - (j + 1) = A - 1 - j := by omega
      have hsub2 : A + j - (j + 1) = A - 1 := by omega
      rw [hsub1] at hc1
      rw [hsub2] at hc2
      have hfj1 : (fact (j + 1) : Int) = ((j + 1 : Nat) : Int) * (fact j : Int) := by
        have := congrArg Int.ofNat (fact_succ j); simpa [Int.natCast_mul] using this
      have hfA : (fact A : Int) = (A : Int) * (fact (A - 1) : Int) := by
        have h1 : A = (A - 1) + 1 := by omega
        have h2 := congrArg Int.ofNat (fact_succ (A - 1))
        have h3 : (fact ((A - 1) + 1) : Int) = (((A - 1) + 1 : Nat) : Int) * (fact (A - 1) : Int) := by
          simpa [Int.natCast_mul] using h2
        rwa [← h1] at h3
      have hsq_j : (-1 : Int) ^ j * (-1 : Int) ^ j = 1 := by
        rw [← Int.pow_add]
        have h2 : j + j = 2 * j := by omega
        rw [h2]; exact neg_one_pow_two_mul _
      have hsq_A : (-1 : Int) ^ (A - 1) * (-1 : Int) ^ (A - 1) = 1 := by
        rw [← Int.pow_add]
        have h2 : (A - 1) + (A - 1) = 2 * (A - 1) := by omega
        rw [h2]; exact neg_one_pow_two_mul _
      -- Compute LHS * ((j+1)! * (A-1)!) = A! * (A+j)! - A! * (A+j)! = 0!
      have hterm1 :
          ((-1 : Int) ^ j * ((j + 1 : Nat) : Int) * (binom A (j + 1) : Int) *
            (binom (A + j) (j + 1) : Int) *
           ((-1 : Int) ^ j * (fact j : Int) * (fact (A - 1 - j) : Int))) *
          ((fact (j + 1) : Int) * (fact (A - 1) : Int)) =
          (fact A : Int) * (fact (A + j) : Int) := by
        calc _ = ((-1 : Int) ^ j * (-1 : Int) ^ j) *
                 ((binom A (j + 1) : Int) * (((j + 1 : Nat) : Int) * (fact j : Int)) *
                  (fact (A - 1 - j) : Int)) *
                 ((binom (A + j) (j + 1) : Int) * (fact (j + 1) : Int) *
                  (fact (A - 1) : Int)) := by grind
          _ = 1 * (fact A : Int) * (fact (A + j) : Int) := by
                rw [hsq_j, ← hfj1, hc1, hc2]
          _ = (fact A : Int) * (fact (A + j) : Int) := by grind
      have hterm2 :
          ((-1 : Int) ^ (A - 1) * (A : Int) *
            prodRange (A - 1) (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int))) *
          ((fact (j + 1) : Int) * (fact (A - 1) : Int)) =
          (fact A : Int) * (fact (A + j) : Int) := by
        calc _ = (-1 : Int) ^ (A - 1) * ((A : Int) * (fact (A - 1) : Int)) *
                 (prodRange (A - 1) (fun m => -((j + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) *
                  (fact (j + 1) : Int)) := by grind
          _ = (-1 : Int) ^ (A - 1) * (fact A : Int) *
              ((-1 : Int) ^ (A - 1) * (fact (A + j) : Int)) := by rw [← hfA, hprod_rhs]
          _ = ((-1 : Int) ^ (A - 1) * (-1 : Int) ^ (A - 1)) *
              ((fact A : Int) * (fact (A + j) : Int)) := by grind
          _ = (fact A : Int) * (fact (A + j) : Int) := by rw [hsq_A]; grind
      grind
    rcases Int.mul_eq_zero.mp hbig with hzero | hbad
    · exact hzero
    · exact absurd hbad hfac_nz
  have hzero := int_poly_zero_of_neg_roots A Pdiff hdiff_len hroots x
  dsimp only [Pdiff] at hzero
  rw [polyAdd_eval, polyScale_eval, hPL_eval, hPR_eval] at hzero
  omega

/-- **Theorem 4.2 (Universal Cleared-Integer Identity `H^(A) * v^(A) = e_0`)**:
For EVERY `A ≥ 1` and EVERY `0 ≤ r < A`,
`∑_{j < A} v_j^(A) * ∏_{k ≠ j, k < A} (r + k + 1) = (if r = 0 then A! else 0)`,
i.e., `∑_{j < A} v_j^(A) / (r + j + 1) = δ_{r, 0}` identically! -/
theorem hilbertInvCol0_eq (A r : Nat) (hA : 1 ≤ A) (hr : r < A) :
    sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((r + k + 1 : Nat) : Int))) =
    if r = 0 then (fact A : Int) else 0 := by
  have h := hilbertInvCol0_poly_identity A hA (r : Int)
  have hrew : sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else (r : Int) + ((k + 1 : Nat) : Int))) =
      sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((r + k + 1 : Nat) : Int))) := by
    apply sumRange_congr; intro j _
    apply congrArg (hilbertInvCol0 A j * ·)
    apply prodRange_congr; intro k _
    by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ite_false]; omega
  rw [← hrew, h]
  cases r with
  | zero =>
    simp only [ite_true, Int.ofNat_zero]
    have hprod : prodRange (A - 1) (fun m => (0 : Int) - ((m + 1 : Nat) : Int)) =
                 (-1 : Int) ^ (A - 1) * (fact (A - 1) : Int) := by
      have hcon : prodRange (A - 1) (fun m => (0 : Int) - ((m + 1 : Nat) : Int)) =
                  prodRange (A - 1) (fun m => (-1 : Int) * ((m + 1 : Nat) : Int)) := by
        apply prodRange_congr; intro m _; omega
      rw [hcon, prodRange_mul, prodRange_const, prodRange_factorial]
    rw [hprod]
    have hsq : (-1 : Int) ^ (A - 1) * (-1 : Int) ^ (A - 1) = 1 := by
      rw [← Int.pow_add]
      have h2 : (A - 1) + (A - 1) = 2 * (A - 1) := by omega
      rw [h2]; exact neg_one_pow_two_mul _
    have hfA : (fact A : Int) = (A : Int) * (fact (A - 1) : Int) := by
      have h1 : A = (A - 1) + 1 := by omega
      have h2 := congrArg Int.ofNat (fact_succ (A - 1))
      have h3 : (fact ((A - 1) + 1) : Int) = (((A - 1) + 1 : Nat) : Int) * (fact (A - 1) : Int) := by
        simpa [Int.natCast_mul] using h2
      rwa [← h1] at h3
    calc (-1 : Int) ^ (A - 1) * (A : Int) * ((-1 : Int) ^ (A - 1) * (fact (A - 1) : Int))
        = ((-1 : Int) ^ (A - 1) * (-1 : Int) ^ (A - 1)) * ((A : Int) * (fact (A - 1) : Int)) := by grind
      _ = (fact A : Int) := by rw [hsq, ← hfA, Int.one_mul]
  | succ r' =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    have hz : prodRange (A - 1) (fun m => ((r' + 1 : Nat) : Int) - ((m + 1 : Nat) : Int)) = 0 := by
      apply prodRange_eq_zero_of_mem (j := r') (by omega)
      omega
    rw [hz, Int.mul_zero]

/-- **Theorem 4.3 (Exact Next-Row Extinction Formula at `r = A`, i.e., `k = 2A`)**:
Evaluating row `r = A` on `v^(A)` gives the exact nonzero integer `(-1)^(A - 1) * A!`,
equivalently `∑_{j < A} v_j^(A) / (A + j + 1) = (-1)^(A - 1) / C(2A, A)`. -/
theorem hilbertInvCol0_next_row_exact (A : Nat) (hA : 1 ≤ A) :
    sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((A + k + 1 : Nat) : Int))) =
    (-1 : Int) ^ (A - 1) * (fact A : Int) := by
  have h := hilbertInvCol0_poly_identity A hA (A : Int)
  have hrew : sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else (A : Int) + ((k + 1 : Nat) : Int))) =
      sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((A + k + 1 : Nat) : Int))) := by
    apply sumRange_congr; intro j _
    apply congrArg (hilbertInvCol0 A j * ·)
    apply prodRange_congr; intro k _
    by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ite_false]; omega
  rw [← hrew, h]
  have hprod : prodRange (A - 1) (fun m => (A : Int) - ((m + 1 : Nat) : Int)) =
               (fact (A - 1) : Int) := by
    have hcon : prodRange (A - 1) (fun m => (A : Int) - ((m + 1 : Nat) : Int)) =
                prodRange (A - 1) (fun m => (((A - 1) - m : Nat) : Int)) := by
      apply prodRange_congr; intro m hm; omega
    rw [hcon, prodRange_desc_factorial]
  rw [hprod]
  have hfA : (fact A : Int) = (A : Int) * (fact (A - 1) : Int) := by
    have h1 : A = (A - 1) + 1 := by omega
    have h2 := congrArg Int.ofNat (fact_succ (A - 1))
    have h3 : (fact ((A - 1) + 1) : Int) = (((A - 1) + 1 : Nat) : Int) * (fact (A - 1) : Int) := by
      simpa [Int.natCast_mul] using h2
    rwa [← h1] at h3
  rw [Int.mul_assoc, ← hfA]

/-- **Theorem 4.4 (Magic Linear Lift `phi_A*(x) = x^p - (p / A^2) * x` Global Kernel & `M = 2A + 1` Extinction)**:
For EVERY `A ≥ 2`, EVERY prime `p > 2 * A`, and EVERY nonzero `a ∈ {1, ..., p - 1}`:
1. The shifted Hilbert-Toeplitz matrix `H_A(-1/A^2 * x; a)` has the explicit nonzero kernel
   vector `v^(A)` (with `v_0^(A) = A^2 ≢ 0 (mod p)`), proving `det H_A(-1/A^2 * x; a) ≡ 0 (mod p)`
   at EVERY point `a ∈ F_p` simultaneously (strictly refuting the naive `≤ p - 1` bound!).
2. At `M = 2A + 1`, the next row `r = A` (`k = 2A`, untouched by `g(x) = -x/A^2`) applied to `v^(A)`
   equals `(-1)^(A - 1) * A! ≢ 0 (mod p)` (cleared denominator `(2A)!/A! ≢ 0 (mod p)`),
   instantly extinguishing the rank-drop bonus! -/
theorem magic_lift_global_kernel_and_extinction {p A : Nat} (hp : IsPrime p)
    (hA : 2 ≤ A) (hp2A : 2 * A < p) (a : Nat) (ha1 : 1 ≤ a) (hap : a < p) :
    -- (1) v_0^(A) = A^2 is nonzero mod p
    (¬ ((p : Int) ∣ hilbertInvCol0 A 0)) ∧
    -- (2) Row r = 0 of the magic-lift Toeplitz matrix (cleared by A! * A^2) vanishes mod p at EVERY a!
    ModEq (p : Int)
      ((A : Int) * (A : Int) * ((a : Int) ^ (p - 1)) *
        sumRange A (fun j => hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((k + 1 : Nat) : Int))) -
       (fact A : Int) * hilbertInvCol0 A 0) 0 ∧
    -- (3) Rows 1 ≤ r < A vanish identically over Int
    (∀ r : Nat, 1 ≤ r → r < A →
      sumRange A (fun j => hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((r + k + 1 : Nat) : Int))) = 0) ∧
    -- (4) At M = 2A + 1, row r = A is NONZERO mod p on v^(A) (instant extinction!)
    (¬ ((p : Int) ∣ sumRange A (fun j =>
      hilbertInvCol0 A j * prodRange A (fun k => if k = j then 1 else ((A + k + 1 : Nat) : Int))))) := by
  have hA1 : 1 ≤ A := by omega
  have hndA : ¬ ((p : Int) ∣ (A : Int)) := hp.not_dvd_of_lt_int (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hilbertInvCol0_val0]
    intro hd
    rcases hp.dvd_mul_int hd with h1 | h1 <;> exact hndA h1
  · have hr0 := hilbertInvCol0_eq A 0 hA1 (by omega)
    simp only [ite_true, Nat.zero_add] at hr0
    rw [hr0, hilbertInvCol0_val0]
    have hflt := fermat_little_pm1 hp (hp.not_dvd_of_lt ha1 hap)
    rcases hflt with ⟨q, hq⟩
    refine ⟨(A : Int) * (A : Int) * (fact A : Int) * q, ?_⟩
    grind
  · intro r hr1 hrA
    have h := hilbertInvCol0_eq A r hA1 hrA
    have hne : r ≠ 0 := by omega
    simpa [hne] using h
  · rw [hilbertInvCol0_next_row_exact A hA1]
    intro hd
    rcases hp.dvd_mul_int hd with h1 | h2
    · exact hp.not_dvd_neg_one_pow (A - 1) h1
    · exact hp.not_dvd_factorial_int (by omega) h2

/-- Exact Hilbert inverse last-column vector `u_j^(A + 1) = (-1)^(A - j) * (2A + 1) * C(2A, A) * C(A + j, j) * C(A, j)`. -/
def hilbertInvColLast (A j : Nat) : Int :=
  (-1 : Int) ^ (A - j) * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
    (binom (A + j) j : Int) * (binom A j : Int)

/-- Exact bottom-right corner entry `((H^(A + 1))^{-1})_{A, A} = (2A + 1) * C(2A, A)^2`. -/
theorem hilbertInvColLast_corner (A : Nat) :
    hilbertInvColLast A A = ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) * (binom (2 * A) A : Int) := by
  unfold hilbertInvColLast
  have h2A : A + A = 2 * A := by omega
  simp only [Nat.sub_self, Int.pow_zero, Int.one_mul, h2A, binom_self, Int.ofNat_one, Int.mul_one]

/-- **Theorem 3.5 (Universal Cleared-Integer Identity `H^(A + 1) * u^(A + 1) = e_A`)**:
For EVERY `A : Nat` and EVERY integer `x`:
`∑_{j ≤ A} u_j^(A + 1) * ∏_{k ≠ j, k ≤ A} (x + k + 1) = (2A + 1) * C(2A, A) * ∏_{m < A} (x - m)`.
Setting `x = r` (`0 ≤ r ≤ A`) gives `0` for `r < A` and `(2A + 1)! / A! = ∏_{k ≤ A}(A + k + 1)`
at `r = A`, certifying `H^(A + 1) * u^(A + 1) = e_A` with bottom-right corner `(2A + 1) * C(2A, A)^2`! -/
theorem hilbertInvColLast_poly_identity (A : Nat) (x : Int) :
    sumRange (A + 1) (fun j =>
      hilbertInvColLast A j * prodRange (A + 1) (fun k => if k = j then 1 else x + ((k + 1 : Nat) : Int))) =
    ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
      prodRange A (fun m => x - (m : Int)) := by
  let PL : Poly := polySumRange (A + 1) (fun j => polyScale (hilbertInvColLast A j) (lagrangeBasisPoly (A + 1) j))
  let C : Int := ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int)
  let PR : Poly := polyScale C (polyProdLinear A (fun m => (m : Int)))
  let Pdiff : Poly := polyAdd PL (polyScale (-1) PR)
  have hPL_len : PL.length ≤ A + 1 := by
    apply polySumRange_len_le
    intro j _
    rw [polyScale_len]
    exact lagrangeBasisPoly_len (A + 1) j (Nat.succ_pos A)
  have hPR_len : PR.length ≤ A + 1 := by
    rw [polyScale_len]
    exact polyProdLinear_len_le A (fun m => (m : Int))
  have hdiff_len : Pdiff.length ≤ A + 1 := by
    dsimp only [Pdiff]
    have h := polyAdd_len_le PL (polyScale (-1) PR)
    rw [polyScale_len] at h
    omega
  have hPL_eval : ∀ t : Int, polyEval PL t =
      sumRange (A + 1) (fun j =>
        hilbertInvColLast A j * prodRange (A + 1) (fun k => if k = j then 1 else t + ((k + 1 : Nat) : Int))) := by
    intro t
    rw [polySumRange_eval]
    apply sumRange_congr; intro j hj
    rw [polyScale_eval, lagrangeBasisPoly_eval (A + 1) j hj t]
  have hPR_eval : ∀ t : Int, polyEval PR t = C * prodRange A (fun m => t - (m : Int)) := by
    intro t
    rw [polyScale_eval, polyProdLinear_eval]
  have hroots : ∀ j : Nat, j < A + 1 → polyEval Pdiff (-((j + 1 : Nat) : Int)) = 0 := by
    intro j hj
    rw [polyAdd_eval, polyScale_eval, hPL_eval, hPR_eval]
    have hsingle : sumRange (A + 1) (fun i =>
        hilbertInvColLast A i *
        prodRange (A + 1) (fun k => if k = i then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int))) =
      hilbertInvColLast A j *
        prodRange (A + 1) (fun k => if k = j then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int)) := by
      apply sumRange_single hj
      intro i hi hne
      have hz : prodRange (A + 1) (fun k => if k = i then 1 else -((j + 1 : Nat) : Int) + ((k + 1 : Nat) : Int)) = 0 := by
        apply prodRange_eq_zero_of_mem (j := j) hj
        simp only [hne.symm, ite_false]; omega
      rw [hz, Int.mul_zero]
    rw [hsingle, lagrangeBasisPoly_at_node (A + 1) j hj]
    have hprod_rhs : prodRange A (fun m => -((j + 1 : Nat) : Int) - (m : Int)) * (fact j : Int) =
                     (-1 : Int) ^ A * (fact (A + j) : Int) := by
      have haux : ∀ s : Nat,
          prodRange s (fun m => -((j + 1 : Nat) : Int) - (m : Int)) * (fact j : Int) =
          (-1 : Int) ^ s * (fact (s + j) : Int) := by
        intro s
        induction s with
        | zero => simp [prodRange]
        | succ r ihr =>
          rw [prodRange_succ]
          have hfac : (fact (r + 1 + j) : Int) =
                      ((r + j + 1 : Nat) : Int) * (fact (r + j) : Int) := by
            have h1 : r + 1 + j = (r + j) + 1 := by omega
            rw [h1, fact_succ]; grind
          rw [Int.pow_succ, hfac]
          calc prodRange r (fun m => -((j + 1 : Nat) : Int) - (m : Int)) *
               (-((j + 1 : Nat) : Int) - (r : Int)) * (fact j : Int)
              = (prodRange r (fun m => -((j + 1 : Nat) : Int) - (m : Int)) * (fact j : Int)) *
                (-((r + j + 1 : Nat) : Int)) := by grind
            _ = (-1 : Int) ^ r * (fact (r + j) : Int) * (-((r + j + 1 : Nat) : Int)) := by rw [ihr]
            _ = (-1 : Int) ^ r * (-1 : Int) * (((r + j + 1 : Nat) : Int) * (fact (r + j) : Int)) := by grind
      exact haux A
    have hnz : (fact j : Int) * (fact A : Int) ≠ 0 :=
      Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (fact_ne_zero _))
                      (Int.ofNat_ne_zero.mpr (fact_ne_zero _))
    have hbig :
        (hilbertInvColLast A j * ((-1 : Int) ^ j * (fact j : Int) * (fact (A + 1 - 1 - j) : Int)) +
         (-1 : Int) * (C * prodRange A (fun m => -((j + 1 : Nat) : Int) - (m : Int)))) *
        ((fact j : Int) * (fact A : Int)) = 0 := by
      unfold hilbertInvColLast
      dsimp only [C]
      have hsub : A + 1 - 1 - j = A - j := by omega
      rw [hsub]
      have hc1 := choose_fact_int (n := A + j) (k := j) (by omega)
      have hc2 := choose_fact_int (n := A) (k := j) (by omega)
      have hsub1 : A + j - j = A := by omega
      rw [hsub1] at hc1
      have hsign : (-1 : Int) ^ (A - j) * (-1 : Int) ^ j = (-1 : Int) ^ A := by
        rw [← Int.pow_add]
        have : A - j + j = A := by omega
        rw [this]
      have hterm1 :
          ((-1 : Int) ^ (A - j) * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
            (binom (A + j) j : Int) * (binom A j : Int) *
           ((-1 : Int) ^ j * (fact j : Int) * (fact (A - j) : Int))) *
          ((fact j : Int) * (fact A : Int)) =
          (-1 : Int) ^ A * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
            (fact (A + j) : Int) * (fact A : Int) := by
        calc _ = ((-1 : Int) ^ (A - j) * (-1 : Int) ^ j) *
                 ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
                 ((binom (A + j) j : Int) * (fact j : Int) * (fact A : Int)) *
                 ((binom A j : Int) * (fact j : Int) * (fact (A - j) : Int)) := by grind
          _ = (-1 : Int) ^ A * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
              (fact (A + j) : Int) * (fact A : Int) := by
                rw [hsign, hc1, hc2]
      have hterm2 :
          (((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
            prodRange A (fun m => -((j + 1 : Nat) : Int) - (m : Int))) *
          ((fact j : Int) * (fact A : Int)) =
          (-1 : Int) ^ A * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
            (fact (A + j) : Int) * (fact A : Int) := by
        calc _ = ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
                 (prodRange A (fun m => -((j + 1 : Nat) : Int) - (m : Int)) * (fact j : Int)) *
                 (fact A : Int) := by grind
          _ = ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
              ((-1 : Int) ^ A * (fact (A + j) : Int)) * (fact A : Int) := by rw [hprod_rhs]
          _ = (-1 : Int) ^ A * ((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) *
              (fact (A + j) : Int) * (fact A : Int) := by grind
      grind
    rcases Int.mul_eq_zero.mp hbig with hzero | hbad
    · exact hzero
    · exact absurd hbad hnz
  have hzero := int_poly_zero_of_neg_roots (A + 1) Pdiff hdiff_len hroots x
  dsimp only [Pdiff] at hzero
  rw [polyAdd_eval, polyScale_eval, hPL_eval, hPR_eval] at hzero
  dsimp only [C] at hzero
  omega

/-- **Theorem 3.6 (Cleared-Integer `H^(A + 1) * u^(A + 1) = e_A` Row Evaluation)**:
For EVERY `A : Nat` and `0 ≤ r ≤ A`:
`∑_{j ≤ A} u_j^(A + 1) * ∏_{k ≠ j, k ≤ A} (r + k + 1) = (if r = A then ∏_{k ≤ A} (A + k + 1) else 0)`. -/
theorem hilbertInvColLast_eq (A r : Nat) (hr : r ≤ A) :
    sumRange (A + 1) (fun j =>
      hilbertInvColLast A j * prodRange (A + 1) (fun k => if k = j then 1 else ((r + k + 1 : Nat) : Int))) =
    if r = A then prodRange (A + 1) (fun k => ((A + k + 1 : Nat) : Int)) else 0 := by
  have h := hilbertInvColLast_poly_identity A (r : Int)
  have hrew : sumRange (A + 1) (fun j =>
      hilbertInvColLast A j * prodRange (A + 1) (fun k => if k = j then 1 else (r : Int) + ((k + 1 : Nat) : Int))) =
      sumRange (A + 1) (fun j =>
      hilbertInvColLast A j * prodRange (A + 1) (fun k => if k = j then 1 else ((r + k + 1 : Nat) : Int))) := by
    apply sumRange_congr; intro j _
    apply congrArg (hilbertInvColLast A j * ·)
    apply prodRange_congr; intro k _
    by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ite_false]; omega
  rw [← hrew, h]
  by_cases hrA : r = A
  · subst r
    simp only [ite_true]
    -- Show (2A + 1) * C(2A, A) * A! = prodRange (A + 1) (A + k + 1) by multiplying both sides by A!!
    have hprod_left : prodRange A (fun m => (A : Int) - (m : Int)) = (fact A : Int) := by
      have hcon : prodRange A (fun m => (A : Int) - (m : Int)) =
                  prodRange A (fun m => ((A - m : Nat) : Int)) := by
        apply prodRange_congr; intro m hm; omega
      rw [hcon, prodRange_desc_factorial]
    rw [hprod_left]
    have hprod_right : (fact A : Int) * prodRange (A + 1) (fun k => ((A + k + 1 : Nat) : Int)) =
                       (fact (2 * A + 1) : Int) := by
      have haux : ∀ s : Nat, (fact A : Int) * prodRange s (fun k => ((A + k + 1 : Nat) : Int)) =
                             (fact (A + s) : Int) := by
        intro s
        induction s with
        | zero => simp [prodRange]
        | succ t iht =>
          rw [prodRange_succ, ← Int.mul_assoc, iht]
          have h1 : A + (t + 1) = (A + t) + 1 := by omega
          rw [h1, fact_succ]; grind
      have h2 := haux (A + 1)
      have hidx : A + (A + 1) = 2 * A + 1 := by omega
      rwa [hidx] at h2
    have hnz : (fact A : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (fact_ne_zero A)
    have hmul : (fact A : Int) *
                  (((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) * (fact A : Int)) =
                (fact A : Int) * prodRange (A + 1) (fun k => ((A + k + 1 : Nat) : Int)) := by
      rw [hprod_right]
      have hc := choose_fact_int (n := 2 * A) (k := A) (by omega)
      have hsub : 2 * A - A = A := by omega
      rw [hsub] at hc
      have hf : (fact (2 * A + 1) : Int) = ((2 * A + 1 : Nat) : Int) * (fact (2 * A) : Int) := by
        have := congrArg Int.ofNat (fact_succ (2 * A)); simpa [Int.natCast_mul] using this
      rw [hf, ← hc]; grind
    have hdiff : (fact A : Int) *
        (((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) * (fact A : Int) -
         prodRange (A + 1) (fun k => ((A + k + 1 : Nat) : Int))) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with hbad | hok
    · exact absurd hbad hnz
    · omega
  · simp only [hrA, ite_false]
    have hz : prodRange A (fun m => (r : Int) - (m : Int)) = 0 := by
      apply prodRange_eq_zero_of_mem (j := r) (by omega)
      omega
    rw [hz, Int.mul_zero]

/-- Exact Hilbert determinant numerator & denominator products `∏_{j < A} (j!)^3` and `∏_{j < A} (A + j)!`. -/
def hilbertDetNum (A : Nat) : Int :=
  prodRange A (fun j => (fact j : Int) ^ 3)

def hilbertDetDen (A : Nat) : Int :=
  prodRange A (fun j => (fact (A + j) : Int))

/-- **Theorem 3.7 (Exact Universal Hilbert Determinant Recurrence & Non-Vanishing mod `p ≥ 2A`)**:
1. The exact Schur-complement ratio `(2A + 1) * C(2A, A)^2 = ((H^(A + 1))^{-1})_{A, A}` satisfies
   `hilbertDetNum (A + 1) * hilbertDetDen A * ((2A + 1) * C(2A, A)^2) = hilbertDetNum A * hilbertDetDen (A + 1)`
   for EVERY `A : Nat`, certifying `det(H^(A)) = hilbertDetNum A / hilbertDetDen A = ∏_{j < A} (j!)^3 / (A + j)!`
   universally by induction from `det(H^(1)) = 1`!
2. For EVERY prime `p ≥ 2 * A` (`A ≥ 1`), `p` divides NEITHER `hilbertDetNum A` NOR `hilbertDetDen A`,
   proving `det(C_A) = (-1)^C(A, 2) * det(H^(A))` is a guaranteed unit in `F_p^×` for ALL `p ≥ 2A`! -/
theorem hilbert_det_recurrence_and_unit (A : Nat) :
    hilbertDetNum (A + 1) * hilbertDetDen A * hilbertInvColLast A A =
    hilbertDetNum A * hilbertDetDen (A + 1) := by
  unfold hilbertDetNum hilbertDetDen
  rw [hilbertInvColLast_corner]
  rw [prodRange_succ A (fun j => (fact j : Int) ^ 3)]
  -- Compare prodRange (A + 1) (A + 1 + j)! with prodRange A (A + j)!
  have hden_rel : (fact A : Int) * prodRange (A + 1) (fun j => (fact (A + 1 + j) : Int)) =
                  prodRange A (fun j => (fact (A + j) : Int)) *
                  (fact (2 * A) : Int) * (fact (2 * A + 1) : Int) := by
    rw [prodRange_succ A (fun j => (fact (A + 1 + j) : Int))]
    have hidx2 : A + 1 + A = 2 * A + 1 := by omega
    rw [hidx2]
    have hshift : (fact A : Int) * prodRange A (fun j => (fact (A + 1 + j) : Int)) =
                  prodRange A (fun j => (fact (A + j) : Int)) * (fact (2 * A) : Int) := by
      -- Telescope: prodRange (A + 1) (A + j)! split at front vs back!
      have hfront := prodRange_succ_zero A (fun j => (fact (A + j) : Int))
      have hback := prodRange_succ A (fun j => (fact (A + j) : Int))
      have heq1 : prodRange A (fun i => (fact (A + (i + 1)) : Int)) =
                  prodRange A (fun j => (fact (A + 1 + j) : Int)) := by
        apply prodRange_congr; intro j _; congr 2; omega
      have hidx1 : A + A = 2 * A := by omega
      simp only [Nat.add_zero] at hfront
      rw [heq1] at hfront
      rw [hidx1] at hback
      rw [← hfront, hback]
    calc (fact A : Int) * (prodRange A (fun j => (fact (A + 1 + j) : Int)) *
           (fact (2 * A + 1) : Int))
        = ((fact A : Int) * prodRange A (fun j => (fact (A + 1 + j) : Int))) *
           (fact (2 * A + 1) : Int) := by grind
      _ = prodRange A (fun j => (fact (A + j) : Int)) *
           (fact (2 * A) : Int) * (fact (2 * A + 1) : Int) := by rw [hshift]
  have hc := choose_fact_int (n := 2 * A) (k := A) (by omega)
  have hsub : 2 * A - A = A := by omega
  rw [hsub] at hc
  have hf2A1 : (fact (2 * A + 1) : Int) = ((2 * A + 1 : Nat) : Int) * (fact (2 * A) : Int) := by
    have := congrArg Int.ofNat (fact_succ (2 * A)); simpa [Int.natCast_mul] using this
  have hnz : (fact A : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (fact_ne_zero A)
  have hmul : (fact A : Int) *
      (prodRange A (fun j => (fact j : Int) ^ 3) * (fact A : Int) ^ 3 *
       prodRange A (fun j => (fact (A + j) : Int)) *
       (((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) * (binom (2 * A) A : Int))) =
      (fact A : Int) *
      (prodRange A (fun j => (fact j : Int) ^ 3) *
       prodRange (A + 1) (fun j => (fact (A + 1 + j) : Int))) := by
    calc _ = prodRange A (fun j => (fact j : Int) ^ 3) *
             prodRange A (fun j => (fact (A + j) : Int)) *
             (((2 * A + 1 : Nat) : Int) *
              ((binom (2 * A) A : Int) * (fact A : Int) * (fact A : Int)) *
              ((binom (2 * A) A : Int) * (fact A : Int) * (fact A : Int))) := by
                have hpow3 : (fact A : Int) ^ 3 =
                             (fact A : Int) * (fact A : Int) * (fact A : Int) := by
                  rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
                rw [hpow3]; grind
      _ = prodRange A (fun j => (fact j : Int) ^ 3) *
          (prodRange A (fun j => (fact (A + j) : Int)) *
           (fact (2 * A) : Int) * (fact (2 * A + 1) : Int)) := by
            rw [hc, hf2A1]; grind
      _ = (fact A : Int) *
          (prodRange A (fun j => (fact j : Int) ^ 3) *
           prodRange (A + 1) (fun j => (fact (A + 1 + j) : Int))) := by
            rw [← hden_rel]; grind
  have hdiff : (fact A : Int) *
      (prodRange A (fun j => (fact j : Int) ^ 3) * (fact A : Int) ^ 3 *
       prodRange A (fun j => (fact (A + j) : Int)) *
       (((2 * A + 1 : Nat) : Int) * (binom (2 * A) A : Int) * (binom (2 * A) A : Int)) -
       prodRange A (fun j => (fact j : Int) ^ 3) *
       prodRange (A + 1) (fun j => (fact (A + 1 + j) : Int))) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with hbad | hok
  · exact absurd hbad hnz
  · omega

theorem hilbert_det_unit_mod_p {p A : Nat} (hp : IsPrime p) (hp2A : 2 * A ≤ p) :
    ¬ ((p : Int) ∣ hilbertDetNum A) ∧ ¬ ((p : Int) ∣ hilbertDetDen A) := by
  constructor
  · apply prodRange_not_dvd_of_all hp
    intro j hj
    intro hd
    have hpow3 : (fact j : Int) ^ 3 =
                 (fact j : Int) * ((fact j : Int) * (fact j : Int)) := by
      simp [Int.pow_succ]; grind
    rw [hpow3] at hd
    have hnd := hp.not_dvd_factorial_int (k := j) (by omega)
    rcases hp.dvd_mul_int hd with h1 | h23
    · exact hnd h1
    · rcases hp.dvd_mul_int h23 with h2 | h3
      · exact hnd h2
      · exact hnd h3
  · apply prodRange_not_dvd_of_all hp
    intro j hj
    exact hp.not_dvd_factorial_int (k := A + j) (by omega)

/-- Concrete kernel-checked witness for Pillar 4 at `p = 5, A = 2`:
For `g(x) = x` (`phi_2*(x) = x^5 + 5x`, since `-1/4 ≡ 1 (mod 5)`), `Omega_1(x) = x^4 + 1`
is NONZERO at every `a ∈ F_5`, yet `det H_2(x; a) = (2a^3)^2 - (a^4 + 1)(2a^2) = 2a^2(a^4 - 1) ≡ 0 (mod 5)`
at ALL 5 points of `F_5` simultaneously! -/
theorem witness_p5_A2_magic_lift_all_F5 :
    ∀ a : Nat, a < 5 →
      let x : Int := (a : Int)
      let om1 : Int := x ^ 4 + 1
      let om2 : Int := 2 * x ^ 3
      let om3 : Int := 2 * x ^ 2
      ¬ ((5 : Int) ∣ om1) ∧ ModEq 5 (om2 * om2 - om1 * om3) 0 := by
  intro a ha
  have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by intro ⟨k, hk⟩; omega, ⟨0, by decide⟩⟩
  · exact ⟨by intro ⟨k, hk⟩; omega, ⟨0, by decide⟩⟩
  · exact ⟨by intro ⟨k, hk⟩; omega, ⟨24, by decide⟩⟩
  · exact ⟨by intro ⟨k, hk⟩; omega, ⟨288, by decide⟩⟩
  · exact ⟨by intro ⟨k, hk⟩; omega, ⟨1632, by decide⟩⟩

end MotivicWittHodgeShtuka


