import FiniteFieldsCyclotomy.Arith

/-!
# Polynomials in one variable over a commutative ring

A polynomial is its coefficient function together with the fact that the coefficients vanish from
some index on. Two polynomials are equal exactly when their coefficients agree, so there is only one
form for each polynomial and no trailing zeros to remove.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u v w

/-- A polynomial over `R`. -/
@[ext] structure Poly (R : Type u) [CommRing R] where
  /-- The coefficient of `x^n`. -/
  coeff : Nat → R
  /-- All coefficients from some index on are zero. -/
  fin : ∃ N, ∀ n, N ≤ n → coeff n = 0

namespace Poly

section Defs

variable {R : Type u} [CommRing R]

/-- Drop the constant coefficient and divide by `x`. -/
def tail (f : Nat → R) : Nat → R := fun n => f (n + 1)

/-- The coefficients of a product. -/
def conv (f g : Nat → R) : Nat → R
  | 0 => f 0 * g 0
  | n + 1 => f 0 * g (n + 1) + conv (tail f) g n

/-- All coefficients from `n` on vanish: the degree is smaller than `n`. -/
def DegLt (p : Poly R) (n : Nat) : Prop := ∀ i, n ≤ i → p.coeff i = 0

theorem conv_zero_left {f : Nat → R} (g : Nat → R) (n : Nat) (h : ∀ i, i ≤ n → f i = 0) :
    conv f g n = 0 := by
  induction n generalizing f with
  | zero => rw [conv, h 0 (Nat.le_refl 0), Semiring.zero_mul]
  | succ n ih =>
    rw [conv, h 0 (Nat.zero_le _), ih (f := tail f) fun i hi => h (i + 1) (by omega)]; grind

theorem conv_bound {f g : Nat → R} {N M : Nat} (hf : ∀ n, N ≤ n → f n = 0) (hg : ∀ n, M ≤ n → g n = 0) :
    ∀ n, N + M ≤ n → conv f g n = 0 := by
  induction N generalizing f with
  | zero => exact fun n _ => conv_zero_left g n fun i _ => hf i (Nat.zero_le i)
  | succ N ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [conv, hg (m + 1) (by omega), ih (f := tail f) (fun i hi => hf (i + 1) (by omega)) m (by omega)]
    grind

theorem conv_bound_sharp {f g : Nat → R} {i j : Nat} (hf : ∀ n, i + 1 ≤ n → f n = 0)
    (hg : ∀ n, j + 1 ≤ n → g n = 0) : ∀ n, i + j + 1 ≤ n → conv f g n = 0 := by
  induction i generalizing f with
  | zero =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [conv, hg (m + 1) (by omega), conv_zero_left (f := tail f) _ _ fun k _ => hf (k + 1) (by omega)]
    grind
  | succ i ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [conv, hg (m + 1) (by omega), ih (f := tail f) (fun k hk => hf (k + 1) (by omega)) m (by omega)]
    grind

theorem conv_add_left (f f' g : Nat → R) (n : Nat) :
    conv (fun i => f i + f' i) g n = conv f g n + conv f' g n := by
  induction n generalizing f f' with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have := ih (tail f) (tail f')
    rw [conv, conv, conv, show (tail fun i => f i + f' i) = fun i => tail f i + tail f' i from rfl, this]
    grind

theorem conv_smul_left (c : R) (f g : Nat → R) (n : Nat) :
    conv (fun i => c * f i) g n = c * conv f g n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have := ih (tail f)
    rw [conv, conv, show (tail fun i => c * f i) = fun i => c * tail f i from rfl, this]
    grind

theorem conv_assoc (f g h : Nat → R) (n : Nat) : conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have e : tail (conv f g) = fun i => f 0 * tail g i + conv (tail f) g i := by
      funext i; simp only [tail, conv]
    have := ih (tail f)
    rw [conv, e, conv_add_left (fun i => f 0 * tail g i), conv_smul_left, this]
    simp only [conv]; grind

theorem conv_succ_right (f g : Nat → R) (n : Nat) :
    conv f g (n + 1) = conv f (tail g) n + f (n + 1) * g 0 := by
  induction n generalizing f with
  | zero => simp only [conv, tail]
  | succ n ih =>
    rw [conv, ih (tail f)]
    simp only [conv, tail]; grind

theorem conv_comm (f g : Nat → R) (n : Nat) : conv f g n = conv g f n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih => rw [conv, conv_succ_right, ih]; grind

/-- The constant polynomial. -/
def C (a : R) : Poly R := ⟨fun n => if n = 0 then a else 0, 1, fun n h => by
  have : n ≠ 0 := by omega
  simp [this]⟩

/-- The variable. -/
def X : Poly R := ⟨fun n => if n = 1 then 1 else 0, 2, fun n h => by
  have : n ≠ 1 := by omega
  simp [this]⟩

theorem coeff_C (a : R) (n : Nat) : (C a).coeff n = if n = 0 then a else 0 := rfl
theorem coeff_X (n : Nat) : (X : Poly R).coeff n = if n = 1 then 1 else 0 := rfl

instance : Add (Poly R) := ⟨fun p q => ⟨fun n => p.coeff n + q.coeff n, by
  obtain ⟨N, hN⟩ := p.fin
  obtain ⟨M, hM⟩ := q.fin
  refine ⟨N + M, fun n hn => ?_⟩
  rw [hN n (by omega), hM n (by omega), Semiring.add_zero]⟩⟩

instance : Neg (Poly R) := ⟨fun p => ⟨fun n => -p.coeff n, by
  obtain ⟨N, hN⟩ := p.fin
  exact ⟨N, fun n hn => by rw [hN n hn]; grind⟩⟩⟩

instance : Mul (Poly R) := ⟨fun p q => ⟨conv p.coeff q.coeff, by
  obtain ⟨N, hN⟩ := p.fin
  obtain ⟨M, hM⟩ := q.fin
  exact ⟨N + M, conv_bound hN hM⟩⟩⟩

theorem coeff_add (p q : Poly R) (n : Nat) : (p + q).coeff n = p.coeff n + q.coeff n := rfl
theorem coeff_neg (p : Poly R) (n : Nat) : (-p).coeff n = -p.coeff n := rfl
theorem coeff_mul (p q : Poly R) (n : Nat) : (p * q).coeff n = conv p.coeff q.coeff n := rfl

instance : NatCast (Poly R) := ⟨fun n => C (n : R)⟩
instance : IntCast (Poly R) := ⟨fun n => C (n : R)⟩
instance (n : Nat) : OfNat (Poly R) n := ⟨C (OfNat.ofNat n)⟩

/-- Powers of a polynomial. -/
def npow (p : Poly R) : Nat → Poly R
  | 0 => 1
  | n + 1 => npow p n * p

instance : HPow (Poly R) Nat (Poly R) := ⟨npow⟩

theorem C_add (a b : R) : C (a + b) = C a + C b := by
  ext n; simp only [coeff_add, coeff_C]; split <;> grind

theorem C_neg (a : R) : C (-a) = -C a := by
  ext n; simp only [coeff_neg, coeff_C]; split <;> grind

theorem coeff_C_mul (a : R) (p : Poly R) (n : Nat) : (C a * p).coeff n = a * p.coeff n := by
  rw [coeff_mul]
  cases n with
  | zero => simp [conv, coeff_C]
  | succ n =>
    rw [conv, conv_zero_left _ _ fun i _ => by simp [tail, coeff_C], Semiring.add_zero]
    simp [coeff_C]

theorem one_def : (1 : Poly R) = C 1 := rfl
theorem zero_def : (0 : Poly R) = C 0 := rfl

theorem coeff_zero (n : Nat) : (0 : Poly R).coeff n = 0 := by
  rw [zero_def, coeff_C]; split <;> rfl

theorem poly_mul_comm (p q : Poly R) : p * q = q * p := by ext n; exact conv_comm _ _ n

theorem poly_mul_one (p : Poly R) : p * 1 = p := by
  ext n; rw [poly_mul_comm, one_def, coeff_C_mul, Semiring.one_mul]

theorem poly_zero_mul (p : Poly R) : 0 * p = 0 := by
  ext n; rw [zero_def, coeff_C_mul, Semiring.zero_mul, coeff_C]; split <;> rfl

theorem poly_right_distrib (p q r : Poly R) : (p + q) * r = p * r + q * r := by
  ext n; exact conv_add_left _ _ _ n

/-- Polynomials over a commutative ring form a commutative ring. -/
instance : CommRing (Poly R) where
  nsmul := ⟨fun n p => (n : Poly R) * p⟩
  zsmul := ⟨fun n p => (n : Poly R) * p⟩
  add_zero p := by ext n; rw [coeff_add, coeff_zero, Semiring.add_zero]
  add_comm p q := by ext n; rw [coeff_add, coeff_add, Semiring.add_comm]
  add_assoc p q r := by ext n; simp only [coeff_add, Semiring.add_assoc]
  mul_assoc p q r := by ext n; exact conv_assoc _ _ _ n
  mul_comm := poly_mul_comm
  mul_one := poly_mul_one
  one_mul p := by rw [poly_mul_comm, poly_mul_one]
  left_distrib p q r := by
    rw [poly_mul_comm, poly_right_distrib, poly_mul_comm q, poly_mul_comm r]
  right_distrib := poly_right_distrib
  zero_mul := poly_zero_mul
  mul_zero p := by rw [poly_mul_comm, poly_zero_mul]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show C (OfNat.ofNat (n + 1)) = C (OfNat.ofNat n) + C 1
    rw [← C_add, Semiring.ofNat_succ]
  ofNat_eq_natCast n := by
    show C (OfNat.ofNat n) = C _
    rw [Semiring.ofNat_eq_natCast]
  neg_add_cancel p := by ext n; rw [coeff_add, coeff_neg, coeff_zero]; grind
  sub := fun p q => p + -q
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i p := by
    show C ((-i : Int) : R) * p = -(C (i : R) * p)
    ext n
    rw [coeff_neg, coeff_C_mul, coeff_C_mul, Ring.intCast_neg]; grind
  zsmul_natCast_eq_nsmul n p := by
    show C (((n : Int)) : R) * p = C (n : R) * p
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    show C _ = C _
    rw [Ring.intCast_ofNat]
  intCast_neg i := by
    show C _ = -C _
    rw [← C_neg, Ring.intCast_neg]

theorem coeff_sub (p q : Poly R) (n : Nat) : (p - q).coeff n = p.coeff n - q.coeff n := by
  rw [Ring.sub_eq_add_neg, coeff_add, coeff_neg, ← Ring.sub_eq_add_neg]

theorem C_mul (a b : R) : C (a * b) = C a * C b := by
  ext n; rw [coeff_C_mul, coeff_C, coeff_C]; split
  · rfl
  · rw [Semiring.mul_zero]

/-- The constants as a homomorphism. -/
def constHom (R : Type u) [CommRing R] : Hom R (Poly R) := ⟨C, C_add, C_mul, rfl⟩

theorem natCast_def (n : Nat) : ((n : Nat) : Poly R) = C (n : R) := (constHom R).map_natCast n ▸ rfl

theorem C_inj {a b : R} (h : C a = C b) : a = b := by
  have := congrArg (fun p : Poly R => p.coeff 0) h
  simpa [coeff_C] using this

theorem coeff_X_mul_zero (p : Poly R) : (X * p).coeff 0 = 0 := by
  rw [coeff_mul, conv, coeff_X]; simp [Semiring.zero_mul]

theorem coeff_X_mul_succ (p : Poly R) (n : Nat) : (X * p).coeff (n + 1) = p.coeff n := by
  have e : tail (X : Poly R).coeff = (1 : Poly R).coeff := by
    funext i; simp only [tail, coeff_X, one_def, coeff_C]; simp
  rw [coeff_mul, conv, e, ← coeff_mul, Semiring.one_mul, coeff_X]
  simp [Semiring.zero_mul]; grind

/-- The polynomial without its constant term, divided by `x`. -/
def shift (p : Poly R) : Poly R := ⟨tail p.coeff, by
  obtain ⟨N, hN⟩ := p.fin
  exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩⟩

theorem eq_C_add_X_mul (p : Poly R) : p = C (p.coeff 0) + X * p.shift := by
  ext n
  cases n with
  | zero => rw [coeff_add, coeff_X_mul_zero, coeff_C]; simp [Semiring.add_zero]
  | succ n =>
    rw [coeff_add, coeff_X_mul_succ, coeff_C]
    simp only [shift, tail, Nat.succ_ne_zero, ↓reduceIte]; grind

theorem degLt_zero {p : Poly R} : DegLt p 0 ↔ p = 0 := by
  constructor
  · intro h; ext n; rw [h n (Nat.zero_le n), coeff_zero]
  · rintro rfl n _; exact coeff_zero n

theorem DegLt.shift {p : Poly R} {n : Nat} (h : DegLt p (n + 1)) : DegLt p.shift n :=
  fun i hi => h (i + 1) (by omega)

/-- Induction on polynomials: from `p` to `a + x p`. -/
theorem induction {M : Poly R → Prop} (h0 : M 0) (h1 : ∀ a p, M p → M (C a + X * p)) (p : Poly R) : M p := by
  obtain ⟨N, hN⟩ := p.fin
  induction N generalizing p with
  | zero => rw [degLt_zero.1 hN]; exact h0
  | succ N ih => rw [eq_C_add_X_mul p]; exact h1 _ _ (ih p.shift fun i hi => hN (i + 1) (by omega))

end Defs

/-! ## Evaluation -/

section Eval

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Horner evaluation of the first `n` coefficients. -/
def horner (φ : Hom R S) (x : S) : Nat → (Nat → R) → S
  | 0, _ => 0
  | n + 1, f => φ (f 0) + x * horner φ x n (tail f)

theorem horner_zero (φ : Hom R S) (x : S) (n : Nat) {f : Nat → R} (h : ∀ i, f i = 0) : horner φ x n f = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [horner, h 0, φ.map_zero, ih (f := tail f) fun i => h (i + 1)]; grind

theorem horner_eq (φ : Hom R S) (x : S) {n m : Nat} {f : Nat → R} (hn : ∀ i, n ≤ i → f i = 0)
    (hm : ∀ i, m ≤ i → f i = 0) : horner φ x n f = horner φ x m f := by
  induction n generalizing f m with
  | zero => rw [horner_zero φ x m fun i => hn i (Nat.zero_le i)]; rfl
  | succ n ih =>
    cases m with
    | zero => rw [horner_zero φ x _ fun i => hm i (Nat.zero_le i)]; rfl
    | succ m =>
      rw [horner, horner, ih (m := m) (f := tail f) (fun i hi => hn (i + 1) (by omega))
        fun i hi => hm (i + 1) (by omega)]

/-- The value of a polynomial, with coefficients sent through `φ`. -/
noncomputable def evalFun (φ : Hom R S) (x : S) (p : Poly R) : S := horner φ x p.fin.choose p.coeff

theorem evalFun_eq (φ : Hom R S) (x : S) {p : Poly R} {n : Nat} (h : DegLt p n) :
    evalFun φ x p = horner φ x n p.coeff := horner_eq φ x p.fin.choose_spec h

theorem evalFun_zero (φ : Hom R S) (x : S) : evalFun φ x 0 = 0 := evalFun_eq φ x (degLt_zero.2 rfl)

theorem evalFun_step (φ : Hom R S) (x : S) (a : R) (p : Poly R) :
    evalFun φ x (C a + X * p) = φ a + x * evalFun φ x p := by
  obtain ⟨N, hN⟩ := p.fin
  have h : DegLt (C a + X * p) (N + 1) := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [coeff_add, coeff_X_mul_succ, coeff_C, hN j (by omega)]; simp [Semiring.add_zero]
  rw [evalFun_eq φ x h, evalFun_eq φ x hN, horner]
  have e : tail (C a + X * p).coeff = p.coeff := by
    funext i; rw [tail, coeff_add, coeff_X_mul_succ, coeff_C]; simp only [Nat.succ_ne_zero, ↓reduceIte]; grind
  rw [e, coeff_add, coeff_X_mul_zero, coeff_C]; simp [Semiring.add_zero]

theorem evalFun_add (φ : Hom R S) (x : S) (p q : Poly R) :
    evalFun φ x (p + q) = evalFun φ x p + evalFun φ x q := by
  induction p using induction generalizing q with
  | h0 =>
    have : 0 + q = q := by grind
    rw [evalFun_zero, this]; grind
  | h1 a p ih =>
    rw [eq_C_add_X_mul q]
    have : C a + X * p + (C (q.coeff 0) + X * q.shift) = C (a + q.coeff 0) + X * (p + q.shift) := by
      rw [C_add]; grind
    rw [this, evalFun_step, evalFun_step, evalFun_step, ih, φ.map_add]; grind

theorem evalFun_smul (φ : Hom R S) (x : S) (a : R) (p : Poly R) : evalFun φ x (C a * p) = φ a * evalFun φ x p := by
  induction p using induction with
  | h0 => rw [Semiring.mul_zero, evalFun_zero, Semiring.mul_zero]
  | h1 b p ih =>
    have : C a * (C b + X * p) = C (a * b) + X * (C a * p) := by rw [C_mul]; grind
    rw [this, evalFun_step, evalFun_step, ih, φ.map_mul]; grind

theorem evalFun_mul (φ : Hom R S) (x : S) (p q : Poly R) :
    evalFun φ x (p * q) = evalFun φ x p * evalFun φ x q := by
  induction p using induction with
  | h0 => rw [Semiring.zero_mul, evalFun_zero, Semiring.zero_mul]
  | h1 a p ih =>
    have : (C a + X * p) * q = C a * q + (C 0 + X * (p * q)) := by
      have : (C 0 : Poly R) = 0 := rfl
      rw [this]; grind
    rw [this, evalFun_add, evalFun_smul, evalFun_step, evalFun_step, ih, φ.map_zero]; grind

/-- Evaluation at `x` with coefficients sent through `φ`, as a homomorphism. -/
noncomputable def eval₂ (φ : Hom R S) (x : S) : Hom (Poly R) S where
  toFun := evalFun φ x
  map_add := evalFun_add φ x
  map_mul := evalFun_mul φ x
  map_one := by
    have h := evalFun_step φ x 1 0
    rw [Semiring.mul_zero, Semiring.add_zero, evalFun_zero, Semiring.mul_zero, Semiring.add_zero, φ.map_one] at h
    exact h

theorem eval₂_C (φ : Hom R S) (x : S) (a : R) : eval₂ φ x (C a) = φ a := by
  have h := evalFun_step φ x a 0
  rw [Semiring.mul_zero, Semiring.add_zero, evalFun_zero, Semiring.mul_zero, Semiring.add_zero] at h
  exact h

theorem eval₂_X (φ : Hom R S) (x : S) : eval₂ φ x X = x := by
  have h := evalFun_step φ x 0 1
  have e : C 0 + X * 1 = (X : Poly R) := by
    have : (C 0 : Poly R) = 0 := rfl
    rw [this]; grind
  have h1 : evalFun φ x 1 = 1 := (eval₂ φ x).map_one
  rw [e, φ.map_zero, h1] at h
  exact h.trans (by grind)

/-- Two homomorphisms out of a polynomial ring agree when they agree on constants and on `x`. -/
theorem hom_ext {φ ψ : Hom (Poly R) S} (hC : ∀ a, φ (C a) = ψ (C a)) (hX : φ X = ψ X) (p : Poly R) :
    φ p = ψ p := by
  induction p using induction with
  | h0 => rw [φ.map_zero, ψ.map_zero]
  | h1 a p ih => rw [φ.map_add, ψ.map_add, φ.map_mul, ψ.map_mul, hC, hX, ih]

/-- The value of `p` at `x`. -/
noncomputable def eval (x : R) : Hom (Poly R) R := eval₂ (Hom.id R) x

theorem eval_C (x a : R) : eval x (C a) = a := eval₂_C _ x a
theorem eval_X (x : R) : eval x X = x := eval₂_X _ x

/-- Apply a homomorphism to all coefficients. -/
noncomputable def map (φ : Hom R S) : Hom (Poly R) (Poly S) := eval₂ ((constHom S).comp φ) X

theorem map_C (φ : Hom R S) (a : R) : map φ (C a) = C (φ a) := eval₂_C _ _ a
theorem map_X (φ : Hom R S) : map φ X = X := eval₂_X _ _

theorem coeff_map (φ : Hom R S) (p : Poly R) (n : Nat) : (map φ p).coeff n = φ (p.coeff n) := by
  induction p using induction generalizing n with
  | h0 => rw [Hom.map_zero, coeff_zero, coeff_zero, φ.map_zero]
  | h1 a p ih =>
    rw [Hom.map_add, Hom.map_mul, map_C, map_X, coeff_add, coeff_add]
    cases n with
    | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_C, coeff_C, φ.map_add, φ.map_zero]; simp
    | succ n => rw [coeff_X_mul_succ, coeff_X_mul_succ, coeff_C, coeff_C, φ.map_add, ih]; simp [φ.map_zero]

theorem eval_map (φ : Hom R S) (x : S) (p : Poly R) : eval x (map φ p) = eval₂ φ x p :=
  hom_ext (φ := (eval x).comp (map φ)) (ψ := eval₂ φ x)
    (fun a => by show eval x (map φ (C a)) = _; rw [map_C, eval_C, eval₂_C])
    (by show eval x (map φ X) = _; rw [map_X, eval_X, eval₂_X]) p

theorem hom_eval (φ : Hom R S) (x : R) (p : Poly R) : φ (eval x p) = eval₂ φ (φ x) p :=
  hom_ext (φ := φ.comp (eval x)) (ψ := eval₂ φ (φ x))
    (fun a => by show φ (eval x (C a)) = _; rw [eval_C, eval₂_C])
    (by show φ (eval x X) = _; rw [eval_X, eval₂_X]) p

/-- Substitution of `x^k` for `x`. -/
noncomputable def expand (k : Nat) : Hom (Poly R) (Poly R) := eval₂ (constHom R) (X ^ k)

theorem expand_C (k : Nat) (a : R) : expand k (C a) = C a := eval₂_C _ _ a
theorem expand_X (k : Nat) : expand k (X : Poly R) = X ^ k := eval₂_X _ _

theorem eval_expand (k : Nat) (x : R) (p : Poly R) : eval x (expand k p) = eval (x ^ k) p :=
  hom_ext (φ := (eval x).comp (expand k)) (ψ := eval (x ^ k))
    (fun a => by show eval x (expand k (C a)) = _; rw [expand_C, eval_C, eval_C])
    (by show eval x (expand k X) = _; rw [expand_X, Hom.map_pow, eval_X, eval_X]) p

end Eval

/-! ## Degree -/

section Degree

variable {R : Type u} [CommRing R]

theorem DegLt.mono {p : Poly R} {n m : Nat} (h : DegLt p n) (hm : n ≤ m) : DegLt p m :=
  fun i hi => h i (Nat.le_trans hm hi)

theorem DegLt.add {p q : Poly R} {n : Nat} (hp : DegLt p n) (hq : DegLt q n) : DegLt (p + q) n :=
  fun i hi => by rw [coeff_add, hp i hi, hq i hi, Semiring.add_zero]

theorem DegLt.neg {p : Poly R} {n : Nat} (hp : DegLt p n) : DegLt (-p) n :=
  fun i hi => by rw [coeff_neg, hp i hi]; grind

theorem DegLt.sub {p q : Poly R} {n : Nat} (hp : DegLt p n) (hq : DegLt q n) : DegLt (p - q) n :=
  fun i hi => by rw [coeff_sub, hp i hi, hq i hi]; grind

theorem DegLt.C_mul {p : Poly R} {n : Nat} (a : R) (hp : DegLt p n) : DegLt (C a * p) n :=
  fun i hi => by rw [coeff_C_mul, hp i hi, Semiring.mul_zero]

theorem degLt_C (a : R) : DegLt (C a) 1 := fun i hi => by
  have : i ≠ 0 := by omega
  rw [coeff_C]; simp [this]

theorem eq_C_of_degLt {p : Poly R} (h : DegLt p 1) : p = C (p.coeff 0) := by
  ext n
  rw [coeff_C]
  cases n with
  | zero => rfl
  | succ n => rw [h (n + 1) (by omega)]; simp

/-- The leading coefficient of a product is the product of the leading coefficients. -/
theorem mul_top {p q : Poly R} {i j : Nat} (hp : DegLt p (i + 1)) (hq : DegLt q (j + 1)) :
    (p * q).coeff (i + j) = p.coeff i * q.coeff j ∧ DegLt (p * q) (i + j + 1) := by
  constructor
  · rw [coeff_mul]
    have key : ∀ (f : Nat → R), (∀ n, i + 1 ≤ n → f n = 0) → conv f q.coeff (i + j) = f i * q.coeff j := ?_
    · exact key _ hp
    clear hp
    intro f hp
    induction i generalizing f with
    | zero =>
      rw [Nat.zero_add]
      cases j with
      | zero => rfl
      | succ j => rw [conv, conv_zero_left (f := tail f) _ _ fun i _ => hp (i + 1) (by omega), Semiring.add_zero]
    | succ i ih' =>
      rw [show i + 1 + j = (i + j) + 1 by omega, conv, hq _ (by omega),
        ih' (tail f) fun n hn => hp (n + 1) (by omega)]
      simp only [tail]; grind
  · intro n hn
    exact conv_bound_sharp hp hq n hn

theorem DegLt.mul {p q : Poly R} {i j : Nat} (hp : DegLt p (i + 1)) (hq : DegLt q (j + 1)) :
    DegLt (p * q) (i + j + 1) := (mul_top hp hq).2

/-- `p` is monic of degree `n`. -/
def MonicOf (p : Poly R) (n : Nat) : Prop := p.coeff n = 1 ∧ DegLt p (n + 1)

theorem MonicOf.mul {p q : Poly R} {n m : Nat} (hp : MonicOf p n) (hq : MonicOf q m) :
    MonicOf (p * q) (n + m) := by
  have h := mul_top hp.2 hq.2
  exact ⟨by rw [h.1, hp.1, hq.1, Semiring.mul_one], h.2⟩

theorem monicOf_one : MonicOf (1 : Poly R) 0 := ⟨rfl, degLt_C 1⟩

theorem monicOf_X : MonicOf (X : Poly R) 1 := ⟨rfl, fun i hi => by
  have : i ≠ 1 := by omega
  rw [coeff_X]; simp [this]⟩

theorem MonicOf.pow {p : Poly R} {n : Nat} (hp : MonicOf p n) (k : Nat) : MonicOf (p ^ k) (n * k) := by
  induction k with
  | zero => exact monicOf_one
  | succ k ih => exact ih.mul hp

theorem monicOf_X_pow (n : Nat) : MonicOf (X ^ n : Poly R) n := by
  have := monicOf_X.pow (R := R) n
  rwa [Nat.one_mul] at this

theorem MonicOf.add_low {p q : Poly R} {n : Nat} (hp : MonicOf p n) (hq : DegLt q n) : MonicOf (p + q) n :=
  ⟨by rw [coeff_add, hp.1, hq n (Nat.le_refl n), Semiring.add_zero], hp.2.add (hq.mono (Nat.le_succ n))⟩

theorem monicOf_X_sub_C (a : R) : MonicOf (X - C a) 1 := by
  rw [Ring.sub_eq_add_neg]; exact monicOf_X.add_low (degLt_C a).neg

theorem monicOf_X_pow_sub {n : Nat} {q : Poly R} (hq : DegLt q n) : MonicOf (X ^ n - q) n := by
  rw [Ring.sub_eq_add_neg]; exact (monicOf_X_pow n).add_low hq.neg

theorem monicOf_X_pow_sub_one {n : Nat} (h : 0 < n) : MonicOf (X ^ n - 1 : Poly R) n :=
  monicOf_X_pow_sub ((degLt_C 1).mono h)

theorem monicOf_lprod {ι : Type v} (l : List ι) (f : ι → Poly R) (d : ι → Nat)
    (h : ∀ x, x ∈ l → MonicOf (f x) (d x)) : MonicOf (lprod l f) (lsum l d) := by
  induction l with
  | nil => exact monicOf_one
  | cons a l ih => exact (h a (.head _)).mul (ih fun x hx => h x (.tail _ hx))

/-- The coefficients of a monic polynomial determine its degree. -/
theorem MonicOf.deg_unique (h1 : (1 : R) ≠ 0) {p : Poly R} {n m : Nat} (hn : MonicOf p n) (hm : MonicOf p m) :
    n = m := by
  rcases Nat.lt_trichotomy n m with h | h | h
  · exact absurd (hm.1.symm.trans (hn.2 m h)) h1
  · exact h
  · exact absurd (hn.1.symm.trans (hm.2 n h)) h1

theorem MonicOf.ne_zero (h1 : (1 : R) ≠ 0) {p : Poly R} {n : Nat} (hp : MonicOf p n) : p ≠ 0 := by
  rintro rfl
  exact h1 (hp.1.symm.trans (coeff_zero n))

/-- If `f b` has degree below `n` and `b` is monic of degree `n`, then `f = 0`. -/
theorem eq_zero_of_mul_monic {f b : Poly R} {n : Nat} (hb : MonicOf b n) (h : DegLt (f * b) n) : f = 0 := by
  obtain ⟨N, hN'⟩ := f.fin
  have hN : DegLt f N := hN'
  clear hN'
  induction N with
  | zero => exact degLt_zero.1 hN
  | succ N ih =>
    apply ih
    intro i hi
    by_cases e : i = N
    · subst e
      have := (mul_top hN hb.2).1
      rw [h _ (by omega), hb.1, Semiring.mul_one] at this
      exact this.symm
    · exact hN i (by omega)

/-- Quotient and remainder by a monic polynomial are unique. -/
theorem divMonic_unique {b q r q' r' : Poly R} {n : Nat} (hb : MonicOf b n) (hr : DegLt r n)
    (hr' : DegLt r' n) (h : q * b + r = q' * b + r') : q = q' ∧ r = r' := by
  have e : (q - q') * b = r' - r := by grind
  have hq : q - q' = 0 := eq_zero_of_mul_monic hb (e ▸ hr'.sub hr)
  have hq := eq_of_sub_eq_zero hq
  subst hq
  exact ⟨rfl, by grind⟩

/-- Monic polynomials can be cancelled. -/
theorem mul_monic_cancel {b q q' : Poly R} {n : Nat} (hb : MonicOf b n) (h : q * b = q' * b) : q = q' :=
  (divMonic_unique (r := 0) (r' := 0) hb (fun i _ => coeff_zero i) (fun i _ => coeff_zero i) (by rw [h])).1

/-- Division by a monic polynomial, over every commutative ring. -/
theorem divMonic_exists {b : Poly R} {n : Nat} (hb : MonicOf b n) (a : Poly R) :
    ∃ q r, a = q * b + r ∧ DegLt r n := by
  obtain ⟨N, hN'⟩ := a.fin
  have hN : DegLt a N := hN'
  clear hN'
  induction N generalizing a with
  | zero => exact ⟨0, a, by grind, hN.mono (Nat.zero_le n)⟩
  | succ N ih =>
    by_cases h : N + 1 ≤ n
    · exact ⟨0, a, by grind, hN.mono h⟩
    · have hm : MonicOf (X ^ (N - n) * b) N := by
        have := (monicOf_X_pow (R := R) (N - n)).mul hb
        rwa [Nat.sub_add_cancel (by omega)] at this
      have h1 : DegLt (a - C (a.coeff N) * (X ^ (N - n) * b)) N := by
        intro i hi
        rw [coeff_sub, coeff_C_mul]
        by_cases e : i = N
        · subst e; rw [hm.1]; grind
        · rw [hN i (by omega), hm.2 i (by omega)]; grind
      obtain ⟨q, r, he, hr⟩ := ih _ h1
      exact ⟨q + C (a.coeff N) * X ^ (N - n), r, by grind, hr⟩

end Degree

/-! ## The derivative -/

section Derivative

variable {R : Type u} [CommRing R]

/-- The formal derivative. -/
def deriv (p : Poly R) : Poly R := ⟨fun n => ((n + 1 : Nat) : R) * p.coeff (n + 1), by
  obtain ⟨N, hN⟩ := p.fin
  exact ⟨N, fun n hn => by rw [hN (n + 1) (by omega), Semiring.mul_zero]⟩⟩

theorem coeff_deriv (p : Poly R) (n : Nat) : (deriv p).coeff n = ((n + 1 : Nat) : R) * p.coeff (n + 1) := rfl

theorem deriv_add (p q : Poly R) : deriv (p + q) = deriv p + deriv q := by
  ext n; simp only [coeff_deriv, coeff_add, Semiring.left_distrib]

theorem deriv_C (a : R) : deriv (C a) = 0 := by
  ext n; rw [coeff_deriv, coeff_C, coeff_zero]; simp [Semiring.mul_zero]

theorem deriv_X_mul (p : Poly R) : deriv (X * p) = p + X * deriv p := by
  ext n
  rw [coeff_deriv, coeff_X_mul_succ, coeff_add]
  cases n with
  | zero => rw [coeff_X_mul_zero, Semiring.natCast_add, Semiring.natCast_zero, Semiring.natCast_one]; grind
  | succ n => rw [coeff_X_mul_succ, coeff_deriv, Semiring.natCast_succ (n + 1)]; grind

theorem deriv_C_mul (a : R) (p : Poly R) : deriv (C a * p) = C a * deriv p := by
  ext n; rw [coeff_deriv, coeff_C_mul, coeff_C_mul, coeff_deriv]; grind

/-- The product rule. -/
theorem deriv_mul (p q : Poly R) : deriv (p * q) = deriv p * q + p * deriv q := by
  induction p using induction with
  | h0 =>
    have : deriv (0 : Poly R) = 0 := deriv_C 0
    rw [Semiring.zero_mul, this]; grind
  | h1 a p ih =>
    have : (C a + X * p) * q = C a * q + X * (p * q) := by grind
    rw [this, deriv_add, deriv_C_mul, deriv_X_mul, ih, deriv_add, deriv_C, deriv_X_mul]; grind

theorem deriv_sub (p q : Poly R) : deriv (p - q) = deriv p - deriv q := by
  have := deriv_add (p - q) q
  have e : p - q + q = p := by grind
  rw [e] at this
  rw [this]; grind

theorem deriv_X : deriv (X : Poly R) = 1 := by
  have := deriv_X_mul (1 : Poly R)
  have e : deriv (1 : Poly R) = 0 := deriv_C 1
  rw [e] at this
  rw [Semiring.mul_one] at this
  rw [this]; grind

theorem deriv_X_pow (n : Nat) : deriv (X ^ n : Poly R) = (n : Poly R) * X ^ (n - 1) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul]; exact deriv_C 1
  | succ n ih =>
    rw [Semiring.pow_succ, deriv_mul, ih, deriv_X, Semiring.natCast_succ, Nat.add_sub_cancel]
    cases n with
    | zero => rw [Semiring.natCast_zero]; grind
    | succ n => rw [Nat.add_sub_cancel]; grind

theorem deriv_one : deriv (1 : Poly R) = 0 := deriv_C 1

theorem map_deriv {S : Type v} [CommRing S] (φ : Hom R S) (p : Poly R) : map φ (deriv p) = deriv (map φ p) := by
  ext n; rw [coeff_map, coeff_deriv, coeff_deriv, coeff_map, φ.map_mul, φ.map_natCast]

end Derivative

end Poly

end FiniteFieldsCyclotomy
