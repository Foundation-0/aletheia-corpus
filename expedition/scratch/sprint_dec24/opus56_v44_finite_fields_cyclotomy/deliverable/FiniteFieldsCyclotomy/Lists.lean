import FiniteFieldsCyclotomy.Sharpness

/-!
# Polynomials as lists

Computations use lists of integers with the constant coefficient first. All operations reduce the
coefficients modulo `p`. For `p = 0` the reduction does nothing, so the same functions compute over
the integers and over the field with `p` elements. `toPoly` sends a list to the polynomial it stands
for, and the theorems say that each operation on lists is the operation on polynomials.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u

/-! ## Operations -/

/-- Sum. -/
def ladd (p : Int) : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) % p :: ladd p a b

/-- Multiple by a constant. -/
def lsmul (p c : Int) : List Int → List Int
  | [] => []
  | x :: a => c * x % p :: lsmul p c a

/-- Product. -/
def lmul (p : Int) : List Int → List Int → List Int
  | [], _ => []
  | x :: a, b => match x with
    | .ofNat 0 => 0 :: lmul p a b
    | x => ladd p (lsmul p x b) (0 :: lmul p a b)

/-- Are all coefficients zero modulo `p`? -/
def lzero (p : Int) (a : List Int) : Bool := a.all fun x => x % p == 0

/-- Do two lists stand for the same polynomial? -/
def leq (p : Int) (a b : List Int) : Bool := lzero p (ladd p a (lsmul p (-1) b))

/-- Subtract a multiple of the monic `m` of degree `n` from `s` so that the coefficient of `x^n` vanishes. -/
def lstep (p : Int) (m : List Int) (n : Nat) (s : List Int) : List Int :=
  (ladd p s (lsmul p (-s.getD n 0) m)).take n

/-- Remainder modulo a monic `m` of degree `n`. -/
def lmod (p : Int) (m : List Int) (n : Nat) : List Int → List Int
  | [] => []
  | x :: a => lstep p m n (x :: lmod p m n a)

/-- Product modulo `m`. -/
def mulmod (p : Int) (m : List Int) (n : Nat) (a b : List Int) : List Int := lmod p m n (lmul p a b)

/-- Power modulo `m` by repeated squaring, for exponents below `2^fuel`. -/
def powmod (p : Int) (m : List Int) (n : Nat) (a : List Int) : Nat → Nat → List Int
  | 0, _ => [1]
  | f + 1, e =>
    match e with
    | 0 => [1]
    | e + 1 =>
      let h := powmod p m n a f ((e + 1) / 2)
      let s := mulmod p m n h h
      if (e + 1) % 2 == 1 then mulmod p m n s a else s

/-- The value of the polynomial `f` at the class of `a`, modulo `m`. -/
def evalmod (p : Int) (m : List Int) (n : Nat) (a : List Int) : List Int → List Int
  | [] => []
  | c :: f => ladd p [c] (mulmod p m n a (evalmod p m n a f))

/-- The value of an integer polynomial at an integer. -/
def evalInt (a : Int) : List Int → Int
  | [] => 0
  | c :: f => c + a * evalInt a f

/-- The derivative; `k` is the exponent of the first entry. -/
def lderivFrom (p : Int) (k : Nat) : List Int → List Int
  | [] => []
  | c :: f => (k : Int) * c % p :: lderivFrom p (k + 1) f

/-- The derivative. -/
def lderiv (p : Int) (f : List Int) : List Int := lderivFrom p 1 f.tail

/-- The product of a list of polynomials. -/
def lprodL (p : Int) : List (List Int) → List Int
  | [] => [1]
  | a :: l => lmul p a (lprodL p l)

/-- `x^n - 1`. -/
def xPowSubOne (n : Nat) : List Int := match n with
  | 0 => []
  | n + 1 => (-1) :: (List.replicate n 0 ++ [1])

/-- `x^n - x` for `n ≥ 2`. -/
def xPowSubX (n : Nat) : List Int := 0 :: (-1) :: (List.replicate (n - 2) 0 ++ [1])

/-- All lists of length `d` with entries `0, …, p - 1`. -/
def tuples (p : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | d + 1 => (List.range p).flatMap fun c : Nat => (tuples p d).map fun t => (c : Int) :: t

/-- No monic polynomial of degree between `1` and `n / 2` divides `f`. -/
def irredB (p n : Nat) (f : List Int) : Bool :=
  (List.range' 1 (n / 2)).all fun d => (tuples p d).all fun t => !lzero p (lmod p (t ++ [1]) d f)

/-! ## Meaning -/

section Sound

variable {R : Type u} [CommRing R]

/-- The polynomial that a list stands for. -/
def toPoly (φ : Hom Int R) : List Int → Poly R
  | [] => 0
  | a :: l => C (φ a) + X * toPoly φ l

theorem coeff_toPoly (φ : Hom Int R) (l : List Int) (i : Nat) : (toPoly φ l).coeff i = φ (l.getD i 0) := by
  induction l generalizing i with
  | nil => rw [toPoly, coeff_zero]; simp [φ.map_zero]
  | cons a l ih =>
    rw [toPoly, coeff_add]
    cases i with
    | zero => rw [coeff_X_mul_zero, coeff_C]; simp [Semiring.add_zero]
    | succ i =>
      rw [coeff_X_mul_succ, coeff_C, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]; grind

theorem degLt_toPoly (φ : Hom Int R) {l : List Int} {n : Nat} (h : l.length ≤ n) : DegLt (toPoly φ l) n :=
  fun i hi => by
    rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact φ.map_zero

theorem monicOf_toPoly (φ : Hom Int R) {l : List Int} {n : Nat} (h : l.length = n + 1) (h1 : l.getD n 0 = 1) :
    MonicOf (toPoly φ l) n :=
  ⟨by rw [coeff_toPoly, h1, φ.map_one], degLt_toPoly φ (by omega)⟩

/-- The coefficients are read through `φ`, and `φ c = 0` exactly when `c` is zero modulo `p`. -/
def Reads (φ : Hom Int R) (p : Int) : Prop := ∀ c, φ c = 0 ↔ c % p = 0

theorem Reads.emod {φ : Hom Int R} {p : Int} (h : Reads φ p) (c : Int) : φ (c % p) = φ c := by
  have h1 : φ p = 0 := (h p).2 (Int.emod_self)
  have h2 : c % p = c - p * (c / p) := by have := Int.emod_add_mul_ediv c p; omega
  rw [h2, φ.map_sub, φ.map_mul, h1]; grind

theorem reads_int : Reads (Hom.id Int) 0 := fun c => by rw [Int.emod_zero]; exact Iff.rfl

theorem reads_mod (p : Nat) [IsPrime p] : Reads (modHom p) p := fun c => by
  rw [modHom_eq_zero]; exact ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩

variable {φ : Hom Int R} {p : Int} (h : Reads φ p)
include h

theorem toPoly_ladd (a b : List Int) : toPoly φ (ladd p a b) = toPoly φ a + toPoly φ b := by
  induction a generalizing b with
  | nil => rw [ladd, toPoly]; grind
  | cons x a ih =>
    cases b with
    | nil =>
      have : ladd p (x :: a) [] = x :: a := rfl
      rw [this, toPoly, toPoly, Semiring.add_zero]
    | cons y b => rw [ladd, toPoly, toPoly, toPoly, ih, h.emod, φ.map_add, C_add]; grind

theorem toPoly_lsmul (c : Int) (a : List Int) : toPoly φ (lsmul p c a) = C (φ c) * toPoly φ a := by
  induction a with
  | nil => rw [lsmul, toPoly, Semiring.mul_zero]
  | cons x a ih => rw [lsmul, toPoly, toPoly, ih, h.emod, φ.map_mul, C_mul]; grind

theorem toPoly_lmul (a b : List Int) : toPoly φ (lmul p a b) = toPoly φ a * toPoly φ b := by
  have h0 : (C (φ 0) : Poly R) = 0 := by rw [φ.map_zero]; rfl
  induction a with
  | nil => rw [lmul, toPoly, Semiring.zero_mul]
  | cons x a ih =>
    unfold lmul
    split
    · have e : (Int.ofNat 0) = 0 := rfl
      rw [toPoly, toPoly, ih, e, h0]; grind
    · rw [toPoly_ladd h, toPoly_lsmul h, toPoly, toPoly, ih, h0]; grind

theorem lzero_iff (a : List Int) : lzero p a = true ↔ toPoly φ a = 0 := by
  rw [lzero, List.all_eq_true]
  constructor
  · intro ha
    ext i
    rw [coeff_toPoly, coeff_zero, h]
    by_cases hi : i < a.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact beq_iff_eq.1 (ha _ (List.getElem_mem hi))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Int.zero_emod p
  · intro ha x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h1 := coeff_toPoly φ a i
    rw [ha, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h1
    exact beq_iff_eq.2 ((h _).1 h1.symm)

theorem leq_iff (a b : List Int) : leq p a b = true ↔ toPoly φ a = toPoly φ b := by
  have h1 : (C (φ (-1)) : Poly R) = -1 := by rw [φ.map_neg, φ.map_one, C_neg]; rfl
  rw [leq, lzero_iff h, toPoly_ladd h, toPoly_lsmul h, h1]
  exact ⟨fun e => eq_of_sub_eq_zero (Eq.trans (by grind) e), fun e => by rw [e]; grind⟩

theorem lmod_spec {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a : List Int) :
    (lmod p m n a).length ≤ n ∧ ∃ q, toPoly φ a = q * toPoly φ m + toPoly φ (lmod p m n a) := by
  induction a with
  | nil => exact ⟨Nat.zero_le n, 0, by rw [lmod, toPoly]; grind⟩
  | cons x a ih =>
    obtain ⟨hl, q, hq⟩ := ih
    refine ⟨List.length_take_le _ _, ?_⟩
    rw [lmod, lstep]
    let s := x :: lmod p m n a
    let r := ladd p s (lsmul p (-s.getD n 0) m)
    have h1 : toPoly φ r = toPoly φ s - C (φ (s.getD n 0)) * toPoly φ m := by
      rw [toPoly_ladd h, toPoly_lsmul h, φ.map_neg, C_neg]; grind
    have h2 : toPoly φ (r.take n) = toPoly φ r := by
      ext i
      rw [coeff_toPoly]
      by_cases hi : i < n
      · rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega), h1, coeff_sub,
          coeff_C_mul]
        show φ 0 = _
        rw [φ.map_zero]
        by_cases e : i = n
        · subst e; rw [hm.1, coeff_toPoly]; grind
        · have h3 : DegLt (toPoly φ s) (n + 1) := degLt_toPoly φ (by
            show (x :: lmod p m n a).length ≤ n + 1
            rw [List.length_cons]; omega)
          rw [h3 i (by omega), hm.2 i (by omega)]; grind
    refine ⟨X * q + C (φ (s.getD n 0)), ?_⟩
    show _ = _ + toPoly φ (r.take n)
    rw [h2, h1]
    show C (φ x) + X * toPoly φ a = _ + ((C (φ x) + X * toPoly φ (lmod p m n a)) - _)
    rw [hq]; grind

/-- `m` divides the difference between a polynomial and its remainder. -/
theorem lmod_cls {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a : List Int) :
    Adj.proj (toPoly φ m) (toPoly φ (lmod p m n a)) = Adj.proj (toPoly φ m) (toPoly φ a) := by
  obtain ⟨_, q, hq⟩ := lmod_spec h hm a
  exact Adj.proj_eq.2 ⟨-q, by rw [hq]; grind⟩

theorem lmod_zero_iff {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a : List Int) :
    lzero p (lmod p m n a) = true ↔ toPoly φ m ∣ toPoly φ a := by
  obtain ⟨hl, q, hq⟩ := lmod_spec h hm a
  rw [lzero_iff h]
  constructor
  · intro e; exact ⟨q, by rw [hq, e]; grind⟩
  · rintro ⟨c, hc⟩
    exact (divMonic_unique (q := q) (q' := c) (r' := 0) hm (degLt_toPoly φ hl) (fun i _ => coeff_zero i)
      (by rw [← hq, hc]; grind)).2

theorem mulmod_cls {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a b : List Int) :
    Adj.proj (toPoly φ m) (toPoly φ (mulmod p m n a b)) =
      Adj.proj (toPoly φ m) (toPoly φ a) * Adj.proj (toPoly φ m) (toPoly φ b) := by
  rw [mulmod, lmod_cls h hm, toPoly_lmul h, Hom.map_mul]

omit h in
theorem toPoly_one : toPoly φ [1] = 1 := by
  rw [toPoly, toPoly, φ.map_one, Semiring.mul_zero, Semiring.add_zero]; rfl

theorem powmod_cls {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a : List Int) :
    ∀ f e, e < 2 ^ f → Adj.proj (toPoly φ m) (toPoly φ (powmod p m n a f e)) =
      Adj.proj (toPoly φ m) (toPoly φ a) ^ e := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by rw [Nat.pow_zero] at he; omega
    subst this
    rw [powmod, toPoly_one, Hom.map_one, Semiring.pow_zero]
  | succ f ih =>
    intro e he
    cases e with
    | zero => rw [powmod, toPoly_one, Hom.map_one, Semiring.pow_zero]
    | succ e =>
      rw [Nat.pow_succ] at he
      have h1 := ih ((e + 1) / 2) (by omega)
      rw [powmod]
      by_cases hb : (e + 1) % 2 = 1
      · simp only [hb, BEq.rfl, ↓reduceIte]
        rw [mulmod_cls h hm, mulmod_cls h hm, h1, ← Semiring.pow_add, ← Semiring.pow_succ]
        congr 1; omega
      · have hb' : ((e + 1) % 2 == 1) = false := beq_eq_false_iff_ne.2 hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        rw [mulmod_cls h hm, h1, ← Semiring.pow_add]
        congr 1; omega

theorem evalmod_cls {m : List Int} {n : Nat} (hm : MonicOf (toPoly φ m) n) (a f : List Int) :
    Adj.proj (toPoly φ m) (toPoly φ (evalmod p m n a f)) =
      eval₂ (Adj.embed (toPoly φ m)) (Adj.proj (toPoly φ m) (toPoly φ a)) (toPoly φ f) := by
  induction f with
  | nil => rw [evalmod, toPoly, Hom.map_zero, Hom.map_zero]
  | cons c f ih =>
    rw [evalmod, toPoly_ladd h, Hom.map_add, mulmod_cls h hm, ih]
    conv => rhs; rw [toPoly, Hom.map_add, Hom.map_mul, eval₂_C, eval₂_X]
    congr 1
    show Adj.proj _ (C (φ c) + X * 0) = Adj.proj _ (C (φ c))
    rw [Semiring.mul_zero, Semiring.add_zero]

omit h in
theorem evalInt_eq (a : Int) (f : List Int) : evalInt a f = eval a (toPoly (Hom.id Int) f) := by
  induction f with
  | nil => rw [evalInt, toPoly, Hom.map_zero]
  | cons c f ih => rw [evalInt, toPoly, Hom.map_add, Hom.map_mul, eval_C, eval_X, ih]; rfl

theorem coeff_lderivFrom (k : Nat) (f : List Int) (i : Nat) :
    (toPoly φ (lderivFrom p k f)).coeff i = ((k + i : Nat) : R) * (toPoly φ f).coeff i := by
  induction f generalizing k i with
  | nil => rw [lderivFrom, toPoly, coeff_zero, Semiring.mul_zero]
  | cons c f ih =>
    rw [lderivFrom, toPoly, toPoly, coeff_add, coeff_add]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_C, coeff_C, h.emod, φ.map_mul]
      have : φ (k : Int) = (k : R) := φ.map_natCast k
      rw [this]; simp only [↓reduceIte, Nat.add_zero]; grind
    | succ i =>
      rw [coeff_X_mul_succ, coeff_X_mul_succ, ih, coeff_C, coeff_C, show k + 1 + i = k + (i + 1) by omega]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; grind

theorem toPoly_lderiv (f : List Int) : toPoly φ (lderiv p f) = deriv (toPoly φ f) := by
  ext i
  rw [lderiv, coeff_lderivFrom h, coeff_deriv, coeff_toPoly, coeff_toPoly, Nat.add_comm 1 i]
  cases f with
  | nil => rfl
  | cons c f => rfl

theorem toPoly_lprodL (l : List (List Int)) : toPoly φ (lprodL p l) = lprod l (toPoly φ) := by
  induction l with
  | nil => exact toPoly_one
  | cons a l ih => rw [lprodL, toPoly_lmul h, ih, lprod_cons]

omit h in
theorem toPoly_append_one (l : List Int) : toPoly φ (l ++ [1]) = toPoly φ l + X ^ l.length := by
  induction l with
  | nil => rw [List.nil_append, toPoly_one, toPoly]; show (1 : Poly R) = 0 + 1; grind
  | cons a l ih => rw [List.cons_append, toPoly, ih, toPoly, List.length_cons]; grind

omit h in
theorem toPoly_replicate (n : Nat) : toPoly φ (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, toPoly, ih, φ.map_zero, Semiring.mul_zero, Semiring.add_zero]; rfl

omit h in
theorem toPoly_xPowSubOne (n : Nat) : toPoly φ (xPowSubOne n) = X ^ n - 1 := by
  cases n with
  | zero => rw [xPowSubOne, toPoly]; grind
  | succ n =>
    have h1 : (C (φ (-1)) : Poly R) = -1 := by rw [φ.map_neg, φ.map_one, C_neg]; rfl
    rw [xPowSubOne, toPoly, toPoly_append_one, toPoly_replicate, List.length_replicate, h1]; grind

omit h in
theorem toPoly_xPowSubX {n : Nat} (hn : 2 ≤ n) : toPoly φ (xPowSubX n) = X ^ n - X := by
  have h1 : (C (φ (-1)) : Poly R) = -1 := by rw [φ.map_neg, φ.map_one, C_neg]; rfl
  have h0 : (C (φ 0) : Poly R) = 0 := by rw [φ.map_zero]; rfl
  rw [xPowSubX, toPoly, toPoly, toPoly_append_one, toPoly_replicate, List.length_replicate, h1, h0]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]; grind

end Sound

/-! ## Irreducibility by trial division -/

section Irreducible

variable {p : Nat} [IsPrime p]

theorem modHom_fin (a : Fin p) : modHom p (a.1 : Int) = a := by
  show ((a.1 : Int) : Fin p) = a
  rw [Ring.intCast_natCast]
  exact Fin.ext (Nat.mod_eq_of_lt a.2)

theorem exists_tuple (d : Nat) (f : Poly (Fin p)) (hf : DegLt f d) :
    ∃ t, t ∈ tuples p d ∧ t.length = d ∧ toPoly (modHom p) t = f := by
  induction d generalizing f with
  | zero => exact ⟨[], .head _, rfl, (degLt_zero.1 hf).symm⟩
  | succ d ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih f.shift hf.shift
    refine ⟨((f.coeff 0).1 : Int) :: t, ?_, by rw [List.length_cons, h2], ?_⟩
    · rw [tuples, List.mem_flatMap]
      exact ⟨_, List.mem_range.2 (f.coeff 0).2, List.mem_map.2 ⟨t, h1, rfl⟩⟩
    · rw [toPoly, h3, modHom_fin, ← eq_C_add_X_mul]

/-- **Trial division proves irreducibility.** -/
theorem irredB_sound {n : Nat} {f : List Int} (hn : 1 ≤ n) (hf : MonicOf (toPoly (modHom p) f) n)
    (h : irredB p n f = true) : Irred (toPoly (modHom p) f) := by
  have hf0 := hf.ne_zero DivRing.one_ne_zero
  have key : ∀ a, Monic a → 1 ≤ deg a → deg a ≤ n / 2 → ¬ a ∣ toPoly (modHom p) f := by
    intro a ⟨m, ha⟩ h1 h2 hd
    rw [ha.deg_eq] at h1 h2
    have h3 : DegLt (a - X ^ m) m := fun i hi => by
      rw [coeff_sub]
      by_cases e : i = m
      · subst e; rw [ha.1, (monicOf_X_pow i).1]; grind
      · rw [ha.2 i (by omega), (monicOf_X_pow m).2 i (by omega)]; grind
    obtain ⟨t, ht, hl, e⟩ := exists_tuple m _ h3
    have h4 : toPoly (modHom p) (t ++ [1]) = a := by rw [toPoly_append_one, e, hl]; grind
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 h m (List.mem_range'_1.2 (by omega))) t ht
    rw [Bool.not_eq_true', Bool.eq_false_iff] at h5
    exact h5 ((lmod_zero_iff (reads_mod p) (h4 ▸ ha) f).2 (h4 ▸ hd))
  refine ⟨fun h1 => ?_, fun a b e => ?_⟩
  · have := (degLt_iff.1 h1).resolve_left hf0
    rw [hf.deg_eq] at this; omega
  · apply Classical.byContradiction
    intro hab
    obtain ⟨a', b', ma, mb, e', da, db⟩ := monic_factors ⟨n, hf⟩ e
    have ha0 : a' ≠ 0 := by rintro rfl; exact hf0 (e'.trans (Semiring.zero_mul b'))
    have hb0 : b' ≠ 0 := by rintro rfl; exact hf0 (e'.trans (Semiring.mul_zero a'))
    have hd := deg_mul ha0 hb0
    rw [← e', hf.deg_eq] at hd
    have h1 : 1 ≤ deg a' := by
      rw [da]
      exact Nat.pos_of_ne_zero fun h => hab (.inl (degLt_iff.2 (.inr (by omega))))
    have h2 : 1 ≤ deg b' := by
      rw [db]
      exact Nat.pos_of_ne_zero fun h => hab (.inr (degLt_iff.2 (.inr (by omega))))
    by_cases h3 : deg a' ≤ n / 2
    · exact key a' ma h1 h3 (e' ▸ dvd_mul_right a' b')
    · exact key b' mb h2 (by omega) (e' ▸ dvd_mul_left b' a')

end Irreducible

/-! ## Primality and prime divisors -/

/-- Primality by trial division. -/
def primeB (n : Nat) : Bool := decide (2 ≤ n) && (List.range' 2 (n - 2)).all fun d => n % d != 0

theorem primeB_iff (n : Nat) : primeB n = true ↔ Prime n := by
  rw [primeB, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have h3 := Nat.le_of_dvd (by omega) hd
    have h4 := Nat.pos_of_dvd_of_pos hd (by omega)
    apply Classical.byContradiction
    intro hn
    have := h d (List.mem_range'_1.2 (by omega))
    rw [bne_iff_ne] at this
    exact this (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    refine ⟨hp.1, fun d hd => bne_iff_ne.2 fun h => ?_⟩
    have hd := List.mem_range'_1.1 hd
    have := hp.2 d (Nat.dvd_of_mod_eq_zero h)
    omega

/-- The prime divisors of `n` in increasing order. -/
def primeDivs (n : Nat) : List Nat := (List.range' 1 n).filter fun d => n % d == 0 && primeB d

theorem mem_primeDivs {n d : Nat} (hn : 0 < n) : d ∈ primeDivs n ↔ d ∣ n ∧ Prime d := by
  rw [primeDivs, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq, primeB_iff,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · exact And.right
  · intro h
    have := Nat.le_of_dvd hn h.1
    have := h.2.pos
    exact ⟨by omega, h⟩

/-- If `a^m = 1` and `a^(m/r) ≠ 1` for every prime `r ∣ m`, then `a` has order `m`. -/
theorem isOrder_of_primes {R : Type u} [Ring R] {a : R} {m : Nat} (hm : 0 < m) (h1 : a ^ m = 1)
    (h : ∀ r, Prime r → r ∣ m → a ^ (m / r) ≠ 1) : IsOrder a m := by
  obtain ⟨d, hd⟩ := exists_order hm h1
  obtain ⟨k, rfl⟩ := (hd.pow_eq_one_iff m).1 h1
  by_cases hk : k = 1
  · subst hk; rw [Nat.mul_one]; exact hd
  · have : k ≠ 0 := by rintro rfl; exact absurd hm (Nat.lt_irrefl 0)
    obtain ⟨r, hr, j, rfl⟩ := exists_prime_dvd (n := k) (by omega)
    refine absurd ?_ (h r hr ⟨d * j, by grind⟩)
    rw [show d * (r * j) / r = d * j by rw [Nat.mul_left_comm]; exact Nat.mul_div_cancel_left _ hr.pos,
      pow_mul_eq, hd.2.1, one_pow_eq]

/-! ## Cyclotomic polynomials by prime steps -/

/-- Substitution of `x^p` for `x`. -/
def lexpand (p : Nat) : List Int → List Int
  | [] => []
  | c :: f => c :: (List.replicate (p - 1) 0 ++ lexpand p f)

theorem toPoly_append_zeros (k : Nat) (f : List Int) :
    toPoly (Hom.id Int) (List.replicate k 0 ++ f) = X ^ k * toPoly (Hom.id Int) f := by
  have h0 : (C (Hom.id Int 0) : Poly Int) = 0 := rfl
  induction k with
  | zero => rw [Semiring.pow_zero, Semiring.one_mul]; rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, toPoly, ih, h0]; grind

theorem toPoly_lexpand {p : Nat} (hp : 0 < p) (f : List Int) :
    toPoly (Hom.id Int) (lexpand p f) = expand p (toPoly (Hom.id Int) f) := by
  induction f with
  | nil => rw [lexpand, toPoly, Hom.map_zero]
  | cons c f ih =>
    rw [lexpand, toPoly, toPoly_append_zeros, ih, toPoly, Hom.map_add, Hom.map_mul, expand_C, expand_X]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]; grind

/-- Does the entry `T d` agree with the entry `T (d / p)`, for the largest prime `p ∣ d`? The rule is
`Φ_m(x^p) = Φ_{pm}(x)` for `p ∣ m` and `Φ_m(x^p) = Φ_{pm}(x) Φ_m(x)` otherwise. -/
def cycOk (T : Nat → List Int) (d : Nat) : Bool :=
  match (primeDivs d).getLast? with
  | none => leq 0 (T d) [-1, 1]
  | some p =>
    if d / p % p == 0 then leq 0 (T d) (lexpand p (T (d / p)))
    else leq 0 (lmul 0 (T (d / p)) (T d)) (lexpand p (T (d / p)))

theorem cycOk_sound {T : Nat → List Int} {S : Nat → Prop} (hS : ∀ d e, S d → e ∣ d → S e) (h0 : ∀ d, S d → 0 < d)
    (h : ∀ d, S d → cycOk T d = true) : ∀ d, S d → Phi d = toPoly (Hom.id Int) (T d) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro hd
    have h1 := h d hd
    have hd0 := h0 d hd
    rw [cycOk] at h1
    split at h1
    · rename_i hp
      have hd1 : d = 1 := by
        apply Classical.byContradiction
        intro hne
        obtain ⟨p, hp', hpd⟩ := exists_prime_dvd (n := d) (by omega)
        have := (mem_primeDivs hd0).2 ⟨hpd, hp'⟩
        rw [List.getLast?_eq_none_iff.1 hp] at this
        cases this
      subst hd1
      rw [(leq_iff reads_int _ _).1 h1, Phi_one, toPoly, toPoly, toPoly]
      have e1 : (C (Hom.id Int (-1)) : Poly Int) = -1 := C_neg 1
      have e2 : (C (Hom.id Int 1) : Poly Int) = 1 := rfl
      rw [e1, e2]; grind
    · rename_i p hp
      obtain ⟨⟨m, rfl⟩, hpr⟩ := (mem_primeDivs hd0).1 (List.mem_of_getLast? hp)
      have hm := Nat.pos_of_mul_pos_left hd0
      have hlt : m < p * m := by have := Nat.mul_le_mul_right m hpr.1; omega
      have h2 := ih m hlt (hS _ _ hd (Nat.dvd_mul_left m p))
      have h3 := Phi_prime_mul hpr m hm
      rw [Nat.mul_div_cancel_left m hpr.pos] at h1
      by_cases hpm : p ∣ m
      · simp only [Nat.mod_eq_zero_of_dvd hpm, BEq.rfl, ↓reduceIte, leq_iff reads_int, toPoly_lexpand hpr.pos] at h1
        simp only [hpm, ↓reduceIte, Semiring.mul_one] at h3
        rw [h1, ← h2, h3]
      · have : (m % p == 0) = false := beq_eq_false_iff_ne.2 fun h => hpm (Nat.dvd_of_mod_eq_zero h)
        simp only [this, Bool.false_eq_true, ↓reduceIte, leq_iff reads_int, toPoly_lexpand hpr.pos,
          toPoly_lmul reads_int] at h1
        simp only [hpm, ↓reduceIte] at h3
        rw [← h2, h3, CommSemiring.mul_comm] at h1
        exact (mul_monic_cancel (Phi_monic hm) h1).symm

/-! ## The Möbius function -/

/-- The Möbius function by removing prime factors. -/
def mobiusB : Nat → Nat → Int
  | 0, _ => 1
  | f + 1, n => match primeDivs n with
    | [] => 1
    | p :: _ => if n / p % p == 0 then 0 else -mobiusB f (n / p)

theorem mobiusB_eq : ∀ f n, 0 < n → n < 2 ^ f → mobiusB f n = mobius n := by
  intro f
  induction f with
  | zero => intro n h h'; rw [Nat.pow_zero] at h'; omega
  | succ f ih =>
    intro n hn hf
    rw [mobiusB]
    split
    · rename_i h
      have : n = 1 := by
        apply Classical.byContradiction
        intro h1
        obtain ⟨p, hp, hd⟩ := exists_prime_dvd (n := n) (by omega)
        have := (mem_primeDivs hn).2 ⟨hd, hp⟩
        rw [h] at this
        cases this
      rw [this, mobius_one]
    · rename_i p l h
      obtain ⟨⟨m, rfl⟩, hp⟩ := (mem_primeDivs hn).1 (h ▸ List.mem_cons_self)
      have hm := Nat.pos_of_mul_pos_left hn
      rw [Nat.mul_div_cancel_left m hp.pos, mobius_prime_mul hp m hm]
      have hlt : m < 2 ^ f := by
        have := Nat.mul_le_mul_right m hp.1
        rw [Nat.pow_succ] at hf; omega
      by_cases hd : p ∣ m
      · simp only [hd, Nat.mod_eq_zero_of_dvd hd, BEq.rfl, ↓reduceIte]
      · have : (m % p == 0) = false := beq_eq_false_iff_ne.2 fun h => hd (Nat.dvd_of_mod_eq_zero h)
        simp only [hd, this, Bool.false_eq_true, ↓reduceIte, ih m hm hlt]

end FiniteFieldsCyclotomy
