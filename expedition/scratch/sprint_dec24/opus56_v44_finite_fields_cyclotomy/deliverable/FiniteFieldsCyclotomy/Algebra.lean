/-!
# Division rings, fields, ring homomorphisms, finite sums and products

The ring classes are the ones of the Lean core library (`Lean.Grind.Ring`, `Lean.Grind.CommRing`),
so `grind` normalises ring expressions. Division rings and fields are defined here.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u v w

attribute [scoped instance 50] Semiring.natCast Ring.intCast

/-- A division ring: a ring with `1 ≠ 0` in which every nonzero element has a right inverse. The
inverse is then two-sided. The product need not commute. -/
class DivRing (D : Type u) extends Ring D, Inv D where
  /-- The ring is not trivial. -/
  one_ne_zero : (1 : D) ≠ 0
  /-- Nonzero elements have right inverses. -/
  mul_inv : ∀ a : D, a ≠ 0 → a * a⁻¹ = 1

/-- A field: a commutative division ring. -/
class Fld (F : Type u) extends CommRing F, DivRing F

/-- The rational numbers form a field. -/
instance : Fld Rat where
  one_ne_zero := by decide
  mul_inv a h := Field.mul_inv_cancel h

section Ring

variable {R : Type u} [Ring R]

theorem add_right_inj_of {a b c : R} (h : a + b = a + c) : b = c := by
  have : b = -a + (a + b) := by grind
  rw [this, h]; grind

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have : a = (a - b) + b := by grind
  rw [this, h]; grind

theorem one_pow_eq (n : Nat) : (1 : R) ^ n = 1 := Semiring.one_pow n

theorem pow_mul_eq (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem zero_pow_eq {n : Nat} (h : 0 < n) : (0 : R) ^ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Semiring.pow_succ, Semiring.mul_zero]

end Ring

section DivRing

variable {D : Type u} [DivRing D]

/-- A division ring has no zero divisors. -/
theorem mul_eq_zero_or {a b : D} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  apply Classical.byContradiction
  intro hn
  have ha : a ≠ 0 := fun e => hn (.inl e)
  have hb : b ≠ 0 := fun e => hn (.inr e)
  have h1 := DivRing.mul_inv a ha
  have h2 := DivRing.mul_inv b hb
  have : a * b * b⁻¹ * a⁻¹ = 1 := by
    rw [Semiring.mul_assoc a, h2, Semiring.mul_one, h1]
  rw [h, Semiring.zero_mul, Semiring.zero_mul] at this
  exact DivRing.one_ne_zero this.symm

theorem mul_ne_zero {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (mul_eq_zero_or h).elim ha hb

theorem mul_left_cancel {a b c : D} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have : a * (b - c) = 0 := by
    have : a * (b - c) = a * b - a * c := by grind
    rw [this, h]; grind
  exact eq_of_sub_eq_zero ((mul_eq_zero_or this).resolve_left ha)

theorem mul_right_cancel {a b c : D} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  have : (b - c) * a = 0 := by
    have : (b - c) * a = b * a - c * a := by grind
    rw [this, h]; grind
  exact eq_of_sub_eq_zero ((mul_eq_zero_or this).resolve_right ha)

theorem inv_ne_zero {a : D} (h : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro e
  have := DivRing.mul_inv a h
  rw [e, Semiring.mul_zero] at this
  exact DivRing.one_ne_zero this.symm

/-- The inverse is also a left inverse. -/
theorem inv_mul {a : D} (h : a ≠ 0) : a⁻¹ * a = 1 := by
  apply mul_left_cancel h
  rw [← Semiring.mul_assoc, DivRing.mul_inv a h, Semiring.mul_one, Semiring.one_mul]

theorem eq_inv_of_mul {a b : D} (h : a * b = 1) : b = a⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Semiring.zero_mul] at h
    exact DivRing.one_ne_zero h.symm
  exact mul_left_cancel ha (h.trans (DivRing.mul_inv a ha).symm)

theorem pow_ne_zero {a : D} (h : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact DivRing.one_ne_zero
  | succ n ih => rw [Semiring.pow_succ]; exact mul_ne_zero ih h

end DivRing

/-! ## Homomorphisms -/

/-- A homomorphism of rings with one. -/
structure Hom (R : Type u) (S : Type v) [Ring R] [Ring S] where
  /-- The map. -/
  toFun : R → S
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_one : toFun 1 = 1

instance {R : Type u} {S : Type v} [Ring R] [Ring S] : CoeFun (Hom R S) fun _ => R → S := ⟨Hom.toFun⟩

namespace Hom

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T] (φ : Hom R S)

theorem map_zero : φ 0 = 0 := by
  have h := φ.map_add 0 0
  rw [Semiring.add_zero] at h
  have : φ 0 + φ 0 = φ 0 + 0 := by rw [← h, Semiring.add_zero]
  exact add_right_inj_of this

theorem map_neg (a : R) : φ (-a) = -φ a := by
  have h := φ.map_add a (-a)
  have e : a + -a = 0 := by grind
  rw [e, φ.map_zero] at h
  have : -φ a = -φ a + (φ a + φ (-a)) := by rw [← h]; grind
  rw [this]; grind

theorem map_sub (a b : R) : φ (a - b) = φ a - φ b := by
  rw [Ring.sub_eq_add_neg, φ.map_add, φ.map_neg, ← Ring.sub_eq_add_neg]

theorem map_pow (a : R) (n : Nat) : φ (a ^ n) = φ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, φ.map_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, φ.map_mul, ih]

theorem map_natCast (n : Nat) : φ (n : R) = (n : S) := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.natCast_zero, φ.map_zero]
  | succ n ih => rw [Semiring.natCast_succ, Semiring.natCast_succ, φ.map_add, ih, φ.map_one]

/-- The identity. -/
def id (R : Type u) [Ring R] : Hom R R := ⟨fun a => a, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

/-- Composition: first `φ`, then `ψ`. -/
def comp (ψ : Hom S T) (φ : Hom R S) : Hom R T :=
  ⟨fun a => ψ (φ a), fun a b => by rw [φ.map_add, ψ.map_add], fun a b => by rw [φ.map_mul, ψ.map_mul],
    by rw [φ.map_one, ψ.map_one]⟩

/-- A homomorphism out of a division ring is injective. -/
theorem injective {D : Type u} {S : Type v} [DivRing D] [Ring S] (φ : Hom D S) (hS : (1 : S) ≠ 0)
    {a b : D} (h : φ a = φ b) : a = b := by
  apply Classical.byContradiction
  intro hn
  have hd : a - b ≠ 0 := fun e => hn (eq_of_sub_eq_zero e)
  have h1 := φ.map_mul (a - b) (a - b)⁻¹
  rw [DivRing.mul_inv _ hd, φ.map_one, φ.map_sub, h] at h1
  apply hS
  rw [h1]; grind

end Hom

/-- Two rings are isomorphic: there is a bijective homomorphism. -/
def Isomorphic (R : Type u) (S : Type v) [Ring R] [Ring S] : Prop :=
  ∃ φ : Hom R S, (∀ a b, φ a = φ b → a = b) ∧ ∀ s, ∃ r, φ r = s

/-! ## Sums and products over lists -/

section Big

variable {ι : Type u} {κ : Type v} {R : Type w}

/-- The sum of `f` over a list. -/
def lsum [Semiring R] (l : List ι) (f : ι → R) : R :=
  match l with
  | [] => 0
  | a :: l => f a + lsum l f

/-- The product of `f` over a list. -/
def lprod [Semiring R] (l : List ι) (f : ι → R) : R :=
  match l with
  | [] => 1
  | a :: l => f a * lprod l f

section Sum

variable [Semiring R]

theorem lsum_nil (f : ι → R) : lsum [] f = 0 := rfl
theorem lsum_cons (a : ι) (l : List ι) (f : ι → R) : lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l m : List ι) (f : ι → R) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => rw [List.nil_append, lsum_nil, Semiring.add_comm, Semiring.add_zero]
  | cons a l ih => rw [List.cons_append, lsum_cons, lsum_cons, ih, Semiring.add_assoc]

theorem lsum_congr {l : List ι} {f g : ι → R} (h : ∀ x, x ∈ l → f x = g x) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, lsum_cons, h a (.head _), ih fun x hx => h x (.tail _ hx)]

theorem lsum_map (l : List κ) (e : κ → ι) (f : ι → R) : lsum (l.map e) f = lsum l fun x => f (e x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, lsum_cons, lsum_cons, ih]

theorem lsum_perm {l m : List ι} (h : l.Perm m) (f : ι → R) : lsum l f = lsum m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [lsum_cons, lsum_cons, ih]
  | swap a b l => simp only [lsum_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

theorem lsum_zero (l : List ι) : lsum l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, Semiring.add_zero]

theorem lsum_eq_zero {l : List ι} {f : ι → R} (h : ∀ x, x ∈ l → f x = 0) : lsum l f = 0 :=
  (lsum_congr h).trans (lsum_zero l)

theorem lsum_add (l : List ι) (f g : ι → R) : lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => exact (Semiring.add_zero 0).symm
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul (l : List ι) (c : R) (f : ι → R) : lsum l (fun x => c * f x) = c * lsum l f := by
  induction l with
  | nil => exact (Semiring.mul_zero c).symm
  | cons a l ih => simp only [lsum_cons, ih, Semiring.left_distrib]

theorem lsum_comm (l : List ι) (m : List κ) (f : ι → κ → R) :
    lsum l (fun a => lsum m fun b => f a b) = lsum m fun b => lsum l fun a => f a b := by
  induction l with
  | nil => exact (lsum_zero m).symm
  | cons a l ih => simp only [lsum_cons, ih, lsum_add]

/-- Splitting a sum along a test. -/
theorem lsum_split (l : List ι) (p : ι → Bool) (f : ι → R) :
    lsum l f = lsum (l.filter p) f + lsum (l.filter fun x => !p x) f := by
  induction l with
  | nil => exact (Semiring.add_zero 0).symm
  | cons a l ih =>
    cases h : p a
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]), lsum_cons,
        lsum_cons, ih]
      grind
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]), lsum_cons,
        lsum_cons, ih]
      grind

/-- A sum over the members that pass a test. -/
theorem lsum_filter (l : List ι) (p : ι → Bool) (f : ι → R) :
    lsum (l.filter p) f = lsum l fun x => if p x = true then f x else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a
    · rw [List.filter_cons_of_neg (by simp [h]), lsum_cons, ih]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      grind
    · rw [List.filter_cons_of_pos (by simp [h]), lsum_cons, lsum_cons, ih]
      simp only [h, ↓reduceIte]

/-- A sum with at most one nonzero term. -/
theorem lsum_single {l : List ι} (hl : l.Nodup) {a : ι} (ha : a ∈ l) {f : ι → R}
    (h : ∀ x, x ∈ l → x ≠ a → f x = 0) : lsum l f = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [lsum_cons]
    by_cases e : b = a
    · subst e
      rw [lsum_eq_zero fun x hx => h x (.tail _ hx) fun e => hl.1 (e ▸ hx), Semiring.add_zero]
    · rw [h b (.head _) e, Semiring.add_comm, Semiring.add_zero]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left fun h => e h.symm) fun x hx => h x (.tail _ hx)

end Sum

section Prod

variable [CommSemiring R]

theorem lprod_nil (f : ι → R) : lprod [] f = 1 := rfl
theorem lprod_cons (a : ι) (l : List ι) (f : ι → R) : lprod (a :: l) f = f a * lprod l f := rfl

theorem lprod_append (l m : List ι) (f : ι → R) : lprod (l ++ m) f = lprod l f * lprod m f := by
  induction l with
  | nil => rw [List.nil_append, lprod_nil, Semiring.one_mul]
  | cons a l ih => rw [List.cons_append, lprod_cons, lprod_cons, ih, Semiring.mul_assoc]

theorem lprod_congr {l : List ι} {f g : ι → R} (h : ∀ x, x ∈ l → f x = g x) :
    lprod l f = lprod l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lprod_cons, lprod_cons, h a (.head _), ih fun x hx => h x (.tail _ hx)]

theorem lprod_map (l : List κ) (e : κ → ι) (f : ι → R) :
    lprod (l.map e) f = lprod l fun x => f (e x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, lprod_cons, lprod_cons, ih]

theorem lprod_perm {l m : List ι} (h : l.Perm m) (f : ι → R) : lprod l f = lprod m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [lprod_cons, lprod_cons, ih]
  | swap a b l => simp only [lprod_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

theorem lprod_mul (l : List ι) (f g : ι → R) :
    lprod l (fun x => f x * g x) = lprod l f * lprod l g := by
  induction l with
  | nil => exact (Semiring.mul_one 1).symm
  | cons a l ih => simp only [lprod_cons, ih]; grind

/-- Splitting a product along a test. -/
theorem lprod_split (l : List ι) (p : ι → Bool) (f : ι → R) :
    lprod l f = lprod (l.filter p) f * lprod (l.filter fun x => !p x) f := by
  induction l with
  | nil => exact (Semiring.mul_one 1).symm
  | cons a l ih =>
    cases h : p a
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]), lprod_cons,
        lprod_cons, ih]
      grind
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]), lprod_cons,
        lprod_cons, ih]
      grind

theorem lprod_const (l : List ι) (c : R) : lprod l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => exact (Semiring.pow_zero c).symm
  | cons a l ih => rw [lprod_cons, ih, List.length_cons, Semiring.pow_succ, CommSemiring.mul_comm]

/-- Every factor divides the product. -/
theorem lprod_mem {l : List ι} {a : ι} (h : a ∈ l) (f : ι → R) : ∃ c, lprod l f = f a * c := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [lprod_cons]
    cases h with
    | head => exact ⟨_, rfl⟩
    | tail _ h => obtain ⟨c, hc⟩ := ih h; exact ⟨f b * c, by rw [hc]; grind⟩

end Prod

theorem Hom.map_lprod {R : Type w} {S : Type v} [CommRing R] [CommRing S] (φ : Hom R S) (l : List ι)
    (f : ι → R) : φ (lprod l f) = lprod l fun x => φ (f x) := by
  induction l with
  | nil => exact φ.map_one
  | cons a l ih => rw [lprod_cons, lprod_cons, φ.map_mul, ih]

theorem Hom.map_lsum {R : Type w} {S : Type v} [CommRing R] [CommRing S] (φ : Hom R S) (l : List ι)
    (f : ι → R) : φ (lsum l f) = lsum l fun x => φ (f x) := by
  induction l with
  | nil => exact φ.map_zero
  | cons a l ih => rw [lsum_cons, lsum_cons, φ.map_add, ih]

theorem lsum_mono {l : List ι} {f g : ι → Nat} (h : ∀ x, x ∈ l → f x ≤ g x) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem lsum_ones (l : List ι) : lsum l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, List.length_cons, Nat.add_comm]

end Big

end FiniteFieldsCyclotomy
