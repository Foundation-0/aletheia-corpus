import Door29.CompactRank

/-!
# Base-field formulation of the two pencil bounds

Only a homomorphism from the ordered base field into a characteristic-zero
field admitting square roots is needed. Positivity follows from order.
Completing the square supplies the isotropic parameter.
-/

namespace Door25.Pencil

open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (add_neg_cancel sub_add_cancel)
variable {R K : Type} [Field R] [Field K] {n r : Nat}

def inner (x y : V K n) : K := fsum fun i => x i * y i

theorem norm_pencil (x y : V K n) (t : K) :
    norm (fun i => x i + t * y i) =
    norm x + t * inner x y + t * (inner x y + norm y * t) := by
  have e (a b : K) : (a + t * b) * (a + t * b) =
      a * a + t * (a * b) + t * (a * b + b * b * t) := by
    rw [right_distrib, left_distrib, mul_left_comm a t, mul_assoc t,
      left_distrib b, mul_comm b a, mul_left_comm b t, mul_comm t (b * b)]
  simp only [norm, inner, e, fsum_add, fsum_mul_left, fsum_mul_right]

theorem complete_square (a b c s : K) (hc : c ≠ 0) (hs : s*s = b*b - c*a) :
    ∃ t, a + t * b + t * (b + c * t) = 0 := by
  let t := (s - b) / c
  have ht : c * t = s - b := by rw [mul_comm]; exact div_mul_cancel hc
  refine ⟨t, ?_⟩
  apply Or.resolve_left _ hc
  apply of_mul_eq_zero
  have et : b + c*t = s := by rw [add_comm, ht, sub_add_cancel]
  rw [et, left_distrib, left_distrib, ← mul_assoc c t, ← mul_assoc c t, ht]
  calc
    _ = (c*a + s*s) + -(b*b) + (s*b + -(b*s)) := by
      simp only [sub_eq_add_neg, right_distrib, neg_mul, add_assoc, add_left_comm]
    _ = 0 := by
      rw [mul_comm b s, add_neg_cancel, add_zero, hs, add_comm (c*a), sub_add_cancel,
        add_neg_cancel]

theorem quadratic_root (sq : ∀ a : K, ∃ b, b*b = a)
    (x y : V K n) (hy : norm y ≠ 0) :
    ∃ t, norm (fun i => x i + t * y i) = 0 := by
  obtain ⟨s, hs⟩ := sq (inner x y * inner x y - norm y * norm x)
  obtain ⟨t, ht⟩ := complete_square _ _ _ s hy hs
  exact ⟨t, (norm_pencil x y t).trans ht⟩

structure Embedding (R K : Type) [Field R] [Field K] where
  toFun : R → K
  one : toFun 1 = 1
  add : ∀ a b, toFun (a + b) = toFun a + toFun b
  mul : ∀ a b, toFun (a * b) = toFun a * toFun b

theorem Embedding.zero (e : Embedding R K) : e.toFun 0 = 0 := by
  rw [← AddCommGroup.add_right_inj (e.toFun 0), ← e.add, add_zero, add_zero]

theorem Embedding.reflect (e : Embedding R K) (a : R) (ha : e.toFun a = 0) : a = 0 := by
  apply Classical.byContradiction
  intro hn
  have h := e.mul a a⁻¹
  rw [mul_inv_cancel hn, e.one, ha, zero_mul] at h
  exact zero_ne_one h.symm

theorem Embedding.norm (e : Embedding R K) (x : V R n) :
    e.toFun (Pencil.norm x) = Pencil.norm (fun i => e.toFun (x i)) := by
  induction n with
  | zero => exact e.zero
  | succ n ih =>
    unfold Pencil.norm at *
    rw [fsum, e.add, e.mul, ih (fun i => x i.succ)]
    rfl

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem nonneg (a : R) : 0 ≤ a * a := by
  rcases Std.le_total (a := 0) (b := a) with h | h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

theorem norm_nonneg (x : V R n) : 0 ≤ norm x := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have e := OrderedAdd.add_le_add (nonneg (x 0)) (ih (fun i => x i.succ))
    rw [add_zero] at e
    exact e

theorem positive_definite (x : V R n) (h : norm x = 0) : Trivial x := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    change x 0 * x 0 + norm y = 0 at h
    have a : x 0 * x 0 ≤ 0 := by
      have e := (OrderedAdd.add_le_right_iff (x 0 * x 0)).mp (norm_nonneg y)
      rw [add_zero, h] at e
      exact e
    have b := Std.le_antisymm a (nonneg (x 0))
    rw [b, zero_add] at h
    exact Fin.cases (Or.elim (of_mul_eq_zero b) id id) (ih y h)

def orderedExtension (n : Nat) (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    Extension R K n where
  cast := e.toFun
  zero := e.zero
  faithful := e.reflect
  add := e.add
  mul := e.mul
  positive x h := positive_definite x (e.reflect _ ((e.norm x).trans h))
  roots := quadratic_root sq

theorem compact_ordered [IsCharP K 0] (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a)
    {A : Mat R r 8} {U : Mat R 8 r} {W : Mat R r 8}
    (h : Decomposes compact A U W) : 18 ≤ r :=
  compact_rank_ge_18 (orderedExtension 8 e sq) h

theorem fano_ordered [IsCharP K 0] (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a)
    {A : Mat R r 7} {U : Mat R 7 r} {W : Mat R r 7}
    (h : Decomposes fano A U W) : 15 ≤ r :=
  fano_rank_ge_15 (orderedExtension 7 e sq) h

end Door25.Pencil
