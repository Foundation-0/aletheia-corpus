import Door29.Slices

/-! # Unit and two-coordinate plane normals for the four-slice obstruction -/

namespace Door25.Lower

open Lean.Grind Semiring CommSemiring Ring
open AddCommGroup (neg_add neg_neg add_neg_cancel)
open Door25.LA

variable {K : Type} [Field K] {n m d : Nat}

/-- Orthonormal slice identities in a restricted first-slot frame. -/
structure SliceFrame (x y : Fin m → Fin n → K) (a : Fin d → Fin m → K)
    (D : Fin d → Sq K n) : Prop where
  left : ∀ i, D i * slice x y (a i) = 1
  right : ∀ i, slice x y (a i) * D i = 1
  cross : ∀ i j, i ≠ j → D i * slice x y (a j) = -(D j * slice x y (a i))

theorem scalar_mul_comm (a : K) (M : Sq K n) : Sq.scalar a * M = M * Sq.scalar a := by
  apply Sq.ext
  intro i j
  rw [Sq.val_scalar_mul]
  change _ = fsum (fun k => M.val i k * (a * ident k j))
  simp only [mul_left_comm _ a, fsum_mul_left, fsum_ident_right]

theorem double_square (r : K) (hr : r*r+r*r = 1) :
    (Sq.scalar r : Sq K n) * Sq.scalar r + Sq.scalar r * Sq.scalar r = 1 := by
  apply Sq.ext
  intro i j
  rw [Sq.val_add, Sq.val_scalar_mul, Sq.val_one]
  change r * (r * ident i j) + r * (r * ident i j) = ident i j
  rw [← mul_assoc, ← right_distrib, hr, one_mul]

/-- (U−V)/√2 lies in the plane perpendicular to the pair normal. -/
def tilt (r : K) (U V : Sq K n) := Sq.scalar r * (U + -V)

def tiltForm (r : K) (a b : Fin m → K) := fun s => r * (a s + -b s)

theorem tilt_slice (x y : Fin m → Fin n → K) (r : K) (a b : Fin m → K) :
    slice x y (tiltForm r a b) = tilt r (slice x y a) (slice x y b) := by
  apply Sq.ext
  intro i j
  rw [tilt, Sq.val_scalar_mul]
  simp only [Sq.val_add, Sq.val_neg, slice, sumSq, atom, tiltForm, mul_assoc,
    right_distrib, neg_mul, fsum_mul_left, fsum_add, fsum_neg]

theorem tilt_moment (r : K) (D E : Sq K n) (x y : Fin n → K) :
    moment (tilt r D E) x y = r * (moment D x y + -moment E x y) := by
  unfold moment tilt
  rw [mul_assoc, right_distrib, neg_mul]
  simp only [Sq.val_scalar_mul, Sq.val_add, Sq.val_neg, trace,
    fsum_mul_left, fsum_add, fsum_neg]

theorem tilt_norm (r : K) (hr : r*r+r*r = 1) (U V D E : Sq K n)
    (du : D*U = 1) (ev : E*V = 1) (dv : D*V = -(E*U)) :
    tilt r D E * tilt r U V = 1 := by
  have t : (D + -E) * (U + -V) = 1 + 1 := by
    rw [right_distrib, left_distrib, left_distrib, du, mul_neg, neg_mul, neg_mul,
      mul_neg, ev, neg_neg, dv, neg_neg, add_assoc, ← add_assoc (E * U),
      add_neg_cancel, AddCommMonoid.zero_add]
  rw [tilt, tilt, mul_assoc, ← mul_assoc (D + -E), ← scalar_mul_comm,
    mul_assoc (Sq.scalar r) (D + -E), t, ← mul_assoc, left_distrib, mul_one,
    double_square r hr]

theorem tilt_cross (r : K) (U V D E A L : Sq K n)
    (da : D*A = -(L*U)) (ea : E*A = -(L*V)) :
    tilt r D E * A = -(L * tilt r U V) := by
  rw [tilt, tilt, mul_assoc, ← mul_assoc L, ← scalar_mul_comm r L,
    mul_assoc (Sq.scalar r) L, right_distrib, neg_mul, da, ea,
    left_distrib L, mul_neg L, ← mul_neg (Sq.scalar r), neg_add]

variable [IsCharP K 0]
variable {x y : Fin m → Fin n → K} {a : Fin d → Fin m → K} {D : Fin d → Sq K n}

theorem frame_triple (h : SliceFrame x y a D) (i j k : Fin d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s,
      a i s * moment (D i) (x s) (y s) + a j s * moment (D j) (x s) (y s) +
      a k s * moment (D k) (x s) (y s) = 2) :=
  slice_price x y (a i) (a j) (a k) (D i) (D j) (D k) (h.right i) (h.left i)
    (h.left j) (h.left k) (h.cross j i (Ne.symm ij)) (h.cross k i (Ne.symm ik))
    (h.cross k j (Ne.symm jk))

theorem frame_tilt (h : SliceFrame x y a D) (r : K) (hr : r*r+r*r = 1)
    (sat : three n = m + m) (s : Fin m) (i j k l : Fin d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    a i s * moment (D i) (x s) (y s) + a j s * moment (D j) (x s) (y s) +
      r * (a k s + -a l s) * (r * (moment (D k) (x s) (y s) +
        -moment (D l) (x s) (y s))) = 2 := by
  have t := (slice_price x y (a i) (a j) (tiltForm r (a k) (a l)) (D i) (D j)
    (tilt r (D k) (D l)) (h.right i) (h.left i) (h.left j)
    (by rw [tilt_slice]; exact tilt_norm r hr _ _ _ _ (h.left k) (h.left l) (h.cross k l kl))
    (h.cross j i (Ne.symm ij))
    (by rw [tilt_slice]; exact tilt_cross r _ _ _ _ _ _ (h.cross k i (Ne.symm ik))
                              (h.cross l i (Ne.symm il)))
    (by rw [tilt_slice]; exact tilt_cross r _ _ _ _ _ _ (h.cross k j (Ne.symm jk))
                              (h.cross l j (Ne.symm jl)))).2 sat s
  rw [tilt_moment] at t
  exact t

omit [IsCharP K 0] in
theorem off_vanish (r : K) (hr : r*r+r*r = 1) (a b u v : K)
    (h : a*u = r*(a + -b) * (r * (u + -v)))
    (k : b*v = r*(a + -b) * (r * (u + -v))) :
    a*v + b*u = 0 := by
  have t : a*u + b*v = (a + -b) * (u + -v) := by
    rw [h, k, mul_assoc, mul_left_comm (a + -b) r, ← mul_assoc,
      ← right_distrib, hr, one_mul]
  have q : (a + -b)*(u + -v) = (a*u + b*v) + -(a*v + b*u) := by
    rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_neg, mul_neg,
      neg_neg, neg_add, add_comm (-(b*u)), shuffle_sum]
  rw [q] at t
  have e := cancel_sum ((add_zero (a*u + b*v)).trans t)
  rw [← neg_neg (a*v + b*u), ← e, AddCommGroup.neg_zero]

theorem pick_pair : ∀ k l : Fin 4, k < l → ∃ i j : Fin 4,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l := by decide

theorem saturation_planes {a : Fin 4 → Fin m → K} {D : Fin 4 → Sq K n}
    (h : SliceFrame x y a D) (r : K) (hr : r*r+r*r = 1)
    (sat : three n = m + m) (s : Fin m) :
    TenPlanes (fun i => a i s) (fun i => moment (D i) (x s) (y s)) := by
  let P := fun i j => a i s * moment (D j) (x s) (y s)
  have triple (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      P i i + P j j + P k k = 2 :=
    (frame_triple h i j k ij ik jk).2 sat s
  have units (i : Fin 4) : tr4 P = 2 + P i i := by
    have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases all with rfl | rfl | rfl | rfl
    · rw [← triple 1 2 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm]
    · rw [← triple 0 2 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm, AddCommMonoid.add_left_comm]
    · rw [← triple 0 1 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm, AddCommMonoid.add_left_comm]
    · rw [← triple 0 1 2 (by decide) (by decide) (by decide)]
      rfl
  refine ⟨units, ?_⟩
  intro k l kl
  obtain ⟨i, j, ij, ik, jk, il, jl⟩ := pick_pair k l kl
  have t := frame_tilt h r hr sat s i j k l ij ik jk il jl (by omega)
  have off : P k l + P l k = 0 :=
    off_vanish r hr _ _ _ _
      (cancel_sum ((triple i j k ij ik jk).trans t.symm))
      (cancel_sum ((triple i j l ij il jl).trans t.symm))
  change tr4 P + tr4 P = (2 + 2) + ((P k k + P k l) + (P l k + P l l))
  have sum : tr4 P + tr4 P = (2 + P k k) + (2 + P l l) :=
    congr (congrArg (fun a : K => fun b => a + b) (units k)) (units l)
  rw [sum, shuffle_sum (2 : K), add_assoc (P k k), ← add_assoc (P k l), off,
    AddCommMonoid.zero_add]

theorem frame3_price {x y : Fin m → Fin 8 → K} {a : Fin 3 → Fin m → K}
    {D : Fin 3 → Sq K 8} (h : SliceFrame x y a D) : 12 ≤ m := by
  have lb := (frame_triple h 0 1 2 (by decide) (by decide) (by decide)).1
  unfold three at lb
  omega

theorem frame4_price {x y : Fin m → Fin 8 → K} {a : Fin 4 → Fin m → K}
    {D : Fin 4 → Sq K 8} (h : SliceFrame x y a D)
    (sq : ∀ z : K, ∃ r, r*r = z) : 13 ≤ m := by
  have lb := (frame_triple h 0 1 2 (by decide) (by decide) (by decide)).1
  unfold three at lb
  by_cases smaller : m < 13
  · obtain ⟨r, hr⟩ := sq (2 : K)⁻¹
    have e : r*r+r*r = 1 := by
      rw [hr, ← mul_one ((2:K)⁻¹), ← left_distrib, ← ofNat_add 1 1]
      exact Field.inv_mul_cancel two_ne_zero
    have sat : three 8 = m + m := by unfold three; omega
    exact False.elim (no_ten_planes _ _ (saturation_planes h r e sat ⟨0, by omega⟩))
  · omega

end Door25.Lower
