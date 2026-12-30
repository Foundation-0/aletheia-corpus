import Init

/-!
# Four-dimensional trace obstruction

All equations are denominator-cleared.  For normal eᵢ + eⱼ the squared
length is two.  The argument works over any characteristic-zero field,
including when the chosen orthonormal frame is complex.
-/

namespace Door25.Lower
open Lean.Grind

section
variable {K : Type u} [Field K]

/-- Trace of the four-dimensional matrix. -/
def tr4 (D : Fin 4 → Fin 4 → K) : K :=
  D 0 0 + D 1 1 + D 2 2 + D 3 3

/-- tr((I − uuᵀ/(uᵀu)) D) = 2 for the four unit and six pair normals. -/
def PlaneEquations (D : Fin 4 → Fin 4 → K) : Prop :=
  (∀ i, tr4 D = 2 + D i i) ∧
  ∀ i j, i < j →
    tr4 D + tr4 D = (2 + 2) + ((D i i + D i j) + (D j i + D j j))

theorem cancel_sum {a b c : K} (h : a + b = a + c) : b = c := by
  have t := congrArg (fun x => -a + x) h
  simpa only [← Semiring.add_assoc, AddCommGroup.neg_add_cancel,
    AddCommMonoid.zero_add] using t

theorem shuffle_sum (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by
  rw [Semiring.add_assoc, AddCommMonoid.add_left_comm b c, ← Semiring.add_assoc]

/-- Exact elimination.  For the symmetric part H of D this gives 3Hᵢᵢ=2
and all off-diagonal entries zero. -/
theorem eliminate_planes {D : Fin 4 → Fin 4 → K} (h : PlaneEquations D) :
    (∀ i, D i i + D i i + D i i = 2) ∧
    (∀ i j, i < j → D i j + D j i = 0) := by
  have diag (i j : Fin 4) : D i i = D j j :=
    cancel_sum ((h.1 i).symm.trans (h.1 j))
  constructor
  · intro i
    have t := h.1 i
    unfold tr4 at t
    rw [diag 0 i, diag 1 i, diag 2 i, diag 3 i] at t
    rw [Semiring.add_comm _ (D i i), Semiring.add_comm (2:K)] at t
    exact cancel_sum t
  · intro i j hij
    have t := h.2 i j hij
    have t' : tr4 D + tr4 D = (2 + D i i) + (2 + D j j) :=
      congr (congrArg (fun x : K => fun y => x + y) (h.1 i)) (h.1 j)
    rw [shuffle_sum] at t'
    have u := cancel_sum (t'.symm.trans t)
    rw [Semiring.add_assoc, ← Semiring.add_assoc (D i j),
      Semiring.add_comm (D i j + D j i)] at u
    have v := cancel_sum ((Semiring.add_zero (D j j)).trans (cancel_sum u))
    exact v.symm

/-- A simple summand would supply the same two forms in every plane. -/
def TenPlanes (a f : Fin 4 → K) : Prop :=
  PlaneEquations (fun i j => a i * f j)

variable [IsCharP K 0]

theorem two_ne_zero : (2 : K) ≠ 0 := by
  intro h
  exact (by decide : ¬ 2 % 0 = 0) ((IsCharP.ofNat_eq_zero_iff 0 2).mp h)

theorem neg_fixed_zero {x : K} (h : x = -x) : x = 0 := by
  have w : (2 : K) * x = 0 := by
    have one : (2 : K) = 1 + 1 := Semiring.ofNat_add 1 1
    rw [one, Semiring.right_distrib, Semiring.one_mul]
    exact (congrArg (fun y => x + y) h).trans (AddCommGroup.add_neg_cancel x)
  exact (Field.of_mul_eq_zero w).resolve_left two_ne_zero

/-- A 3×3 obstruction already suffices. A rank-one matrix has equal
diagonal and cyclic triple products. The skew conditions give opposite
signs for the two cycles, whereas the diagonal product is nonzero. -/
theorem no_ten_planes (a f : Fin 4 → K) : ¬ TenPlanes a f := by
  intro h
  obtain ⟨diags, off⟩ := eliminate_planes h
  have nz (i : Fin 4) : a i * f i ≠ 0 := by
    intro z
    have t := diags i
    rw [z, Semiring.add_zero, Semiring.add_zero] at t
    exact two_ne_zero t.symm
  have swap (i j : Fin 4) (ij : i < j) : a i * f j = -(a j * f i) := by
    apply cancel_sum (a := a j * f i)
    rw [Semiring.add_comm (a j * f i) (a i * f j), off i j ij,
      AddCommGroup.add_neg_cancel]
  let p := (a 0 * f 0) * (a 1 * f 1) * (a 2 * f 2)
  have cycle : (a 0 * f 1) * (a 1 * f 2) * (a 2 * f 0) = p := by
    simp only [p, Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
  have rev : (a 1 * f 0) * (a 2 * f 1) * (a 0 * f 2) = p := by
    simp only [p, Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
  have hp : p = -p := by
    have s : a 2 * f 0 = -(a 0 * f 2) := by
      rw [swap 0 2 (by decide), AddCommGroup.neg_neg]
    calc
      p = _ := cycle.symm
      _ = -p := by
        rw [swap 0 1 (by decide), swap 1 2 (by decide), s,
          Ring.neg_mul, Ring.mul_neg (a 1 * f 0), AddCommGroup.neg_neg, Ring.mul_neg, rev]
  have p0 := neg_fixed_zero hp
  exact (Field.of_mul_eq_zero ((Field.of_mul_eq_zero p0).resolve_right (nz 2))).elim
    (nz 0) (nz 1)

end
end Door25.Lower
