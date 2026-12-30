import Door29.Bilinear
import Door29.OrderedRank

/-!
# The field bounds in a common language

Each list of terms gives a factorization over every characteristic-zero
field. This also relates the cleared integer identity to the field
notion of a tensor decomposition used by the pencil argument.
-/

namespace Door25.Pencil
open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field

attribute [local instance] Ring.intCast
variable {R K : Type} [Field R] [Field K] {n r : Nat}

def HasScheme (K : Type) [Field K] (op : Law) (n r : Nat) : Prop :=
  ∃ (A : Mat K r n) (U : Mat K n r) (W : Mat K r n), Decomposes op A U W

theorem cast_list (l : List Term) (f : Term → Int) :
    (Int.cast (l.map f).sum : K) = fsum (fun i : Fin l.length => Int.cast (f (l.get i))) := by
  induction l with
  | nil => exact intCast_zero
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, intCast_add, ih]
    rfl

theorem field_scheme [IsCharP K 0] {op : Law} {l : List Term} {D : Int}
    (h : Valid l D n r) (he : Entrywise l D n op) : HasScheme K op n r := by
  have hd : (Int.cast D : K) ≠ 0 := by
    intro e
    have he' := (IsCharP.intCast_eq_zero_iff 0 D).mp e
    exact Int.ne_of_gt h.2.1 ((Int.emod_zero D).symm.trans he')
  rw [← h.1]
  refine ⟨fun s i => Int.cast (coord (l.get s).u i),
    fun a s => (Int.cast D)⁻¹ * (Int.cast (D / (l.get s).d) * Int.cast (coord (l.get s).w a)),
    fun s b => Int.cast (coord (l.get s).v b), ?_⟩
  intro i a b
  have eq := congrArg (Int.cast (R := K)) (he i b a)
  rw [entry, cast_list, intCast_mul] at eq
  calc
    _ = (Int.cast D)⁻¹ * (Int.cast D * (Int.cast (op (unit i) (unit b) a) : K)) := by
      rw [← mul_assoc, inv_mul_cancel hd, one_mul]
    _ = _ := by
      rw [← eq, ← fsum_mul_left]
      apply congrArg fsum
      funext s
      simp only [intCast_mul, mul_comm, mul_left_comm]

theorem zorn_upper [IsCharP K 0] : HasScheme K zorn 8 21 := field_scheme z21_valid.1 z21_exact
theorem fano_upper [IsCharP K 0] : HasScheme K fano 7 20 := field_scheme f20_valid f20_exact
theorem compact_upper [IsCharP K 0] : HasScheme K compact 8 24 := field_scheme o24_valid o24_exact

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable [IsCharP R 0] [IsCharP K 0]

theorem fano_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R fano 7 20 ∧ ∀ r, HasScheme R fano 7 r → 15 ≤ r := by
  refine ⟨fano_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact fano_ordered e sq h

theorem compact_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R compact 8 24 ∧ ∀ r, HasScheme R compact 8 r → 18 ≤ r := by
  refine ⟨compact_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact compact_ordered e sq h

end Door25.Pencil
