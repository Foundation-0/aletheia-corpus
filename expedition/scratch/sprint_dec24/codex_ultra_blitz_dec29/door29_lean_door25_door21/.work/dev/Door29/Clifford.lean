import Init

/-!
# The three-slice exterior flattening

The block arithmetic is valid in a noncommutative ring, so it applies
directly to endomorphisms satisfying the two Clifford relations.
-/

namespace Door25.Lower

open Lean.Grind

structure Blocks (S : Type u) where
  xx : S
  xy : S
  xz : S
  yx : S
  yy : S
  yz : S
  zx : S
  zy : S
  zz : S

section
variable {S : Type u} [Ring S]

def blockMul (X Y : Blocks S) : Blocks S :=
  ⟨X.xx*Y.xx + X.xy*Y.yx + X.xz*Y.zx,
   X.xx*Y.xy + X.xy*Y.yy + X.xz*Y.zy,
   X.xx*Y.xz + X.xy*Y.yz + X.xz*Y.zz,
   X.yx*Y.xx + X.yy*Y.yx + X.yz*Y.zx,
   X.yx*Y.xy + X.yy*Y.yy + X.yz*Y.zy,
   X.yx*Y.xz + X.yy*Y.yz + X.yz*Y.zz,
   X.zx*Y.xx + X.zy*Y.yx + X.zz*Y.zx,
   X.zx*Y.xy + X.zy*Y.yy + X.zz*Y.zy,
   X.zx*Y.xz + X.zy*Y.yz + X.zz*Y.zz⟩

def blockDiag (x : S) : Blocks S := ⟨x,0,0,0,x,0,0,0,x⟩

def blockTrace (M : Blocks S) := M.xx + M.yy + M.zz

def koszul (A B C : S) : Blocks S := ⟨0,C,-B,-C,0,A,B,-A,0⟩

def inverseBlocks (B C : S) : Blocks S := ⟨B*C,C,-B,-C,B*C,-1,B,1,B*C⟩

/-- RK = KR = 2I, with no division. -/
theorem clifford_inverse (B C : S) (bb : B * B = -1) (cc : C * C = -1)
    (cb : C * B = -(B * C)) :
    blockMul (inverseBlocks B C) (koszul 1 B C) = blockDiag (1 + 1) ∧
    blockMul (koszul 1 B C) (inverseBlocks B C) = blockDiag (1 + 1) := by
  have cbc : C * (B * C) = B := by
    rw [← Semiring.mul_assoc, cb, Ring.neg_mul, Semiring.mul_assoc, cc,
      Ring.mul_neg, Semiring.mul_one, AddCommGroup.neg_neg]
  have bbc : B * (B * C) = -C := by
    rw [← Semiring.mul_assoc, bb, Ring.neg_mul, Semiring.one_mul]
  constructor <;>
    simp only [blockMul, inverseBlocks, koszul, blockDiag,
      Semiring.zero_mul, Semiring.mul_zero, Semiring.one_mul, Semiring.mul_one,
      Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg, AddCommGroup.neg_zero,
      Semiring.mul_assoc, cbc, bbc, bb, cc, cb, Semiring.add_zero,
      AddCommMonoid.zero_add, AddCommGroup.neg_add_cancel, AddCommGroup.add_neg_cancel]

/-- Coefficients of a summand under the trace.  This equality even holds
before applying the scalar trace to each diagonal block. -/
theorem clifford_trace (B C X Y Z : S) :
    blockTrace (blockMul (inverseBlocks B C) (koszul X Y Z)) =
    (X + (-B) * Y + (-C) * Z) + (X + (-B) * Y + (-C) * Z) := by
  simp only [blockTrace, blockMul, inverseBlocks, koszul, Semiring.mul_zero,
    Semiring.one_mul, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg,
    Semiring.add_zero, Semiring.add_assoc,
    Semiring.add_comm, AddCommMonoid.add_left_comm]


/-- A,U,V are the three slices.  The lowercase letters are their adjoints.
These hypotheses are the two inverse and cross identities in an
orthonormal triple. -/
theorem normalize_triple (A U V a u v : S)
    (Aa : A * a = 1) (uU : u * U = 1) (vV : v * V = 1)
    (uA : u * A = -(a * U)) (vA : v * A = -(a * V))
    (vU : v * U = -(u * V)) :
    let B := a * U
    let C := a * V
    (-(B) * a = u ∧ -(C) * a = v) ∧
    (B * B = -1 ∧ C * C = -1 ∧ C * B = -(B * C)) := by
  have ub : -(a * U) * a = u := by
    rw [← uA, Semiring.mul_assoc, Aa, Semiring.mul_one]
  have vc : -(a * V) * a = v := by
    rw [← vA, Semiring.mul_assoc, Aa, Semiring.mul_one]
  refine ⟨⟨ub, vc⟩, ?_, ?_, ?_⟩
  · rw [← ub] at uU
    rw [Semiring.mul_assoc, Ring.neg_mul] at uU
    rw [← uU, AddCommGroup.neg_neg]
  · rw [← vc] at vV
    rw [Semiring.mul_assoc, Ring.neg_mul] at vV
    rw [← vV, AddCommGroup.neg_neg]
  · rw [← ub, ← vc, Semiring.mul_assoc, Semiring.mul_assoc (-(a * U)),
      Ring.neg_mul, Ring.neg_mul, AddCommGroup.neg_neg] at vU
    rw [← vU, AddCommGroup.neg_neg]

end
end Door25.Lower
