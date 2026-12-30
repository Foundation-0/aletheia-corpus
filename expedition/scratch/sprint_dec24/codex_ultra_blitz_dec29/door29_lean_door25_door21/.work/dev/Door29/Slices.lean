import Door29.Triple

/-!
# Slices from a rank decomposition

The three input coefficients of a summand vary with the chosen
directions. Its right form and output vector stay fixed. Normalize the
slices on the left, hence also normalizing each output vector.
-/

namespace Door25.Lower

open Lean.Grind Semiring CommSemiring Ring
open Door25.LA

variable {K : Type} [Field K] {n m : Nat}

/-- Sum of all terms on a first-slot direction with coordinates a. -/
def slice (x y : Fin m → Fin n → K) (a : Fin m → K) :=
  sumSq fun s => atom (x s) (y s) (a s)

/-- Value of the second linear form on the adjoint applied to the output. -/
def moment (D : Sq K n) (x y : Fin n → K) := trace (D * atom x y 1).val

theorem atom_left (L : Sq K n) (x y : Fin n → K) (a : K) :
    L * atom x y a = atom (mv L.val x) y a := by
  apply Sq.ext
  intro i j
  simp only [Sq.val_mul, mm, atom, mv, ← fsum_mul_right, ← fsum_mul_left]
  apply congrArg fsum
  funext k
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem trace_atom (L : Sq K n) (x y : Fin n → K) (a : K) :
    trace (L * atom x y a).val = a * moment L x y := by
  rw [moment, atom_left, atom_left]
  simp only [trace, atom, one_mul, fsum_mul_left]

theorem sum_left (L : Sq K n) (X : Fin m → Sq K n) :
    sumSq (fun s => L * X s) = L * sumSq X := by
  apply Sq.ext
  intro i j
  simp only [Sq.val_mul, mm, sumSq, ← fsum_mul_left]
  exact fsum_comm (fun s k => L.val i k * (X s).val k j)

variable [IsCharP K 0]

theorem slice_price (x y : Fin m → Fin n → K) (a b c : Fin m → K)
    (D E F : Sq K n)
    (aa : slice x y a * D = 1) (da : D * slice x y a = 1)
    (eb : E * slice x y b = 1) (fc : F * slice x y c = 1)
    (ea : E * slice x y a = -(D * slice x y b))
    (fa : F * slice x y a = -(D * slice x y c))
    (fb : F * slice x y b = -(E * slice x y c)) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s,
      a s * moment D (x s) (y s) + b s * moment E (x s) (y s) +
      c s * moment F (x s) (y s) = 2) := by
  obtain ⟨⟨de,df⟩,bb,cc,cb⟩ :=
    normalize_triple _ _ _ _ _ _ aa eb fc ea fa fb
  let terms := fun (d : Fin m → K) (s : Fin m) => D * atom (x s) (y s) (d s)
  have simple (s) : SimpleTriple (terms a s) (terms b s) (terms c s) :=
    ⟨mv D.val (x s), y s, a s, b s, c s,
      atom_left _ _ _ _, atom_left _ _ _ _, atom_left _ _ _ _⟩
  have sums (d) : sumSq (terms d) = D * slice x y d := sum_left D _
  obtain ⟨lb, sat⟩ := triple_price _ _ _ _ _ simple ((sums a).trans da)
    (sums b) (sums c) bb cc cb
  refine ⟨lb, ?_⟩
  intro h s
  have w := sat h s
  unfold terms at w
  rw [← mul_assoc _ D, ← mul_assoc _ D, de, df, trace_sum, trace_sum,
    trace_atom, trace_atom, trace_atom] at w
  exact w

end Door25.Lower
