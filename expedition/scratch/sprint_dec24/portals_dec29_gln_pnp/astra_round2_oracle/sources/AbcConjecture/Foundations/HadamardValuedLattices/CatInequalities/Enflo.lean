module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace Hadamard
variable {X : Type*} [MetricSpace X]

def cubeDiag {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def cubeEdge {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def cubeFace {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem sum_cube_succ (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_cube_not (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem not_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem cubeDiag_succ (x : (Fin (q + 1) → Bool) → X) : cubeDiag x = ∑ s : Fin q → Bool,
    (dist (cubeFace x true s) (cubeFace x false fun i => !s i) ^ 2 +
      dist (cubeFace x false s) (cubeFace x true fun i => !s i) ^ 2) := by
  simp only [cubeDiag, sum_cube_succ, not_cons, cubeFace, Bool.not_true, Bool.not_false]

theorem cubeEdge_succ (x : (Fin (q + 1) → Bool) → X) : cubeEdge x = cubeEdge (cubeFace x true) +
    cubeEdge (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  simp only [cubeEdge, sum_cube_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, cubeFace, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [Hadamard X]

theorem cubeDiag_succ_le (x : (Fin (q + 1) → Bool) → X) : cubeDiag x ≤ cubeDiag (cubeFace x true) +
    cubeDiag (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  have flip := sum_cube_not fun s => dist (cubeFace x true s) (cubeFace x false s) ^ 2
  rw [cubeDiag_succ, two_mul]
  nth_rewrite 1 [← flip]
  simp only [cubeDiag, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := four_point (cubeFace x true s) (cubeFace x false s) (cubeFace x false fun i => !s i)
    (cubeFace x true fun i => !s i)
  rw [dist_comm (cubeFace x false fun i => !s i), dist_comm (cubeFace x true fun i => !s i) (cubeFace x true s)]
    at four
  linarith

theorem cubeDiag_le_cubeEdge (x : (Fin q → Bool) → X) : cubeDiag x ≤ cubeEdge x := by
  induction q with
  | zero =>
    have same (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [cubeDiag, cubeEdge, same]
  | succ q ih =>
    have step := cubeDiag_succ_le x
    rw [cubeEdge_succ]
    linarith [ih (cubeFace x true), ih (cubeFace x false)]

end Hadamard
end AbcFoundations
