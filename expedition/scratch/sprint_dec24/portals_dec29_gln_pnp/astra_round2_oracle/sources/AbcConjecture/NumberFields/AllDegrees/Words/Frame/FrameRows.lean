import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcNumberFields.DegreeFree

namespace FrameRows
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem fr_eq_mul (dep : ι → ℕ) (y : ι → Witt p) (w : G.BlockVariableName dep → A → Witt p) :
    Matrix.of (G.fr dep y w) = frameShift dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.fr, frameShift, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem mul_frameShift_neg (dep : ι → ℕ) (y : ι → Witt p) : frameShift dep y * frameShift dep (-y) = 1 := by
  refine (fr_eq_mul dep y (frameShift dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.fr, frameShift, Matrix.one_apply, Pi.single_apply, eq_comm]

end FrameRows

theorem frameRows : FrameRows := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, FrameRows.fr_eq_mul dep y w⟩
  set N := (frameShift dep y).map (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)) with hN
  have hinv : N * (frameShift dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, FrameRows.mul_frameShift_neg, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end AbcNumberFields.DegreeFree.Words
