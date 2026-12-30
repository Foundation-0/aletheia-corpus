module

public import AbcConjecture.Foundations.Places.Torsion
import AbcConjecture.Foundations.Places.DegreeExistence.Runs.Chain

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable (A : Arith)

open Classical in
def stepMat {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive Closes : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : Closes ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      Closes ι' (img (stepMat e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      Closes ι S a c (A.eTotalTorsion (stepMat e v) S + X)
        (y + a (e none) * (FiniteLengthSystem.lg S - FiniteLengthSystem.lg (img (stepMat e v) S)) - Real.log (1 + c (e none)))

def freshCostRowWeight {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FiniteLengthSystem.lg (U j) + Real.binEntropy (FiniteLengthSystem.lg (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem split_stepMat [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    DegreeRuns.Split (stepMat e v) (DegreeRuns.inclRows e) (DegreeRuns.pivotCol e v) (DegreeRuns.pivotRow e) where
  sect := by
    ext j j'
    simp [Matrix.mul_apply, DegreeRuns.inclRows, stepMat, Matrix.one_apply]
  kills := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, DegreeRuns.columnMatrix₂, DegreeRuns.pivotCol, stepMat]
  whole := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, DegreeRuns.inclRows, DegreeRuns.columnMatrix₂, DegreeRuns.pivotCol, DegreeRuns.pivotRow, stepMat, Matrix.one_apply]

private theorem Closes.unfold (h : A.Closes ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), DegreeRuns.Unfolded S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, DegreeRuns.Unfolded.nil S a c⟩
  | step e v S a c X y hv _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, DegreeRuns.Unfolded.cons e (split_stepMat e v) hv h⟩

theorem Closes.run_tensorDirectSum_le_freshRowWeight {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.steps) (h : A.Closes ι (HarderNarasimhan.directSumSub U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.freshCostRowWeight U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.chain_le_sum_length_add_binEntropy hU

omit [Fintype ι] in
private theorem mul_bijectionMatrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * bijectionMatrix R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [bijectionMatrix, hk.symm]) (by simp)]
  simp [bijectionMatrix]

private theorem length_perm₂ (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteLengthSystem.lg (perm e S) = FiniteLengthSystem.lg S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      FiniteLengthSystem.lg (perm e S) ≤ FiniteLengthSystem.lg S := fun e S => by
    rw [FiniteLengthSystem.length_eq_map_add_ker (bijectionMatrix ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : perm e.symm (perm e S) = S := by
    classical
    have one : bijectionMatrix ℚ e.symm * bijectionMatrix ℚ e = 1 := by
      rw [mul_bijectionMatrix]
      ext i j
      simp [bijectionMatrix, Matrix.one_apply, eq_comm]
    rw [perm, perm, DegreeRuns.map_map, one, DegreeRuns.map_one]
  simpa only [back] using le e.symm (perm e S)

theorem Closes.perm (h : A.Closes ι S a c X y) (e : ι ≃ κ) :
    A.Closes κ (perm e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact Closes.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y hv h _ =>
    have himg : img (stepMat (p.trans e) v) (Arith.perm e S) = img (stepMat p v) S := by
      rw [img, Arith.perm, DegreeRuns.map_map, mul_bijectionMatrix]
      congr 1
      ext j k
      simp [stepMat]
    have htau : A.eTotalTorsion (stepMat (p.trans e) v) (Arith.perm e S) = A.eTotalTorsion (stepMat p v) S :=
      tsum_congr fun ℓ => congrArg _ (tauAtE_perm ℓ e (Equiv.refl ι') (stepMat p v) S)
    have := Closes.step (p.trans e) v (Arith.perm e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hv) (by simpa [himg] using h)
    simpa [himg, htau, length_perm₂] using this

theorem Closes.shift (h : A.Closes ι S a c X y) (α : ℝ) :
    A.Closes ι S (fun j => a j + α) c X (y + α * FiniteLengthSystem.lg S) := by
  induction h with
  | nil ι S a c =>
    rw [DegreeRuns.sub_eq_of_isEmpty S ⊥, FiniteLengthSystem.length_bot₂, mul_zero, add_zero]
    exact Closes.nil ι _ _ _
  | step e v S a c X y hv _ ih =>
    have := Closes.step e v S (fun j => a j + α) c X _ (by simpa using hv) ih
    convert this using 1
    ring

private theorem log_one_add_le (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem Closes.count (h : A.Closes ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.Closes ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, Closes.nil ι _ _ _⟩
  | step e v S a c X y hv _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, Closes.step e v S a (fun j => c j + c' j) X y' hv (by simpa only [add_right_comm] using h)⟩
    have := log_one_add_le (c (e none)) (c' (e none))
    rw [DegreeRuns.sum_rows e]
    linarith

end Arith
end AbcFoundations
