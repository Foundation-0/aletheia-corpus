/- Reading edition
Defines an inductive elimination predicate on subspace data, unfolds it into weighted
chains to bound index plus score by a weighted binary entropy sum, and proves stability
under permutation and shifts.
-/

module

public import P.Auxiliary.L.LocalMapDefectsAndReduction
import P.Auxiliary.W.WeightedChainEliminationStep
import P.Auxiliary.R.ReindexedSubmoduleSystemMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable (A : ArithmeticModel)

open Classical in
def eliminationMatrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive Elimination2 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : Elimination2 ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      Elimination2 ι' (mapIntMatrix (eliminationMatrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      Elimination2 ι S a c (A.globalMapDefect (eliminationMatrix e v) S + X)
        (y + a (e none) * (FiniteRankModel.size2 S - FiniteRankModel.size2 (mapIntMatrix (eliminationMatrix e v) S)) - Real.log (1 + c (e none)))

def weightedEntropyBound {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FiniteRankModel.size2 (U j) + Real.binEntropy (FiniteRankModel.size2 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem split_of_option_equiv [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    Sieve.Split2 (eliminationMatrix e v) (Sieve.someInclusionMatrix e) (Sieve.extendVectorByOne e v) (Sieve.noneProjectionMatrix e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, eliminationMatrix, Sieve.someInclusionMatrix, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, eliminationMatrix, Sieve.columnMatrix2, Sieve.extendVectorByOne, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, eliminationMatrix, Sieve.someInclusionMatrix, Sieve.columnMatrix2, Sieve.extendVectorByOne, Sieve.noneProjectionMatrix,
        Matrix.one_apply]

private theorem Elimination2.unfold (h : A.Elimination2 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      Sieve.WeightedChain S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, Sieve.WeightedChain.empty2 S a c⟩
  | step e v S a c X y hWitness _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, Sieve.WeightedChain.prepend e (split_of_option_equiv e v) hWitness hT⟩

theorem Elimination2.ne_top_and_to_real_add_le {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs)
    (h : A.Elimination2 ι (LocalModels.productSub U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weightedEntropyBound U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.ne_top_and_to_real_add_le hU

omit [Fintype ι] in
private theorem mul_permMatrix_eq_submatrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * equivMatrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, equivMatrix]

private theorem dim_perm_matrix (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteRankModel.size2 (perm_matrix e S) = FiniteRankModel.size2 S := by
  refine le_antisymm (FiniteRankModel.dim_map_le _ _) ?_
  simpa only [PointFamily.perm_matrix_symm_of_eq rfl] using FiniteRankModel.dim_map_le (equivMatrix ℚ e.symm) (perm_matrix e S)

theorem Elimination2.perm_matrix (h : A.Elimination2 ι S a c X y) (e : ι ≃ κ) :
    A.Elimination2 κ (perm_matrix e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact Elimination2.nil κ _ _ _
  | step p v S a c X y hWitness hX =>
    have h₁ : mapIntMatrix (eliminationMatrix (p.trans e) v) (perm_matrix e S) = mapIntMatrix (eliminationMatrix p v) S := by
      simp only [mapIntMatrix, perm_matrix, SubmoduleModel.Sub.map_map2]
      congr 1
      rw [mul_permMatrix_eq_submatrix]
      ext j k
      simp [intMatrixCast, eliminationMatrix]
    have h₂ : A.globalMapDefect (eliminationMatrix (p.trans e) v) (perm_matrix e S) = A.globalMapDefect (eliminationMatrix p v) S := by
      simp only [globalMapDefect]
      congr 1
      funext ℓ
      rw [← A.extendedLocalDefect_reindex ℓ e (Equiv.refl _) (eliminationMatrix p v) S]
      rfl
    have := Elimination2.step (p.trans e) v (perm_matrix e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hWitness) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, dim_perm_matrix] at this
    simpa using this

theorem Elimination2.shift (h : A.Elimination2 ι S a c X y) (α : ℝ) :
    A.Elimination2 ι S (fun j => a j + α) c X (y + α * FiniteRankModel.size2 S) := by
  induction h with
  | nil ι S a c =>
    rw [PointFamily.eq_of_isEmpty S ⊥, FiniteRankModel.dim_bot, mul_zero, add_zero]
    exact Elimination2.nil ι _ _ _
  | step e v S a c X y hWitness _ ih =>
    convert Elimination2.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [hWitness j hj]) ih
      using 1
    ring

private theorem log_one_add_add_le (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem Elimination2.count2 (h : A.Elimination2 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.Elimination2 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, Elimination2.nil ι _ _ _⟩
  | step e v S a c X y hWitness _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, Elimination2.step e v S a (fun j => c j + c' j) X y' hWitness ?_⟩
    · have := log_one_add_add_le (c (e none)) (c' (e none))
      rw [Sieve.sum_option_equiv e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end ArithmeticModel
end AuxiliaryTheory
