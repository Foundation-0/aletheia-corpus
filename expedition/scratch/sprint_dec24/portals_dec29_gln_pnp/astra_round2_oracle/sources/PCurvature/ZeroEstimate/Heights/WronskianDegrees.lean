import PCurvature.ZeroEstimate.Heights.HilbertFunction
import PCurvature.ZeroEstimate.Heights.IndependenceBoundKey

namespace PCurvatureTheory.Zero.Heights
open Polynomial IntermediateField
variable {κ K ι ν : Type} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι] {δ N W h : ℕ}

theorem wronskian_low (q : κ[X]) {A : Matrix ι ι K[X]} (hA : ∀ a b, (A a b).natDegree ≤ δ) (o : Fin N × ι × ι → Fin W) :
    wronskian (q.map (algebraMap κ K)) A (o ·) ∈ low κ (entries δ A) (Fintype.card (Fin N × ι × ι) * W) := by
  have hA (a b k) : (A a b).coeff k ∈ low κ (entries δ A) 1 := by
    by_cases hk : k < δ + 1
    · exact low_self (a := entries δ A) (a, b, ⟨k, hk⟩)
    · simp [coeff_eq_zero_of_natDegree_lt ((hA a b).trans_lt (not_lt.1 hk))]
  have H (G : Matrix ι ι K[X]) (hG : ∀ a b k, (G a b).coeff k ∈ low κ (entries δ A) 0) (i : ℕ) :
      ∀ a b k, ((nabla (q.map (algebraMap κ K)) A)^[i] G a b).coeff k ∈ low κ (entries δ A) i := by
    induction i with
    | zero => exact hG
    | succ i ih =>
      intro a b k
      rw [Function.iterate_succ_apply', nabla]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul, coeff_add, finsetSum_coeff, coeff_mul,
        coeff_map, coeff_derivative, ← Algebra.smul_def]
      exact add_mem (sum_mem fun _ _ => Submodule.smul_mem _ _ (low_mul (ih ..) (add_mem (by rw [← map_natCast (algebraMap κ K)]; apply low_const) low_one)))
        (sum_mem fun _ _ => sum_mem fun _ _ => low_mul (ih ..) (hA ..))
  rw [wronskian, Matrix.det_apply]
  refine sum_mem fun s _ => Submodule.smul_of_tower_mem _ _ (low_prod (fun b => low_mono (o (s b)).2.le ?_) _)
  rw [Matrix.of_apply, Matrix.trace, finsetSum_coeff]
  refine sum_mem fun _ _ => H _ (fun _ _ k => ?_) ..
  rw [Matrix.single_apply]
  split_ifs
  · rw [coeff_X_pow]; split_ifs; exacts [low_one, zero_mem _]
  · simp

open scoped algebraAdjoinAdjoin in
theorem exists_maximal [Finite ν] (x : ν → K) {w : Fin h → K} (hw : LinearIndependent κ w) (j₀ : Fin h) :
    ∃ I : Set ν, LinearIndependent (adjoin κ (x '' I)) w ∧
      ∀ i, ∃ c : Fin h → (adjoin κ (x '' I))[X], c ≠ 0 ∧ ∑ j, w j * aeval (x i) (c j) = 0 := by
  obtain ⟨I, hI⟩ := exists_maximal_of_wellFoundedGT (fun I : Set ν => LinearIndependent (Algebra.adjoin κ (x '' I)) w) ⟨∅, by
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    choose c hc using fun j => show ∃ c, algebraMap κ K c = g j by simpa [Algebra.mem_bot] using (g j).2
    have := Fintype.linearIndependent_iff.1 hw c (by simp only [Algebra.smul_def, hc]; exact hg) j
    exact Subtype.ext (by simp [← hc, this])⟩
  refine ⟨I, (LinearIndependent.iff_fractionRing _ _).1 hI.1, fun i => ?_⟩
  by_cases hi : i ∈ I
  · refine ⟨fun _ => X - C ⟨x i, subset_adjoin _ _ ⟨i, hi, rfl⟩⟩, fun e => X_sub_C_ne_zero _ (congr_fun e j₀), by simp⟩
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 (hI.not_prop_of_gt (Set.ssubset_insert hi))
  have H : Algebra.adjoin κ (x '' insert i I) ≤ (aeval (R := adjoin κ (x '' I)) (x i)).range.restrictScalars κ := Algebra.adjoin_le <| by
    rintro _ ⟨k, rfl | hk, rfl⟩
    exacts [⟨X, aeval_X _⟩, ⟨C ⟨x k, subset_adjoin _ _ ⟨k, hk, rfl⟩⟩, aeval_C ..⟩]
  choose c hc using fun j => show ∃ c : (adjoin κ (x '' I))[X], aeval (x i) c = g j from H (g j).2
  exact ⟨c, fun e => hj (Subtype.ext (by simp [← hc, e])), by simp only [hc, mul_comm (w _)]; exact hg⟩

theorem sum_ne_zero {w : Fin h → K} (hw : LinearIndependent κ w) {c : Fin h → κ[X]} (hc : c ≠ 0) :
    ∑ j, C (w j) * (c j).map (algebraMap κ K) ≠ 0 := fun e =>
  hc <| funext fun j => Polynomial.ext fun k => Fintype.linearIndependent_iff.1 hw (fun j => (c j).coeff k)
    (by simpa [Algebra.smul_def, mul_comm (w _)] using congr(($e).coeff k)) j

end PCurvatureTheory.Zero.Heights
