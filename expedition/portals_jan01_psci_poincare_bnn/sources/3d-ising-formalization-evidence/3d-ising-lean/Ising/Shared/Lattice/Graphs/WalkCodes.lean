import Ising.Shared.Pressure.Convergence.AnisoGasDefs

/-!
# Coding a walk without reversals by its runs along one axis
-/

namespace Ising3D

/-- A nonnegative run along `k` extended by one forward step. -/
theorem runSteps_add_one_of_nonneg (k : Fin 3) {n : ℤ} (hn : 0 ≤ n) :
    runSteps k (n + 1) = (k, true) :: runSteps k n := by
  have h1 : (n + 1).natAbs = n.natAbs + 1 := by omega
  rw [runSteps, runSteps, h1, List.replicate_succ]
  simp [hn, show (0 : ℤ) ≤ n + 1 by omega]

/-- A nonpositive run along `k` extended by one backward step. -/
theorem runSteps_sub_one_of_nonpos (k : Fin 3) {n : ℤ} (hn : n ≤ 0) :
    runSteps k (n - 1) = (k, false) :: runSteps k n := by
  rcases hn.lt_or_eq with hn | rfl
  · have h1 : (n - 1).natAbs = n.natAbs + 1 := by omega
    rw [runSteps, runSteps, h1, List.replicate_succ]
    rw [decide_eq_false (show ¬ (0 : ℤ) ≤ n - 1 by omega), decide_eq_false (not_le.2 hn)]
  · rfl

/-- A walk without reversals is an initial run along `k` followed by blocks, each a step off
the axis `k` followed by a run along `k`. -/
theorem exists_expandCode (k : Fin 3) (l : List (Fin 3 × Bool))
    (hnb : l.IsChain fun s s' ↦ ¬ (s.1 = s'.1 ∧ s.2 ≠ s'.2)) :
    ∃ (n₀ : ℤ) (bl : List ((Fin 3 × Bool) × ℤ)),
      (∀ p ∈ bl, p.1.1 ≠ k) ∧ expandCode k n₀ bl = l := by
  induction l with
  | nil => exact ⟨0, [], by simp, rfl⟩
  | cons s l ih =>
    obtain ⟨n₀, bl, hbl, heq⟩ := ih hnb.tail
    by_cases hs : s.1 = k
    · obtain ⟨d, σ⟩ := s
      simp only at hs
      subst hs
      rcases eq_or_ne n₀ 0 with rfl | hn
      · cases σ
        · refine ⟨-1, bl, hbl, ?_⟩
          rw [expandCode, show (-1 : ℤ) = 0 - 1 by norm_num,
            runSteps_sub_one_of_nonpos _ le_rfl, List.cons_append, ← expandCode, heq]
        · refine ⟨1, bl, hbl, ?_⟩
          rw [expandCode, show (1 : ℤ) = 0 + 1 by norm_num,
            runSteps_add_one_of_nonneg _ le_rfl, List.cons_append, ← expandCode, heq]
      · have hl : ∃ t, l = (d, decide (0 ≤ n₀)) :: t := by
          obtain ⟨m, hm⟩ : ∃ m, n₀.natAbs = m + 1 := ⟨n₀.natAbs - 1, by omega⟩
          rw [← heq, expandCode, runSteps, hm, List.replicate_succ, List.cons_append]
          exact ⟨_, rfl⟩
        obtain ⟨t, rfl⟩ := hl
        have hσ : σ = decide (0 ≤ n₀) := by
          have h := (List.isChain_cons_cons.1 hnb).1
          simp only [true_and, ne_eq, not_not] at h
          exact h
        subst hσ
        rcases le_or_gt 0 n₀ with h0 | h0
        · refine ⟨n₀ + 1, bl, hbl, ?_⟩
          rw [expandCode, runSteps_add_one_of_nonneg _ h0, List.cons_append, ← expandCode, heq,
            decide_eq_true h0]
        · refine ⟨n₀ - 1, bl, hbl, ?_⟩
          rw [expandCode, runSteps_sub_one_of_nonpos _ h0.le, List.cons_append, ← expandCode,
            heq, decide_eq_false (not_le.2 h0)]
    · refine ⟨0, (s, n₀) :: bl, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hs
        · exact hbl p hp
      · rw [← heq]
        rfl

/-- The weight of a run along `k`. -/
theorem prod_map_runSteps (k : Fin 3) (β : Fin 3 → ℝ) (n : ℤ) :
    ((runSteps k n).map fun s ↦ β s.1).prod = β k ^ n.natAbs := by
  rw [runSteps, List.map_replicate, List.prod_replicate]

/-- The weight of a coded walk. -/
theorem prod_map_expandCode (k : Fin 3) (β : Fin 3 → ℝ) (n₀ : ℤ)
    (bl : List ((Fin 3 × Bool) × ℤ)) :
    ((expandCode k n₀ bl).map fun s ↦ β s.1).prod =
      β k ^ n₀.natAbs * (bl.map fun p ↦ β p.1.1 * β k ^ p.2.natAbs).prod := by
  rw [expandCode, List.map_append, List.prod_append, prod_map_runSteps]
  congr 1
  induction bl with
  | nil => rfl
  | cons p bl ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons,
      prod_map_runSteps, List.map_cons, List.prod_cons, mul_assoc]

/-- The displacement of a run along `k`. -/
theorem sum_map_stepVec_runSteps (k : Fin 3) (n : ℤ) :
    ((runSteps k n).map stepVec).sum = n • unitVec k := by
  rw [runSteps, List.map_replicate, List.sum_replicate, stepVec]
  rcases le_or_gt 0 n with h | h
  · rw [ite_eq_left (decide_eq_true h), ← natCast_zsmul, Int.natAbs_of_nonneg h]
  · rw [ite_eq_right (by simpa using h), smul_neg, ← natCast_zsmul, ← neg_smul,
      Int.ofNat_natAbs_of_nonpos h.le, neg_neg]

/-- The displacement of a coded walk. -/
theorem sum_map_stepVec_expandCode (k : Fin 3) (n₀ : ℤ) (bl : List ((Fin 3 × Bool) × ℤ)) :
    ((expandCode k n₀ bl).map stepVec).sum =
      (n₀ + (bl.map fun p ↦ p.2).sum) • unitVec k + (bl.map fun p ↦ stepVec p.1).sum := by
  rw [expandCode, List.map_append, List.sum_append, sum_map_stepVec_runSteps, add_smul,
    add_assoc]
  congr 1
  induction bl with
  | nil => simp
  | cons p bl ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      sum_map_stepVec_runSteps, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      add_smul]
    abel

end Ising3D
