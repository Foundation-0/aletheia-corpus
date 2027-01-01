import Ising.Shared.Lattice.Currents.CurrentExpansion
import Ising.Shared.Lattice.Currents.CurrentConnectivity

/-!
# The switching lemma for double random currents (two-point source set)
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Weight identity: `w(m - n) w(n) = w(m) ∏_e C(m_e, n_e)` for `n ≤ m`. -/
theorem currentWeight_sub_mul_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (m n : E → ℕ)
    (h : n ≤ m) :
    currentWeight E J (m - n) * currentWeight E J n =
      currentWeight E J m * ((∏ e, (m e).choose (n e) : ℕ) : ℝ) := by
  unfold currentWeight
  rw [← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hle : n e ≤ m e := h e
  have hc := Nat.choose_mul_factorial_mul_factorial hle
  simp only [Pi.sub_apply]
  rw [← pow_sub_mul_pow (J e) hle, ← hc]
  push_cast
  have h1 : ((n e).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m e - n e).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (((m e).choose (n e) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hle).ne'
  field_simp

/-- Members of `piFinset fun e ↦ range (m e + 1)` are pointwise at most `m`. -/
theorem le_of_mem_piFinset_range {E : Finset (Sym2 V)} {m n : E → ℕ}
    (hn : n ∈ Fintype.piFinset fun e : E ↦ range (m e + 1)) : n ≤ m := fun e ↦
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn e))

/-- Reindexing pairs of currents `(n₁, n₂)` by `(n₁ + n₂, n₂)`, with `n₂ ≤ n₁ + n₂`. -/
def currentPairEquiv (E : Finset (Sym2 V)) :
    (Σ m : E → ℕ, ↥(Fintype.piFinset fun e : E ↦ range (m e + 1))) ≃ (E → ℕ) × (E → ℕ) where
  toFun s := (s.1 - s.2.1, s.2.1)
  invFun p := ⟨p.1 + p.2, p.2, by simp [Fintype.mem_piFinset]⟩
  left_inv s := by
    obtain ⟨m, n, hn⟩ := s
    exact Sigma.subtype_ext (tsub_add_cancel_of_le (le_of_mem_piFinset_range hn)) rfl
  right_inv p := by simp

open Classical in
/-- The double-current weight as a sum over the total current `m = n₁ + n₂`. -/
theorem doubleCurrentWeight_eq_tsum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (Q : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B Q = ∑' m : E → ℕ,
      if Q (currentGraph E m) ∧ currentSources E m = symmDiff A B then
        currentWeight E J m * ((2 ^ (∑ e, (m e - 1)) *
          #{H ∈ (univ.filter fun e : E ↦ 0 < m e).powerset |
            currentSources E (indCurrent E H) = B} : ℕ) : ℝ)
      else 0 := by
  unfold doubleCurrentWeight
  set f := Set.indicator {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
        currentSources E p.2 = B ∧ Q (currentGraph E (p.1 + p.2))}
      (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2) with hf
  have hs : Summable fun s ↦ f (currentPairEquiv E s) :=
    (currentPairEquiv E).summable_iff.2 (summable_doubleCurrent E J hJ _)
  rw [← (currentPairEquiv E).tsum_eq, hs.tsum_sigma]
  refine tsum_congr fun m ↦ ?_
  change ∑' n : ↥(Fintype.piFinset fun e : E ↦ range (m e + 1)), f (m - n, n) = _
  rw [Finset.tsum_subtype (Fintype.piFinset fun e : E ↦ range (m e + 1)) fun n ↦ f (m - n, n)]
  have hterm : ∀ n ∈ Fintype.piFinset (fun e : E ↦ range (m e + 1)), f (m - n, n) =
      if (Q (currentGraph E m) ∧ currentSources E m = symmDiff A B) ∧ currentSources E n = B
      then currentWeight E J m * ((∏ e, (m e).choose (n e) : ℕ) : ℝ) else 0 := by
    intro n hn
    have hle : n ≤ m := le_of_mem_piFinset_range hn
    have hadd := currentSources_add E (m - n) n
    rw [tsub_add_cancel_of_le hle] at hadd
    rw [hf, Set.indicator_apply, ← currentWeight_sub_mul_eq E J m n hle]
    refine if_congr ?_ rfl rfl
    simp only [Set.mem_ofPred_eq, tsub_add_cancel_of_le hle]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, by rw [hadd, h1, h2]⟩, h2⟩
    · rintro ⟨⟨h3, h4⟩, h2⟩
      refine ⟨?_, h2, h3⟩
      rw [h4, h2] at hadd
      exact (symmDiff_left_injective B hadd).symm
  rw [Finset.sum_congr rfl hterm, ← sum_choose_sources_eq]
  by_cases hQ : Q (currentGraph E m) ∧ currentSources E m = symmDiff A B
  · simp only [hQ, true_and, ite_true]
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  · simp [hQ]

/-- **Switching lemma.** For `c ≠ d` and an event `P` of the traced graph of `n₁ + n₂`,
`W^{A, {c,d}}[P] = W^{A Δ {c,d}, ∅}[P ∧ c ↔ d]`. -/
theorem doubleCurrentWeight_switch (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (c d : V) (hcd : c ≠ d)
    (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A {c, d} P =
      doubleCurrentWeight E J (symmDiff A {c, d}) ∅ (fun G ↦ P G ∧ G.Reachable c d) := by
  classical
  rw [doubleCurrentWeight_eq_tsum E J hJ, doubleCurrentWeight_eq_tsum E J hJ]
  refine tsum_congr fun m ↦ ?_
  have h0 : symmDiff (symmDiff A {c, d}) (∅ : Set V) = symmDiff A {c, d} := symmDiff_bot _
  rw [card_filter_sources_pair E hE _ c d hcd, ← currentGraph_eq_indCurrent, h0]
  by_cases hP : P (currentGraph E m) <;> by_cases hR : (currentGraph E m).Reachable c d <;>
    by_cases hS : currentSources E m = symmDiff A {c, d} <;> simp [hP, hR, hS]

end Ising3D
