module

public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace DegreeRuns

theorem negMulLog_le_tangent {w m N : ℝ} (hw : 0 ≤ w) (hwm : w ≤ m) (hN : 0 < N) :
    Real.negMulLog w ≤ w * (Real.log N - Real.log m) + (m / N - w) := by
  rcases hw.eq_or_lt with rfl | hw
  · simpa using div_nonneg hwm hN.le
  · have hm : 0 < m := hw.trans_le hwm
    have h := Real.log_le_sub_one_of_pos (show 0 < m / (N * w) by positivity)
    rw [Real.log_div hm.ne' (by positivity), Real.log_mul hN.ne' hw.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hw.le
    have e : w * (m / (N * w) - 1) = m / N - w := by field_simp
    rw [e] at h'
    rw [Real.negMulLog]
    linarith

theorem sum_negMulLog_le {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine (Finset.sum_le_sum fun i hi =>
    negMulLog_le_tangent (hw i) (Finset.single_le_sum (fun j _ => hw j) hi) hN).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Real.negMulLog]
  field_simp
  ring

def meets {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

theorem meets_eq_card {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) :
    meets v j = (Finset.univ.filter fun i => v j i ≠ 0).card := by
  rw [meets, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v j i = 0 <;> simp [h]

theorem couplingLogRatioSumCost_nonneg {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}
    (h : IsCouplingForMatrix v sh w) : 0 ≤ couplingLogRatioSumCost v w := by
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · refine mul_nonneg (h.nonneg j i) ?_
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  · refine Real.negMulLog_nonneg (h.nonneg j i) ?_
    rw [← h.row j]
    exact Finset.single_le_sum (fun i _ => h.nonneg j i) (Finset.mem_univ i)

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

section Plan
variable (h : IsCouplingForMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem coupling_inl_eq_zero_of_ne {j j' : ρ} (hj : j ≠ j') : w j (.inl j') = 0 :=
  h.supp j _ (by simp [Matrix.one_apply_ne hj])

theorem coupling_inl_self (j : ρ) : w j (.inl j) = u j := by
  have := h.col (.inl j)
  rwa [Finset.sum_eq_single j (fun j' _ hj => coupling_inl_eq_zero_of_ne h hj) (by simp)] at this

theorem sum_coupling_inr (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  have := h.row j
  rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun j' _ hj => coupling_inl_eq_zero_of_ne h hj.symm) (by simp),
    coupling_inl_self h] at this
  linarith

theorem couplingLogRatioSumCost_eq : couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [couplingLogRatioSumCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun j' _ hj => by simp [coupling_inl_eq_zero_of_ne h hj.symm]) (by simp),
    coupling_inl_self h, Finset.sum_add_distrib]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply_eq, Int.cast_one, abs_one,
    Real.log_one]
  ring

theorem coupling_row_entropy_le (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + meets v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0 with hs
  have hoff : ∀ i ∈ Finset.univ, i ∉ s → w j (.inr i) = 0 := fun i _ hi =>
    h.supp j _ (by simpa [hs] using hi)
  have hsum : ∑ i ∈ s, w j (.inr i) = 1 - u j := by
    rw [Finset.sum_subset s.subset_univ hoff, sum_coupling_inr h]
  have hent := sum_negMulLog_le s (fun i => w j (.inr i)) fun i => h.nonneg j _
  rw [hsum, Finset.sum_subset s.subset_univ fun i hi hi' => by rw [hoff i hi hi', Real.negMulLog_zero]] at hent
  have hu : 0 ≤ u j := coupling_inl_self h j ▸ h.nonneg j _
  have hlog : Real.log s.card ≤ Real.log (c + meets v j : ℕ) := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      rw [meets_eq_card]
      exact_mod_cast Nat.le_add_left _ _
  have hpos := mul_nonneg hu (Real.log_natCast_nonneg s.card)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

theorem coupling_weak_duality {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hterm : ∀ j i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ lam i * w j (.inr i) - a j * w j (.inr i) := by
    intro j i
    by_cases h0 : v j i = 0
    · simp [h.supp j (.inr i) h0]
    · have := mul_le_mul_of_nonneg_left (hl j i h0) (h.nonneg j (.inr i))
      linarith
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm j i).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coupling_inr h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h.col, Sum.elim_inr]

theorem couplingLogRatioSumCost_le {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) (c : ρ → ℕ) :
    couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w ≤ ∑ i, lam i * sh i - ∑ j, a j +
      ∑ j, (a j * u j + Real.binEntropy (u j)) + ∑ j, Real.log (c j + meets v j : ℕ) := by
  have h1 := coupling_weak_duality h hl
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => coupling_row_entropy_le h (c j) j
  rw [couplingLogRatioSumCost_eq h]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1 h2 ⊢
  linarith

end Plan

end DegreeRuns
end AbcFoundations
