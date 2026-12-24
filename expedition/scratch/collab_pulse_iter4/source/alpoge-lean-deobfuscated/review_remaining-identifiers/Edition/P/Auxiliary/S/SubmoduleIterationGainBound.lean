/- Reading edition
Defines a real gain quantity for submodule iteration data built from an injective integer
matrix, proves cone lower bounds for replicated subspaces by induction with geometric
weight sums, and deduces the gain is nonpositive.
-/

module

public import P.Auxiliary.C.ConeBoundsViaEliminationChains
import P.Auxiliary.C.ConeBoundsForBlockSumsAndReplicas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel}

structure SubmoduleIterationData (A : ArithmeticModel) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
  S : A.M.Sub ι
  word : A.Generated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.basicSubs
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  eq_blockSum : perm_matrix e (blockSum2 (blockSum2 (sharp_inequalities_and_all_degrees (mapIntMatrix g S)) (flat (mapIntMatrix g S))) (LocalModels.productSub U)) = blockSum2 S T

namespace SubmoduleIterationData
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : SubmoduleIterationData A ι κ₁ κ₂ μ θ)
def gain : ℝ := A.tau2 c.g c.S + A.tau2 (projLeft κ₁ κ₂) (mapIntMatrix c.g c.S) - FiniteRankModel.size2 c.S * c.r - logRowSupport c.g -
  ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j))
theorem discretize (q N : ℕ) {α s : ℝ} (h : A.HasConeLowerBound (replicate2 N c.S) (α - c.r) s) :
    A.HasConeLowerBound (replicate2 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FiniteRankModel.size2 c.S) + q * (s - N * ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j))) +
        (q + 1) * N * (A.tau2 c.g c.S + A.tau2 (projLeft κ₁ κ₂) (mapIntMatrix c.g c.S) - logRowSupport c.g)) := by
  have hw : A.Generated (mapIntMatrix c.g c.S) := generated_map _ c.word
  have hmid := ConeFamilies.hasBound_sub_binEntropy c.steps ⟨c.e, c.eq_blockSum⟩
    (by rw [ConeFamilies.mass_flat_add_mass_complement, ConeFamilies.mass_intMap_of_injective c.inj]) N h
  rw [← ConeFamilies.flat_replicateSum, ← ConeFamilies.projection_replicateSum] at hmid
  have hs := ConeFamilies.hasBound_replicate_succ (ConeFamilies.generated_replicateSum N hw) hmid q
  rw [ConeFamilies.tau_projection_replicateSum N hw, ← (ConeFamilies.equivBasis_replicate_replicateSum N _).mass_eq, ConeFamilies.mass_copies,
    ConeFamilies.mass_intMap_of_injective c.inj] at hs
  have hg := ConeFamilies.hasBound_replicate_of_map c.inj c.word c.bound (N * (q + 1))
    ((((ConeFamilies.equivBasis_replicate_replicateSum N _).symm.replicate2 (q + 1)).trans
      (ConeFamilies.copies_copies_reindex (q + 1) N _)).has_bound hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem geometric_weight_sum_succ (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem geometric_weight_sum_lower_bound {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLPos : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos hLPos k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ hLPos]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have hJNegInvLGeNegHalf : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ hLPos]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem iterate_bound_of_nonneg_gain (hc : 0 ≤ c.gain) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.HasConeLowerBound (replicate2 (L ^ k) c.S) α (α * (L ^ k * FiniteRankModel.size2 c.S) +
      c.gain * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (HasConeLowerBound.self2 (replicate2 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [ConeFamilies.mass_copies]
    simp
  | succ k ih =>
    have h := c.discretize (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j)) :=
      Finset.sum_nonneg fun j _ => ConeFamilies.binEntropy_mass_nonneg _
    rw [geometric_weight_sum_succ]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold gain
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem iteration_gain_nonpos : c.gain ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := exists_upper_bound_of_generated c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.gain)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.iterate_bound_of_nonneg_gain hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := geometric_weight_sum_lower_bound (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end SubmoduleIterationData

end ArithmeticModel
end AuxiliaryTheory
