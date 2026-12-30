module

public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation
import AbcConjecture.Foundations.Places.DegreeExistence.Cycle.Slots

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable {A : Arith}

structure Cycle (A : Arith) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.Word S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.steps
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  closes : perm e (subDirectSum (subDirectSum (sharp (img g S)) (flat (img g S))) (HarderNarasimhan.directSumSub U)) = subDirectSum S T

namespace Cycle
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : Cycle A ι κ₁ κ₂ μ θ)
def gain : ℝ := A.tau c.g c.S + A.tau (fstProjMatrix κ₁ κ₂) (img c.g c.S) - FiniteLengthSystem.lg c.S * c.r - sumLogRowSupport c.g -
  ∑ j, Real.binEntropy (FiniteLengthSystem.lg (c.U j))
theorem round (q N : ℕ) {α s : ℝ} (h : A.Closable (copies N c.S) (α - c.r) s) :
    A.Closable (copies (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FiniteLengthSystem.lg c.S) + q * (s - N * ∑ j, Real.binEntropy (FiniteLengthSystem.lg (c.U j))) +
        (q + 1) * N * (A.tau c.g c.S + A.tau (fstProjMatrix κ₁ κ₂) (img c.g c.S) - sumLogRowSupport c.g)) := by
  have hw : A.Word (img c.g c.S) := word_map _ c.word
  have hl := (DegreeCycle.length_flat_add_length_sharp (img c.g c.S)).trans (DegreeCycle.length_img c.inj c.S)
  have hmid := DegreeCycle.closable_middle c.steps ⟨c.e, c.closes⟩ hl N h
  rw [← DegreeCycle.flat_cutCopies, ← DegreeCycle.sharp_cutCopies] at hmid
  have hslots := DegreeCycle.closable_slots (DegreeCycle.word_cutCopies N hw) hmid q
  rw [DegreeCycle.tau_cutCopies N hw, ← (DegreeCycle.iso_cutCopies N _).lg_eq, DegreeCycle.length_copies₂, DegreeCycle.length_img c.inj] at hslots
  have e := ((DegreeCycle.iso_cutCopies N (img c.g c.S)).symm.copies (q + 1)).trans (DegreeCycle.iso_copies_mul _ _ _)
  refine (DegreeCycle.closable_copies_of_closable_copies_img c.inj c.word c.bound _ (e.closable hslots)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem sum_depth_succ (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem le_sum_depth {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL0 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL0]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos hL0 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem run (hc : 0 ≤ c.gain) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.Closable (copies (L ^ k) c.S) α
    (α * (L ^ k * FiniteLengthSystem.lg c.S) + c.gain * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (Closable.closable_mul_length _ α).mono (by rw [DegreeCycle.length_copies₂]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, sum_depth_succ]
    refine (c.round q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (FiniteLengthSystem.lg (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => DegreeCycle.binEntropy_length_nonneg _)
    unfold gain
    push_cast
    rw [pow_succ]
    linarith

theorem gain_nonpos : c.gain ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.gain := not_le.1 hpos
  obtain ⟨B, hB⟩ := exists_prepared c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.gain))
  have hk0 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have hBk : 2 * B < k * c.gain := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.run hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (le_sum_depth hk0 (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end Cycle

end Arith
end AbcFoundations
