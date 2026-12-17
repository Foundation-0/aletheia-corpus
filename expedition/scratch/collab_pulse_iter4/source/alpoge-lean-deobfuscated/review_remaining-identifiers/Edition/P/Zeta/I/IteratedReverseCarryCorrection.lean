/- Reading edition
Applies reverse carry corrections over a finite set of places, preserving joint
nondegeneracy and bounding the total distance by the sum of per-place errors.
-/

module

public import P.Zeta.S.SingleLowerCoordinateShiftControl

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.SingleLowerShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Carry
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem reverse_carry_translate_lo (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    reverseCarry e a (translateSlot e 1 c b) d π = reverseCarry e a b d π := by
  simp only [reverseCarry, translate_lo_apply_up]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem reverse_carry_erase_low (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    reverseCarry e a (e.nonLowerPart b) (e.nonLowerPart d) π = reverseCarry e a b d π := by
  simp [reverseCarry, PairDecomposition.nonLowerPart, up_not_low e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem abs_reverse_carry_le_one {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(reverseCarry e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : reverseCarry e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def correctReverseCarries (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  translateSlot e 1 (fun π => if π ∈ s then -reverseCarry e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem correct_reverse_carries_empty (a : ℕ) (b : Box M) (d : Box m) : correctReverseCarries e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -reverseCarry e a b d π else 0) = 0 := by
    funext π
    simp
  rw [correctReverseCarries, this, translate_lo_zero]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem correct_reverse_carries_insert (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    correctReverseCarries e a (insert π s) b d =
      shiftSingleLow e π (fun c => -reverseCarry e a c.1 c.2 π) (correctReverseCarries e a s b d) d := by
  unfold shiftSingleLow correctReverseCarries
  rw [translate_lo_translate_lo]
  congr 1
  funext π'
  simp only [Pi.add_apply, erase_low_translate_lo, reverse_carry_erase_low, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem correct_reverse_carries_univ (a : ℕ) (b : Box M) (d : Box m) :
    correctReverseCarries e a Finset.univ b d = translateSlot e 1 (fun π => -reverseCarry e a b d π) b := by
  simp [correctReverseCarries]

end Carry

section Loop
variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : PairDecomposition Pl Rest σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem reverse_correction_nondeg_and_dist_le {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.VanishingWeights sc (M α) (st' α)) (y₀ : StructuralData w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : SampleDomain → Box M} {X : SampleDomain → Box m} (hAIdentity : Uniform2 (pair2 A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * entropyScale (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (pair2 (fun o => e.nonLowerPart (A o)) (fun o => e.nonLowerPart (X o))) ≤ sc.G) (s : Finset Pl) :
    Uniform2 (pair2 (fun o => correctReverseCarries e a s (A o) (X o)) X) ∧
      dist ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y A ⊞₂ (reweight 1 e.nonLowerPart y₀).Y X)
        ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y (fun o => correctReverseCarries e a s (A o) (X o)) ⊞₂
          (reweight 1 e.nonLowerPart y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [correct_reverse_carries_empty, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact hAIdentity
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => correctReverseCarries e a (insert π s) (A o) (X o)) =
        fun o => shiftSingleLow e π (fun c => -reverseCarry e a c.1 c.2 π) (correctReverseCarries e a s (A o) (X o)) (X o) :=
      funext fun o => correct_reverse_carries_insert e a hπ (A o) (X o)
    rw [heq]
    refine ⟨shift_single_low_nondegenerate e hu π _, ?_⟩
    have hFunEq : (fun o => e.nonLowerPart (correctReverseCarries e a s (A o) (X o))) = fun o => e.nonLowerPart (A o) :=
      funext fun o => erase_low_translate_lo e _ _
    have hEntropyLeG : H (pair2 (fun o => e.nonLowerPart (correctReverseCarries e a s (A o) (X o))) (fun o => e.nonLowerPart (X o))) ≤ sc.G := by
      rw [hFunEq]
      exact hH
    have step := shift_single_low_dist_le e J' y₀ hu π (fun c => -reverseCarry e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact abs_reverse_carry_le_one e ha c.1 c.2 π) (hM π) hEntropyLeG
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y A ⊞₂ (reweight 1 e.nonLowerPart y₀).Y X)
      ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y (fun o => correctReverseCarries e a s (A o) (X o)) ⊞₂
          (reweight 1 e.nonLowerPart y₀).Y X)
      ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y
          (fun o => shiftSingleLow e π (fun c => -reverseCarry e a c.1 c.2 π) (correctReverseCarries e a s (A o) (X o)) (X o)) ⊞₂
          (reweight 1 e.nonLowerPart y₀).Y X), hδ π]

end Loop
end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
