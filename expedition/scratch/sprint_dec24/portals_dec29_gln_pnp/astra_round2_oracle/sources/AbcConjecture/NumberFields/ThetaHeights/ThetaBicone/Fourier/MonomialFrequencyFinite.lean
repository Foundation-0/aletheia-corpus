module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

namespace AbcNumberFields.ThetaHeights

variable {g M : ℕ}

private lemma slotTauFrequency_diag {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (j : Fin g) :
    slotTauFrequency n j j = ∑ s, slotShift n s j ^ 2 := by
  simp [slotTauFrequency, Matrix.sum_apply, sq]

private lemma slotShift_sq_le_trace {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    slotShift n s j ^ 2 ≤ ∑ i, slotTauFrequency n i i := by
  have diag_nonneg : ∀ i, 0 ≤ slotTauFrequency n i i := fun i => by
    rw [slotTauFrequency_diag]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc slotShift n s j ^ 2 ≤ ∑ t, slotShift n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => slotShift n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = slotTauFrequency n j j := (slotTauFrequency_diag n j).symm
    _ ≤ ∑ i, slotTauFrequency n i i :=
        Finset.single_le_sum (f := fun i => slotTauFrequency n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma abs_le_max_of_sq_le {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma abs_entry_le {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (hM : 0 < M)
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |slotShift n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((slotCharacteristic s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have ha1 : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((slotCharacteristic s).1 j).isLt
  have hu : slotShift n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (slotShift n s j)
    linarith
  · have := le_abs_self (slotShift n s j)
    linarith

theorem monomialFourierFinite_holds : MonomialFourierFinite g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : MonomialSlot m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : slotTauFrequency n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : slotShift n s j ^ 2 ≤ T := by
    have := slotShift_sq_le_trace n s j
    rwa [hn] at this
  have h1 := abs_le_max_of_sq_le hsq
  have h2 := abs_entry_le hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end AbcNumberFields.ThetaHeights
