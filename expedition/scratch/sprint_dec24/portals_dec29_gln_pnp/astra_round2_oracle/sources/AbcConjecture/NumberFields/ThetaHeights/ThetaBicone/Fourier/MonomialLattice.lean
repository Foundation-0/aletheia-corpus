module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g M : ℕ}

private lemma mul_slotShift (hM : 0 < M) {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    (M : ℚ) * slotShift n s j =
      (((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [slotShift]
  push_cast
  field_simp

private lemma slotPhase_eq_zpow (hM : 0 < M) {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) :
    slotPhase n = levelRootOfUnity M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        (((slotCharacteristic s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, slotShift n s j * (((slotCharacteristic s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        (((slotCharacteristic s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := mul_slotShift hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [slotPhase, hq, levelRootOfUnity, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma slotPhase_mem (hM : 0 < M) {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : slotPhase n ∈ levelCyclotomicField M := by
  rw [slotPhase_eq_zpow hM]
  exact Subfield.zpow_mem (levelCyclotomicField M)
    (Subfield.subset_closure (Set.mem_singleton (levelRootOfUnity M 1))) _

private lemma slotTauFrequency_isSymm {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : (slotTauFrequency n).IsSymm := by
  ext j k
  simp [slotTauFrequency, Matrix.sum_apply, mul_comm]

private lemma den_mul_slotTauFrequency (hM : 0 < M)
    {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * slotTauFrequency n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * slotTauFrequency n j k =
      ((∑ s, ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((slotCharacteristic s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [slotTauFrequency, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := mul_slotShift hM n s j
    have hk := mul_slotShift hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma den_mul_slotZFrequency (hM : 0 < M)
    {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * slotZFrequency n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * slotZFrequency n j =
      ((∑ s : MonomialSlot m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [slotZFrequency, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := mul_slotShift hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem monomialFourierLattice_holds : MonomialFourierLattice g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : MonomialSlot m → Fin g → ℤ | slotTauFrequency n = A ∧ slotZFrequency n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : MonomialSlot m → Fin g → ℤ //
      slotTauFrequency n = A ∧ slotZFrequency n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : MonomialSlot m → Fin g → ℤ //
      slotTauFrequency n = A ∧ slotZFrequency n = v}
  refine ⟨?_, fun hne => ?_⟩
  · rw [monomialFourierCoeff, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => slotPhase_mem hM n.1
  · obtain ⟨n, hA, hv⟩ : ∃ n : MonomialSlot m → Fin g → ℤ,
        slotTauFrequency n = A ∧ slotZFrequency n = v := by
      by_contra h
      apply hne
      have : IsEmpty {n : MonomialSlot m → Fin g → ℤ //
          slotTauFrequency n = A ∧ slotZFrequency n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [monomialFourierCoeff, tsum_empty]
    subst hA hv
    exact ⟨slotTauFrequency_isSymm n, den_mul_slotTauFrequency hM n,
      den_mul_slotZFrequency hM n⟩

end AbcNumberFields.ThetaHeights
