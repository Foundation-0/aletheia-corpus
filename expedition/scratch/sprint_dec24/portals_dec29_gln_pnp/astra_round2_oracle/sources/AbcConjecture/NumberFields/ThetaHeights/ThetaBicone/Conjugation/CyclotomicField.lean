module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

private theorem levelRootOfUnity_eq_pow (M k : ℕ) :
    levelRootOfUnity M k = levelRootOfUnity M 1 ^ k := by
  unfold levelRootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem levelRootOfUnity_isPrimitiveRoot {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (levelRootOfUnity M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold levelRootOfUnity
  convert h using 2
  push_cast
  ring

private theorem levelRootOfUnity_one_mem (M : ℕ) :
    levelRootOfUnity M 1 ∈ levelCyclotomicField M :=
  Subfield.subset_closure rfl

private theorem map_levelRootOfUnity_mem {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (levelRootOfUnity M 1) ∈ levelCyclotomicField M := by
  have hω := levelRootOfUnity_isPrimitiveRoot hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hpow : ψ (levelRootOfUnity M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one hpow
  rw [← hi]
  exact Subfield.pow_mem _ (levelRootOfUnity_one_mem M) i

private theorem map_mem_levelCyclotomicField {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ levelCyclotomicField M) : ψ x ∈ levelCyclotomicField M := by
  have hle : levelCyclotomicField M ≤ (levelCyclotomicField M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact map_levelRootOfUnity_mem hM ψ
  exact hle hx

private theorem twistScalar_eq_pow {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : Characteristic g M) :
    twistScalar M k c = levelRootOfUnity M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold twistScalar levelRootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem twistScalar_mem {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : Characteristic g M) :
    twistScalar M k c ∈ levelCyclotomicField M := by
  rw [twistScalar_eq_pow hM]
  exact Subfield.pow_mem _ (levelRootOfUnity_one_mem M) _

theorem cyclotomicFieldFacts_holds : CyclotomicFieldFacts := fun _ _ hM =>
  ⟨fun ψ _ hx => map_mem_levelCyclotomicField hM ψ hx, fun k c => twistScalar_mem hM k c⟩

end AbcNumberFields.ThetaHeights
