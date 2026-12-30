module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Complex

private lemma levelRootOfUnity_one (M : ℕ) :
    levelRootOfUnity M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [levelRootOfUnity]

private lemma isPrimitiveRoot_levelRootOfUnity_one {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (levelRootOfUnity M 1) (M ^ 2) := by
  rw [levelRootOfUnity_one]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma exists_primitive_map_eq {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {ζ₀ : L} (hζ₀ : IsPrimitiveRoot ζ₀ (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = levelRootOfUnity M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i ζ₀) (M ^ 2) := hζ₀.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (isPrimitiveRoot_levelRootOfUnity_one hM).pow_eq_one
  have hmap : i (ζ₀ ^ j) = levelRootOfUnity M 1 := by rw [map_pow, hj]
  refine ⟨ζ₀ ^ j, ?_, hmap⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [hmap]
  exact isPrimitiveRoot_levelRootOfUnity_one hM

private lemma exists_coprime_eq_levelRootOfUnity {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = levelRootOfUnity M k := by
  obtain ⟨k, -, hk, hkz⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← hkz, levelRootOfUnity, mul_div_assoc]

theorem cyclotomicExponent_holds : CyclotomicExponent := by
  intro M hM L _ i s ⟨ζ₀, hζ₀⟩
  obtain ⟨ζ, hζ, hiζ⟩ := exists_primitive_map_eq hM i hζ₀
  obtain ⟨k, hk, hsζ⟩ := exists_coprime_eq_levelRootOfUnity hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, hiζ⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans hiζ.symm), hsζ]

end AbcNumberFields.ThetaHeights
