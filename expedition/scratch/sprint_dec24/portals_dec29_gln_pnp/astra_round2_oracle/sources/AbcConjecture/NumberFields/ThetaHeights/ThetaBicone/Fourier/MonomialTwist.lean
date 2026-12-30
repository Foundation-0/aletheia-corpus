module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) :
    MonomialSlot m ≃ MonomialSlot (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem slotCharacteristic_slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (s : MonomialSlot m) :
    slotCharacteristic (slotEquiv σ m s) = σ (slotCharacteristic s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem isRight_slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (s : MonomialSlot m) :
    (slotEquiv σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem slotShift_slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) :
    slotShift (n ∘ (slotEquiv σ m).symm) (slotEquiv σ m s) = slotShift n s := by
  funext j
  simp [slotShift, slotCharacteristic_slotEquiv, hσ]

private theorem slotTauFrequency_slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) :
    slotTauFrequency (n ∘ (slotEquiv σ m).symm) = slotTauFrequency n := by
  unfold slotTauFrequency
  exact (Fintype.sum_equiv (slotEquiv σ m) _ _ fun s => by
    rw [slotShift_slotEquiv σ hσ]).symm

private theorem slotZFrequency_slotEquiv (σ : Characteristic g M ≃ Characteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) :
    slotZFrequency (n ∘ (slotEquiv σ m).symm) = slotZFrequency n := by
  unfold slotZFrequency
  exact (Fintype.sum_equiv (slotEquiv σ m) _ _ fun s => by
    rw [slotShift_slotEquiv σ hσ, isRight_slotEquiv]).symm

private theorem slotPhase_eq_zpow (hM : 0 < M)
    {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ) :
    slotPhase n = levelRootOfUnity M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((slotCharacteristic s).1 j : ℕ) : ℤ)) * (((slotCharacteristic s).2 j : ℕ) : ℤ)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [slotPhase, levelRootOfUnity, ← Complex.exp_int_mul]
  congr 1
  simp only [slotShift, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem map_levelRootOfUnity_zpow (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k) (t : ℤ) :
    φ (levelRootOfUnity M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, levelRootOfUnity, Complex.exp_int_mul]

private theorem exponent_term (M k a b r d : ℕ) (t : ℤ) (hM0 : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem map_slotPhase (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k)
    {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ) :
    φ (slotPhase n) = (∏ s : MonomialSlot m, twistScalar M k (slotCharacteristic s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, slotShift n s j *
        ((k * ((slotCharacteristic s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [slotPhase_eq_zpow hM, map_levelRootOfUnity_zpow φ k hφ]
  simp only [twistScalar, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((slotCharacteristic s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [slotShift, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact exponent_term M k _ _ _ _ _ hM0 (Nat.mod_add_div _ _)

private theorem prod_twistScalar_slot (k : ℕ)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (twistScalar M k) (twistScalar M k) x ^ m x =
      ∏ s : MonomialSlot m, twistScalar M k (slotCharacteristic s) := by
  rw [Fintype.prod_sigma]
  simp only [slotCharacteristic, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem monomialFourierTwist_holds (g M : ℕ) (hM : 0 < M) : MonomialFourierTwist g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := slotEquiv σ m
  let E : (MonomialSlot m → Fin g → ℤ) ≃
      (MonomialSlot (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have hfinP : Finite {n : MonomialSlot m → Fin g → ℤ //
      slotTauFrequency n = A ∧ slotZFrequency n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : MonomialSlot m → Fin g → ℤ //
      slotTauFrequency n = A ∧ slotZFrequency n = v}
  have hcoeff : monomialFourierCoeff (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : MonomialSlot m → Fin g → ℤ // slotTauFrequency n = A ∧ slotZFrequency n = v},
        slotPhase (E n.1) := by
    have key : ∀ n, (slotTauFrequency n = A ∧ slotZFrequency n = v) ↔
        (slotTauFrequency (E n) = A ∧ slotZFrequency (E n) = v) := fun n => by
      rw [hE, slotTauFrequency_slotEquiv σ hσ1, slotZFrequency_slotEquiv σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : MonomialSlot
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // slotTauFrequency n' = A ∧
        slotZFrequency n' = v} => slotPhase n'.1).symm
  rw [hcoeff, monomialFourierCoeff, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    prod_twistScalar_slot]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_slotPhase hM φ k hφ, hE, slotPhase]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, slotShift_slotEquiv σ hσ1, slotCharacteristic_slotEquiv, hσ, twistCharacteristic]

end AbcNumberFields.ThetaHeights
