module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def coeffSubring (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma mem_coeffSubring {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ coeffSubring ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma C_mem_coeffSubring {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ coeffSubring ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma X_mem_coeffSubring {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ coeffSubring ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aeval_mem_coeffSubring {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ coeffSubring ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ coeffSubring ι K :=
  eval₂_mem (fun m _ => C_mem_coeffSubring (hR m)) hs

private def untwistSubstitution (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) :
    Characteristic g M ⊕ Characteristic g M →
      MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma biconeTwist_aeval_untwist (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    biconeTwist σ ε (aeval (untwistSubstitution σ ε) R) = R := by
  have h : (biconeTwist σ ε).comp (aeval (untwistSubstitution σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [untwistSubstitution, biconeTwist, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma twistScalar_ne_zero (k : ℕ) (c : Characteristic g M) : twistScalar M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eval_untwist (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    eval (φ ∘ Sum.elim (thetaConstant M τ) (fun c => thetaFunction M τ z c))
      (aeval (untwistSubstitution σ ε) R) = eval (untwistedConjugate φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (thetaConstant M τ) (fun c => thetaFunction M τ z c))).comp
      (aeval (untwistSubstitution σ ε)) = aeval (untwistedConjugate φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [untwistSubstitution, untwistedConjugate, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma eval_untwistedConjugate_of_cyclotomic (hF : CyclotomicFieldFacts) (hM : 0 < M)
    (hT : CyclotomicBiconeTwist g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k)
    (σ : Characteristic g M ≃ Characteristic g M) (hσ : ∀ c, σ c = twistCharacteristic hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (hQ : Q ∈ thetaBiconeIdeal g M) (hQK : ∀ m, Q.coeff m ∈ levelCyclotomicField M) :
    eval (untwistedConjugate φ σ (twistScalar M k) τ z) Q = 0 := by
  set ε := twistScalar M k with hε
  set K := levelCyclotomicField M
  set U := aeval (untwistSubstitution σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have hid : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, untwistSubstitution σ ε i ∈ coeffSubring _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (C_mem_coeffSubring ?_) (X_mem_coeffSubring _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ coeffSubring _ K := aeval_mem_coeffSubring hs hQK
  have hQ'K : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have hback : biconeTwist σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, hid, map_id]
    exact biconeTwist_aeval_untwist σ ε (twistScalar_ne_zero k) Q
  have hQ'I : Q' ∈ thetaBiconeIdeal g M := by
    rw [hT φ k hk hφ σ hσ Q' hQ'K, hback]
    exact hQ
  have hv : Sum.elim (thetaConstant M τ) (fun c => thetaFunction M τ z c) ∈ thetaBicone g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (thetaConstant M τ) (fun c => thetaFunction M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 hQ'I) _ hv
  have h1 : φ (eval (Sum.elim (thetaConstant M τ) (fun c => thetaFunction M τ z c)) Q') =
      eval (untwistedConjugate φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, hid,
      ← eval_untwist φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem conjugateBiconeZeroOf_holds : ConjugateBiconeZeroOf := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have hspan := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ |
      Q ∈ thetaBiconeIdeal g M ∧ ∀ m, Q.coeff m ∈ levelCyclotomicField M} ≤
      LinearMap.ker (aeval (untwistedConjugate φ σ (twistScalar M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, hQK⟩
    exact eval_untwistedConjugate_of_cyclotomic hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ hQK
  exact hle hspan

end AbcNumberFields.ThetaHeights
