module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private lemma untwistedConjugate_inl (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) :
    untwistedConjugate φ σ ε τ z (Sum.inl (σ c)) = φ (thetaConstant M τ c) / ε c := by
  simp [untwistedConjugate]

private lemma untwistedConjugate_inr (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) :
    untwistedConjugate φ σ ε τ z (Sum.inr (σ c)) = φ (thetaFunction M τ z c) / ε c := by
  simp [untwistedConjugate]

private lemma exists_mem_of_isTransversal {T : Finset (Characteristic g M)}
    (hT : IsQuarterTransversal M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma thetaConstant_ne_zero_of_chiProduct {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (Characteristic g M)} (h : eval (thetaVector M τ) (chiProduct T) ≠ 0)
    {c : Characteristic g M} (hc : c ∈ T) : thetaConstant M τ c ≠ 0 := by
  simp only [chiProduct, map_prod, eval_X, thetaVector] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma twistScalar_ne_zero (hsc : TwistScalarFacts) (hM : 0 < M) (k : ℕ)
    (c : Characteristic g M) : twistScalar M k c ≠ 0 := fun h => by
  have := (hsc g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma untwistedConjugate_mem_thetaBicone (hχ : ThetaChiNonvanishing)
    (hT : TwistTransversal) (hv : ThetaVectorNonzero) (hsc : TwistScalarFacts) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) →
      (∃ c : Characteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaBicone g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (hzero : ConjugateBiconeZero g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k)
    (σ : Characteristic g M ≃ Characteristic g M) (hσ : ∀ c, σ c = twistCharacteristic hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) (z : Fin g → ℂ) :
    untwistedConjugate φ σ (twistScalar M k) τ z ∈ thetaBicone g M := by
  obtain ⟨T₀, hT₀, hne⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => hzero φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [chiProduct, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      untwistedConjugate_inl]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (thetaConstant_ne_zero_of_chiProduct hne hc))
        (twistScalar_ne_zero hsc hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hv g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [untwistedConjugate_inr]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (twistScalar_ne_zero hsc hM k c)

theorem conjugateFibrePointOf_holds : ConjugateFibrePointOf := by
  intro hB hχ hT hv hsame hsc g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, hsame⟩ := hsame g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM hdiv hzero φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hdiv
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) hdiv
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) hdiv
  have hmem := untwistedConjugate_mem_thetaBicone hχ hT hv hsc hB hM h4 h1 hzero φ k hk hφ σ hσ
    τ hτ
  simp only [thetaBicone, Set.mem_ofPred_eq] at hmem
  choose τf hτf zf sf rf hxf using hmem
  have hε : ∀ c : Characteristic g M, twistScalar M k c ≠ 0 := twistScalar_ne_zero hsc hM k
  have hinl : ∀ z c, sf z * thetaConstant M (τf z) (σ c) =
      φ (thetaConstant M τ c) / twistScalar M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [untwistedConjugate_inl, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      thetaVector] at this
    exact this.symm
  have hinr : ∀ z c, rf z * thetaFunction M (τf z) (zf z) (σ c) =
      φ (thetaFunction M τ z c) / twistScalar M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [untwistedConjugate_inr, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, hne⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := exists_mem_of_isTransversal hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (thetaConstant_ne_zero_of_chiProduct hne hc₀))
      (hε c₀) this.symm
  refine ⟨τf 0, (sf 0)⁻¹, hτf 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have hnull : NullProportional M (τf z) (τf 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, hprop⟩ :=
      hsame M hM h2 (τf z) (τf 0) (hτf z) (hτf 0) hnull (zf z)
    refine ⟨rf z / κ, z', funext fun c => ?_⟩
    have hp := congrFun hprop (σ c)
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end AbcNumberFields.ThetaHeights
