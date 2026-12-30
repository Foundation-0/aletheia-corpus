module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.CharacteristicReduction

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex ThetaRoots

variable {g : ℕ}

private def HasRootTransform (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
      IsQuarterTransversal M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c)

private lemma hasRootTransform_of_formula (hsym : ThetaCharSymmetries) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : Characteristic g M → Fin g → ℤ)
    (ξ : Characteristic g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (hquarter : ∀ c, IsQuarter M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (hclass : ∀ c c', IsQuarter M c → IsQuarter M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → quarterClass M c = quarterClass M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧ ∀ c, thetaConstant M (symplecticAction γ τ) c =
        h * ξ c * thetaChar τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    HasRootTransform g M γ := by
  let f : Characteristic g M → Characteristic g M :=
    fun c => (levelResidue M hM (p c), levelResidue M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [levelResidue_val] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [levelResidue_val] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, IsQuarter M c → IsQuarter M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := hquarter c hc j
    have e1 := (quarter_emod hM h1).1
    have e2 := (quarter_emod hM h2).1
    rw [← levelResidue_val hM (p c) j] at e1
    rw [← levelResidue_val hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have hcl : ∀ c c', IsQuarter M c → IsQuarter M c' →
      quarterClass M (f c) = quarterClass M (f c') → quarterClass M c = quarterClass M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (quarterClass_eq_iff _ _).mp h
    apply hclass c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (quarter_emod hM (hquarter c hc j).1).2
      have e2 := (quarter_emod hM (hquarter c' hc' j).1).2
      simp only [f, levelResidue_val] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (quarter_emod hM (hquarter c hc j).2).2
      have e2 := (quarter_emod hM (hquarter c' hc' j).2).2
      simp only [f, levelResidue_val] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact dot_phase_pow M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact isQuarterTransversal_image f finj hq hcl T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, thetaChar_level hsym hM]
    simp only [mul_assoc]
    rfl

private lemma hasRootTransform_one (M : ℕ) : HasRootTransform g M 1 := by
  have h11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [symplecticDenominator_one]
  · simp [symplecticAction, symplecticNumerator, symplecticDenominator_one, h11, h12]

private lemma hasRootTransform_mul (hact : SymplecticActionSiegel) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : HasRootTransform g M γ')
    (h : HasRootTransform g M γ) : HasRootTransform g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, hkc⟩ := hf τ hτ
  obtain ⟨k', hk', hkc'⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [symplecticDenominator_mul _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', hkc', hkc, Equiv.trans_apply]
    ring

private lemma hasRootTransform_inv (hact : SymplecticActionSiegel) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (hγδ : γ * δ = 1) (h : HasRootTransform g M γ) :
    HasRootTransform g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have hζ0 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    isQuarterTransversal_symm σ ht, fun τ hτ => ?_⟩
  obtain ⟨huδ, hsδ, hcompδ⟩ := hact g δ hδ τ hτ
  obtain ⟨huγ, -, -⟩ := hact g γ hγ _ hsδ
  have hback : symplecticAction γ (symplecticAction δ τ) = τ := by
    rw [← hcompδ γ hγ, hγδ]
    have h11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [symplecticAction, symplecticNumerator, symplecticDenominator_one, h11, h12]
  obtain ⟨k, hk, hkc⟩ := hf _ hsδ
  rw [hback] at hkc
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact huγ.ne_zero hk.symm
  have hcoc := symplecticDenominator_mul γ δ τ huδ
  rw [hγδ, symplecticDenominator_one] at hcoc
  have hdet := congrArg Matrix.det hcoc
  rw [det_one, det_mul, ← hk] at hdet
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right hdet.symm
  · have e := hkc (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [hζ0 (σ.symm d), hk0]

private lemma hasRootTransform_J (hinv : ThetaCharInversion) (hsym : ThetaCharSymmetries)
    {M : ℕ} (hM : 0 < M) : HasRootTransform g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have hκ0 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hκ2 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have hκ8 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, hκ2, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, symplecticDenominator (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [symplecticDenominator, J]
  have hact : ∀ τ, symplecticAction (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [symplecticAction, hden]
    simp [symplecticNumerator, J, hm]
  have hdvd : ∀ c : Characteristic g M, IsQuarter M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply hasRootTransform_of_formula hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, div_dot_phase_pow hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      hκ8, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => fin_eq_of_dvd (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (fin_eq_of_dvd this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [quarterClass_eq_iff]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, hκ2, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, natCast_div_eq c.1, natCast_div_eq c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ hκ0, one_mul]

private lemma hasRootTransform_translation (htr : ThetaCharTranslation)
    (hsym : ThetaCharSymmetries) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    HasRootTransform g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmZ : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have hmR : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, symplecticDenominator (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [symplecticDenominator]
  have hact : ∀ τ, symplecticAction (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [symplecticAction, symplecticNumerator, hden]
  have hdvd : ∀ c : Characteristic g M, IsQuarter M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have hBa : ∀ c : Characteristic g M, IsQuarter M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [mul_mulVec_apply]
    exact dvd_mulVec B (fun k => (hdvd c hc k).1) j
  have hmB : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [hmZ]; ring⟩
  have hq4 : ∀ c : Characteristic g M, IsQuarter M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (hmB j),
      Int.add_ediv_of_dvd_right (hBa c hc j), mul_mulVec_apply,
      mulVec_ediv B hM0 (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [hmZ]; ring,
      Int.mul_ediv_cancel_left _ hM0]
  apply hasRootTransform_of_formula hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine exp_pow_eq_one_of_mul (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [div_dotProduct_div, div_dotProduct]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => fin_eq_of_dvd (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => fin_eq_of_dvd (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (hBa c hc j)) (hmB j)
  · intro c c' hc hc' h1 h2
    rw [quarterClass_eq_iff]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have hB2 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact dvd_mulVec B (fun k => h1 k) j
    have := dvd_sub h2' hB2
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, htr g τ hτ B hB, natCast_div_eq c.1, natCast_div_eq c.2,
      map_mulVec_div, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmR
      exact hMr hmR
    rw [hmR]
    field_simp

private lemma hasRootTransform_unimodular (huni : ThetaCharUnimodular)
    (hsym : ThetaCharSymmetries) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : HasRootTransform g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have hUinv' : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have hVX : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUinv', transpose_one]
  have hden : ∀ τ, symplecticDenominator (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [symplecticDenominator]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (map_intCast_mul (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, symplecticAction (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [symplecticAction, hden, hV]
    simp [symplecticNumerator]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (map_intCast_mul (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have hdet : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, hk2, hk4⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk4
  have hdvd : ∀ c : Characteristic g M, IsQuarter M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply hasRootTransform_of_formula hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, hk4, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => fin_eq_of_dvd (dvd_of_mulVec_dvd _ _ hVX h1 j))
      (funext fun j => fin_eq_of_dvd (dvd_of_mulVec_dvd _ _ hUinv' h2 j))
  · intro c hc j
    constructor
    · rw [mul_mulVec_apply]
      exact dvd_mulVec _ (fun k => (hdvd c hc k).1) j
    · rw [mul_mulVec_apply]
      exact dvd_mulVec _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [quarterClass_eq_iff]
    constructor
    · refine dvd_of_mulVec_dvd _ _ hVX (fun j => ?_)
      have := h1 j
      rwa [mul_mulVec_apply, mul_mulVec_apply, mulVec_ediv _ hM0 (fun k => (hdvd c hc k).1),
        mulVec_ediv _ hM0 (fun k => (hdvd c' hc' k).1)] at this
    · refine dvd_of_mulVec_dvd _ _ hUinv' (fun j => ?_)
      have := h2 j
      rwa [mul_mulVec_apply, mul_mulVec_apply, mulVec_ediv _ hM0 (fun k => (hdvd c hc k).2),
        mulVec_ediv _ hM0 (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, hdet, hk2], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, natCast_div_eq c.1, natCast_div_eq c.2,
      ← transpose_map, map_mulVec_div, map_mulVec_div, mul_inv_cancel₀ hk0, one_mul]

theorem thetaConstantModularRootsOf_holds : ThetaConstantModularRootsOf := by
  intro hinv htr huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, HasRootTransform g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact hasRootTransform_J hinv hsym hM
    · rw [h]
      exact hasRootTransform_translation htr hsym hM2 hM B hB
    · rw [h]
      exact hasRootTransform_unimodular huni hsym hM U hU
  | one => exact hasRootTransform_one M
  | mul y z _ _ hy hz => exact hasRootTransform_mul hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact hasRootTransform_inv hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end AbcNumberFields.ThetaHeights
