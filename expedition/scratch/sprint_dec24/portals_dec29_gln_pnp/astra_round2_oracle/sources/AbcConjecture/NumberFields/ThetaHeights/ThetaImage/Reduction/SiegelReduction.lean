module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma block_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev intMatrixToComplex (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma intMatrixToComplex_mul (P Q : Matrix (Fin g) (Fin g) ℤ) :
    intMatrixToComplex (P * Q) = intMatrixToComplex P * intMatrixToComplex Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma intMatrixToComplex_transpose_mul_sub {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (intMatrixToComplex P)ᵀ * intMatrixToComplex Q - (intMatrixToComplex R)ᵀ * intMatrixToComplex S = intMatrixToComplex Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma intMatrixToComplex_conjTranspose (P : Matrix (Fin g) (Fin g) ℤ) :
    (intMatrixToComplex P)ᴴ = (intMatrixToComplex P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma sub_conjTranspose_of_symm {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma im_det_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (symplecticDenominator γ τ).det) (hW : (symplecticAction γ τ).IsSymm) :
    ((symplecticAction γ τ).map Complex.im).det *
      Complex.normSq (symplecticDenominator γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, r3, r4⟩ := block_relations hγ
  have c1 := intMatrixToComplex_transpose_mul_sub r1
  have c2 := intMatrixToComplex_transpose_mul_sub r2
  have c3 := intMatrixToComplex_transpose_mul_sub r3
  have c4 := intMatrixToComplex_transpose_mul_sub r4
  set M := symplecticDenominator γ τ with hMdef
  set N := symplecticNumerator γ τ with hNdef
  set W := symplecticAction γ τ with hWdef
  have hWM : W * M = N := by
    rw [hWdef, symplecticAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (intMatrixToComplex γ.toBlocks₂₁)ᵀ + (intMatrixToComplex γ.toBlocks₂₂)ᵀ := by
      rw [hMdef, symplecticDenominator, conjTranspose_add, conjTranspose_mul,
        intMatrixToComplex_conjTranspose, intMatrixToComplex_conjTranspose]
    have e2 : Nᴴ = τᴴ * (intMatrixToComplex γ.toBlocks₁₁)ᵀ + (intMatrixToComplex γ.toBlocks₁₂)ᵀ := by
      rw [hNdef, symplecticNumerator, conjTranspose_add, conjTranspose_mul,
        intMatrixToComplex_conjTranspose, intMatrixToComplex_conjTranspose]
    have e3 : Mᴴ * N - Nᴴ * M =
        τᴴ * ((intMatrixToComplex γ.toBlocks₂₁)ᵀ * intMatrixToComplex γ.toBlocks₁₁ -
          (intMatrixToComplex γ.toBlocks₁₁)ᵀ * intMatrixToComplex γ.toBlocks₂₁) * τ +
        τᴴ * ((intMatrixToComplex γ.toBlocks₂₁)ᵀ * intMatrixToComplex γ.toBlocks₁₂ -
          (intMatrixToComplex γ.toBlocks₁₁)ᵀ * intMatrixToComplex γ.toBlocks₂₂) +
        ((intMatrixToComplex γ.toBlocks₂₂)ᵀ * intMatrixToComplex γ.toBlocks₁₁ -
          (intMatrixToComplex γ.toBlocks₁₂)ᵀ * intMatrixToComplex γ.toBlocks₂₁) * τ +
        ((intMatrixToComplex γ.toBlocks₂₂)ᵀ * intMatrixToComplex γ.toBlocks₁₂ -
          (intMatrixToComplex γ.toBlocks₁₂)ᵀ * intMatrixToComplex γ.toBlocks₂₂) := by
      rw [e1, e2, hMdef, hNdef, symplecticDenominator, symplecticNumerator]
      noncomm_ring
    rw [e3, c1, c2, c3, c4]
    have z : intMatrixToComplex (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : intMatrixToComplex (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : intMatrixToComplex (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have h2I : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [sub_conjTranspose_of_symm hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, hWM,
              ← conjTranspose_mul, hWM]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := sub_conjTranspose_of_symm hτ
    exact smul_right_injective _ h2I this
  have hdet := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at hdet
  have r1' : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have r2' : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [r1', r2'] at hdet
  apply Complex.ofReal_injective
  push_cast
  rw [← hdet, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def unimodularShift (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma unimodularShift_mem {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : unimodularShift U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, unimodularShift, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma unimodularShift_action {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction (unimodularShift U V S) τ = intMatrixToComplex Uᵀ * τ * intMatrixToComplex U + intMatrixToComplex S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (intMatrixToComplex V)⁻¹ = intMatrixToComplex U := by
    apply Matrix.inv_eq_left_inv
    rw [← intMatrixToComplex_mul, hUV]; ext i j; simp [one_apply]
  have hVU' : intMatrixToComplex V * intMatrixToComplex U = 1 := by
    rw [← intMatrixToComplex_mul, hVU]; ext i j; simp [one_apply]
  have h0 : intMatrixToComplex (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [symplecticAction, symplecticNumerator, symplecticDenominator, unimodularShift,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (intMatrixToComplex Uᵀ * τ + intMatrixToComplex (S * V)) * (intMatrixToComplex 0 * τ + intMatrixToComplex V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, intMatrixToComplex_mul, Matrix.mul_assoc (intMatrixToComplex S),
    hVU', Matrix.mul_one]

private def diagonalAt (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def coordinateInversion (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (diagonalAt k 0 1) (diagonalAt k (-1) 0) (diagonalAt k 1 0) (diagonalAt k 0 1)

private lemma coordinateInversion_mem (k : Fin g) :
    coordinateInversion k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, coordinateInversion, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [diagonalAt, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma coordinateInversion_det (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (symplecticDenominator (coordinateInversion k) τ).det = τ k k := by
  have entry : ∀ i j, symplecticDenominator (coordinateInversion k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [symplecticDenominator, coordinateInversion, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, diagonalAt]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma im_congr (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (intMatrixToComplex Pᵀ * τ * intMatrixToComplex P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma half_le_im_first (hAct : SymplecticActionSiegel) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (hre : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := coordinateInversion_mem k
  obtain ⟨hunit, hsieg, -⟩ := hAct g _ hσ τ hτ
  have hid := im_det_action hσ hτ.1 hunit hsieg.1
  rw [coordinateInversion_det k hk] at hid
  have h1 := hmax _ hσ
  have hp1 : 0 < ((symplecticAction (coordinateInversion k) τ).map Complex.im).det :=
    hsieg.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have hre2 : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp hre
    nlinarith
  nlinarith

theorem siegelReductionOf_holds : SiegelReductionOf := by
  intro hAct hMinkowskiRankTwo hMax g
  obtain ⟨cM, hcM, hM⟩ := hMinkowskiRankTwo g
  refine ⟨min cM (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, hγ₀, hmax⟩ := hMax g τ hτ
  have hτ₁S : Siegel (symplecticAction γ₀ τ) := (hAct g γ₀ hγ₀ τ hτ).2.1
  obtain ⟨U, hU, hUred⟩ := hM ((symplecticAction γ₀ τ).map Complex.im) hτ₁S.2
  simp only at hUred
  obtain ⟨hinc, hoff, hquad⟩ := hUred
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := symplecticAction γ₀ τ with hτ₁
  set τ' := intMatrixToComplex Uᵀ * τ₁ * intMatrixToComplex U with hτ'
  have hτ'sym : τ'ᵀ = τ' := by
    have e1 : (intMatrixToComplex U)ᵀ = intMatrixToComplex Uᵀ := by ext; simp
    have e2 : (intMatrixToComplex Uᵀ)ᵀ = intMatrixToComplex U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, hτ₁S.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with hSdef
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun hτ'sym i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have hγ₁ := unimodularShift_mem hVU hS
  have hγ := mul_mem hγ₁ hγ₀
  refine ⟨_, hγ, ?_⟩
  have hcomp : symplecticAction (unimodularShift U U⁻¹ S * γ₀) τ = τ' + intMatrixToComplex S := by
    rw [(hAct g γ₀ hγ₀ τ hτ).2.2 _ hγ₁, unimodularShift_action hVU]
  set τ₂ := symplecticAction (unimodularShift U U⁻¹ S * γ₀) τ with hτ₂
  have hτ₂S : Siegel τ₂ := (hAct g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← im_congr U τ₁]
    ext i j
    simp [hτ']
  have hdet : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have hmax₂ : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (hAct g _ hγ τ hτ).2.2 γ' hγ', hdet]
    exact hmax _ (mul_mem hγ' hγ)
  have hre : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : intMatrixToComplex S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at hinc hoff hquad
  simp only [Matrix.map_apply] at hinc hoff
  have hfirst : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := half_le_im_first hAct hτ₂S hmax₂ ⟨0, i.pos⟩ hk (hre _ _)
    exact this.trans (hinc _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [hτ₂S.1.apply]
  have hc1 : min cM (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (hfirst i), fun i j => ?_, fun m => ?_, hre⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := hinc i j h.le
        have h3 := hfirst i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [hfirst i]), min_self]
      · have h1 := hoff j i h
        have h2 := hinc j i h.le
        have h3 := hfirst j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hfirst i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (hquad m)

end AbcNumberFields.ThetaHeights
