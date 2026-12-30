module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma det_mul_eq_sum_submatrix {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (P : Matrix m k ℂ) (Q : Matrix k m ℂ) :
    (P * Q).det = ∑ p : m → k, (∏ i, Q (p i) i) * (P.submatrix id p).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Finset.prod_mul_distrib]
  ring

private lemma symplectic_block_relations {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hγ : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧
      Dᵀ * B - Bᵀ * D = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; exact h1
  · rw [sub_eq_add_neg]; exact h2
  · rw [sub_eq_add_neg]; exact h3
  · rw [sub_eq_add_neg]; exact h4

private lemma cast_relation {X₁ X₂ Y₁ Y₂ E : Matrix (Fin g) (Fin g) ℤ}
    (h : X₁ᵀ * Y₁ - X₂ᵀ * Y₂ = E) :
    (X₁.map (Int.cast : ℤ → ℂ))ᵀ * Y₁.map (Int.cast : ℤ → ℂ) -
      (X₂.map (Int.cast : ℤ → ℂ))ᵀ * Y₂.map (Int.cast : ℤ → ℂ) = E.map (Int.cast : ℤ → ℂ) := by
  subst h
  ext i j
  simp [Matrix.mul_apply]

private lemma symplectic_pairing {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hγ : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * (C.map (Int.cast : ℤ → ℂ))ᵀ + (D.map (Int.cast : ℤ → ℂ))ᵀ) *
        (A.map (Int.cast : ℤ → ℂ) * τ + B.map (Int.cast : ℤ → ℂ)) -
      (σ * (A.map (Int.cast : ℤ → ℂ))ᵀ + (B.map (Int.cast : ℤ → ℂ))ᵀ) *
        (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)) = τ - σ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_block_relations hγ
  have e1 := cast_relation h1
  have e2 := cast_relation h2
  have e3 := cast_relation h3
  have e4 := cast_relation h4
  have hneg : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 :=
    (map_neg (Int.castRingHom ℂ).mapMatrix 1).trans (by rw [map_one])
  simp only [Matrix.map_zero _ Int.cast_zero, hneg, Matrix.map_one _ Int.cast_zero
    Int.cast_one] at e1 e2 e3 e4
  set a := A.map (Int.cast : ℤ → ℂ)
  set b := B.map (Int.cast : ℤ → ℂ)
  set c := C.map (Int.cast : ℤ → ℂ)
  set d := D.map (Int.cast : ℤ → ℂ)
  have e : (σ * cᵀ + dᵀ) * (a * τ + b) - (σ * aᵀ + bᵀ) * (c * τ + d) =
      σ * (cᵀ * a - aᵀ * c) * τ + σ * (cᵀ * b - aᵀ * d) + (dᵀ * a - bᵀ * c) * τ +
        (dᵀ * b - bᵀ * d) := by noncomm_ring
  rw [e, e1, e2, e3, e4]
  noncomm_ring

private lemma sub_map_conj (S : Matrix (Fin g) (Fin g) ℂ) :
    S - S.map (starRingEnd ℂ) = (2 * I) • (S.map Complex.im).map Complex.ofReal := by
  ext i j
  simp only [Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sub_conj]
  push_cast
  ring

private lemma conjTranspose_of_isSymm {S : Matrix (Fin g) (Fin g) ℂ} (hS : S.IsSymm) :
    Sᴴ = S.map (starRingEnd ℂ) := by
  ext i j
  rw [conjTranspose_apply, map_apply, hS.apply]
  rfl

private lemma conjTranspose_mul_imag_mul {M N τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit M.det) (hT : Mᵀ * N = Nᵀ * M) (hH : Mᴴ * N - Nᴴ * M = τ - τᴴ) :
    Mᴴ * ((N * M⁻¹).map Complex.im).map Complex.ofReal * M =
      (τ.map Complex.im).map Complex.ofReal := by
  have hNM : N * M⁻¹ * M = N := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  have hsymm : (N * M⁻¹).IsSymm := by
    have hN : Nᵀ = Mᵀ * N * M⁻¹ := by
      rw [hT, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    rw [IsSymm, transpose_mul, hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv _ hM, transpose_one, Matrix.one_mul]
  have key : Mᴴ * (N * M⁻¹ - (N * M⁻¹)ᴴ) * M = τ - τᴴ := by
    have e : Mᴴ * (N * M⁻¹ - (N * M⁻¹)ᴴ) * M = Mᴴ * (N * M⁻¹ * M) - (N * M⁻¹ * M)ᴴ * M := by
      rw [conjTranspose_mul (N * M⁻¹) M]
      noncomm_ring
    rw [e, hNM, hH]
  rw [conjTranspose_of_isSymm hsymm, conjTranspose_of_isSymm hτ, sub_map_conj, sub_map_conj,
    Matrix.mul_smul, Matrix.smul_mul] at key
  exact smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) key

private lemma det_map_ofReal (Y : Matrix (Fin g) (Fin g) ℝ) :
    (Y.map Complex.ofReal).det = (Y.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom Y).symm

private lemma normSq_det_mul_det {M : Matrix (Fin g) (Fin g) ℂ}
    {Y₁ Y₂ : Matrix (Fin g) (Fin g) ℝ}
    (h : Mᴴ * Y₁.map Complex.ofReal * M = Y₂.map Complex.ofReal) :
    normSq M.det * Y₁.det = Y₂.det := by
  have e := congrArg Matrix.det h
  rw [det_mul, det_mul, det_conjTranspose, det_map_ofReal, det_map_ofReal] at e
  have e' : ((normSq M.det * Y₁.det : ℝ) : ℂ) = Y₂.det := by
    rw [← e, ofReal_mul, normSq_eq_conj_mul_self, Complex.star_def]
    ring
  exact_mod_cast e'

private lemma conj_map_ofReal (Y : Matrix (Fin g) (Fin g) ℝ) :
    (starRingEnd ℂ).mapMatrix (Y.map Complex.ofReal) = Y.map Complex.ofReal := by
  ext i j
  simp

private lemma form_preserved {M : Matrix (Fin g) (Fin g) ℂ} {Y₁ Y₂ : Matrix (Fin g) (Fin g) ℝ}
    (hM : IsUnit M.det) (h : Mᴴ * Y₁.map Complex.ofReal * M = Y₂.map Complex.ofReal) :
    (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * Y₂.map Complex.ofReal * (M⁻¹ * M.map (starRingEnd ℂ)) =
      Y₂.map Complex.ofReal := by
  have hbar : (M.map (starRingEnd ℂ))ᴴ = Mᵀ := by
    ext i j
    simp [conjTranspose_apply]
  have hc : Mᵀ * Y₁.map Complex.ofReal * M.map (starRingEnd ℂ) = Y₂.map Complex.ofReal := by
    have e := congrArg (starRingEnd ℂ).mapMatrix h
    rw [map_mul, map_mul, conj_map_ofReal, conj_map_ofReal] at e
    have e1 : (starRingEnd ℂ).mapMatrix Mᴴ = Mᵀ := by
      ext i j
      simp [conjTranspose_apply]
    rw [e1] at e
    exact e
  calc (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * Y₂.map Complex.ofReal * (M⁻¹ * M.map (starRingEnd ℂ))
      = (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * (Mᴴ * Y₁.map Complex.ofReal * M) *
          (M⁻¹ * M.map (starRingEnd ℂ)) := by rw [h]
    _ = (M.map (starRingEnd ℂ))ᴴ * ((M * M⁻¹)ᴴ * Y₁.map Complex.ofReal * (M * M⁻¹)) *
          M.map (starRingEnd ℂ) := by
        rw [conjTranspose_mul M⁻¹, conjTranspose_mul M M⁻¹]
        simp only [Matrix.mul_assoc]
    _ = Y₂.map Complex.ofReal := by
        rw [mul_nonsing_inv _ hM, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hbar, hc]

private def bottomFrame (τ Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols ((1 - Z) * (τ - τ.map (starRingEnd ℂ))⁻¹)
    (1 - (1 - Z) * (τ - τ.map (starRingEnd ℂ))⁻¹ * τ)

private lemma bottom_rows_eq {C D : Matrix (Fin g) (Fin g) ℤ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hQ : IsUnit (τ - τ.map (starRingEnd ℂ)).det)
    (hM : IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)).det) :
    fromCols (C.map (Int.cast : ℤ → ℂ)) (D.map (Int.cast : ℤ → ℂ)) =
      (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)) *
        bottomFrame τ ((C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ))⁻¹ *
          (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)).map (starRingEnd ℂ)) := by
  set c := C.map (Int.cast : ℤ → ℂ)
  set d := D.map (Int.cast : ℤ → ℂ)
  set M := c * τ + d with hMdef
  have hreal : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      (starRingEnd ℂ).mapMatrix (X.map (Int.cast : ℤ → ℂ)) = X.map (Int.cast : ℤ → ℂ) := by
    intro X
    ext i j
    simp
  have hbar : M.map (starRingEnd ℂ) = c * τ.map (starRingEnd ℂ) + d := by
    have e : M.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix M := rfl
    rw [e, hMdef, map_add, map_mul, hreal, hreal]
    rfl
  have h1 : M * (1 - M⁻¹ * M.map (starRingEnd ℂ)) = c * (τ - τ.map (starRingEnd ℂ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hM,
      Matrix.one_mul, hbar, hMdef]
    noncomm_ring
  rw [bottomFrame, mul_fromCols]
  congr 1
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.mul_assoc c, mul_nonsing_inv _ hQ, Matrix.mul_one, hMdef]
    abel

private lemma denominator_fromBlocks (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticDenominator (fromBlocks A B C D) τ =
      C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ) := by
  simp [symplecticDenominator]

private lemma denominator_congr {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (symplecticDenominator γ τ).det) :
    (symplecticDenominator γ τ)ᴴ * ((symplecticAction γ τ).map Complex.im).map Complex.ofReal *
      symplecticDenominator γ τ = (τ.map Complex.im).map Complex.ofReal := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D : Matrix (Fin g) (Fin g) ℤ, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  have hreal : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro X
    ext i j
    simp [conjTranspose_apply]
  simp only [symplecticAction, symplecticNumerator, symplecticDenominator, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at hM ⊢
  refine conjTranspose_mul_imag_mul hτ hM ?_ ?_
  · rw [transpose_add, transpose_mul, transpose_add, transpose_mul, hτ.eq]
    exact sub_eq_zero.mp ((symplectic_pairing hγ τ τ).trans (sub_self τ))
  · simp only [conjTranspose_add, conjTranspose_mul, hreal]
    exact symplectic_pairing hγ τᴴ τ

open scoped MatrixOrder in
private lemma exists_conjTranspose_mul_self {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ S : Matrix (Fin g) (Fin g) ℝ, Sᴴ * S = Y := by
  have h0 : 0 ≤ Y := hY.posSemidef.nonneg
  refine ⟨CFC.sqrt Y, ?_⟩
  rw [(CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self Y h0

private lemma frame_minor_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (p : Fin g → Fin g ⊕ Fin g) :
    ∃ K : ℝ, ∀ Z : Matrix (Fin g) (Fin g) ℂ,
      Zᴴ * (τ.map Complex.im).map Complex.ofReal * Z = (τ.map Complex.im).map Complex.ofReal →
        ‖((bottomFrame τ Z).submatrix id p).det‖ ≤ K := by
  obtain ⟨S, hS⟩ := exists_conjTranspose_mul_self hτ.2
  have hYc : (S.map Complex.ofReal)ᴴ * S.map Complex.ofReal =
      (τ.map Complex.im).map Complex.ofReal := by
    rw [← hS]
    ext i j
    simp [mul_apply, conjTranspose_apply]
  have hdetS : S.det ≠ 0 := by
    intro h0
    have h := hτ.2.det_pos
    rw [← hS, det_mul, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hL : IsUnit (S.map Complex.ofReal).det := by
    rw [det_map_ofReal]
    exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr hdetS)
  set L := S.map Complex.ofReal
  have hcont : Continuous fun V : Matrix (Fin g) (Fin g) ℂ =>
      ((bottomFrame τ (L⁻¹ * V * L)).submatrix id p).det := by
    have hZ : Continuous fun V : Matrix (Fin g) (Fin g) ℂ => L⁻¹ * V * L :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hF : Continuous fun V : Matrix (Fin g) (Fin g) ℂ => bottomFrame τ (L⁻¹ * V * L) := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      cases k with
      | inl j =>
        simp only [bottomFrame, fromCols_apply_inl]
        exact ((continuous_const.sub hZ).matrix_mul continuous_const).matrix_elem i j
      | inr j =>
        simp only [bottomFrame, fromCols_apply_inr]
        exact (continuous_const.sub (((continuous_const.sub hZ).matrix_mul
          continuous_const).matrix_mul continuous_const)).matrix_elem i j
    exact (hF.matrix_submatrix id p).matrix_det
  have hset : {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} =
      Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g => Metric.closedBall (0 : ℂ) 1 := by
    ext V
    constructor
    · intro h
      exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => by simpa using h i j
    · intro h i j
      simpa using Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j
  have hK : IsCompact {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} := by
    rw [hset]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨K, fun Z hZ => ?_⟩
  have hV : L * Z * L⁻¹ ∈ Matrix.unitaryGroup (Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    calc (L * Z * L⁻¹)ᴴ * (L * Z * L⁻¹) = (L⁻¹)ᴴ * (Zᴴ * (Lᴴ * L) * Z) * L⁻¹ := by
          rw [conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (L * L⁻¹)ᴴ * (L * L⁻¹) := by
          rw [hYc, hZ, ← hYc, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hL, conjTranspose_one, Matrix.one_mul]
  have hmem : L * Z * L⁻¹ ∈ {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} :=
    fun i j => entry_norm_bound_of_unitary hV i j
  have hback : L⁻¹ * (L * Z * L⁻¹) * L = Z := by
    calc L⁻¹ * (L * Z * L⁻¹) * L = (L⁻¹ * L) * Z * (L⁻¹ * L) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [nonsing_inv_mul _ hL, Matrix.one_mul, Matrix.mul_one]
  simpa only [hback] using hKb _ hmem

private def bottomMinor (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (p : Fin g → Fin g ⊕ Fin g) : ℤ :=
  ((fromCols γ.toBlocks₂₁ γ.toBlocks₂₂).submatrix id p).det

private lemma det_denominator_eq_sum (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (symplecticDenominator γ τ).det =
      ∑ p : Fin g → Fin g ⊕ Fin g, (∏ i, fromRows τ 1 (p i) i) * (bottomMinor γ p : ℂ) := by
  have h := det_mul_eq_sum_submatrix
    ((fromCols γ.toBlocks₂₁ γ.toBlocks₂₂).map (Int.cast : ℤ → ℂ)) (fromRows τ 1)
  rw [fromCols_map, fromCols_mul_fromRows, Matrix.mul_one] at h
  have hM : symplecticDenominator γ τ =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  rw [hM, h]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [bottomMinor, ← fromCols_map]
  exact (RingHom.map_det (Int.castRingHom ℂ) _).symm

private lemma bottomMinor_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (p : Fin g → Fin g ⊕ Fin g) :
    ∃ K : ℝ, ∀ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (symplecticDenominator γ τ).det →
      normSq (symplecticDenominator γ τ).det ≤ 1 → |(bottomMinor γ p : ℝ)| ≤ K := by
  obtain ⟨K, hK⟩ := frame_minor_bound hτ p
  refine ⟨K, fun γ hγ hM hle => ?_⟩
  have hZ := form_preserved hM (denominator_congr hγ hτ.1 hM)
  have hQ : IsUnit (τ - τ.map (starRingEnd ℂ)).det := by
    rw [sub_map_conj, det_smul, det_map_ofReal]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _
      (mul_ne_zero two_ne_zero I_ne_zero)) (ofReal_ne_zero.mpr hτ.2.det_pos.ne'))
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D : Matrix (Fin g) (Fin g) ℤ, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  rw [denominator_fromBlocks] at hM hle hZ
  have hR := bottom_rows_eq hQ hM
  have e1 : (bottomMinor (fromBlocks A B C D) p : ℂ) =
      ((fromCols (C.map (Int.cast : ℤ → ℂ)) (D.map (Int.cast : ℤ → ℂ))).submatrix id p).det := by
    rw [bottomMinor, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, ← fromCols_map]
    exact RingHom.map_det (Int.castRingHom ℂ) _
  set M := C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)
  have e : (bottomMinor (fromBlocks A B C D) p : ℂ) =
      M.det * ((bottomFrame τ (M⁻¹ * M.map (starRingEnd ℂ))).submatrix id p).det := by
    rw [e1, hR, ← det_mul]
    rfl
  have hM1 : ‖M.det‖ ≤ 1 := by
    have h2 : ‖M.det‖ ^ 2 ≤ 1 := by rw [← normSq_eq_norm_sq]; exact hle
    nlinarith [norm_nonneg M.det]
  rw [← Complex.norm_intCast, e, norm_mul]
  calc ‖M.det‖ * ‖((bottomFrame τ (M⁻¹ * M.map (starRingEnd ℂ))).submatrix id p).det‖
      ≤ 1 * K := mul_le_mul hM1 (hK _ hZ) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

theorem imagDetMaximum_holds : ImagDetMaximum := by
  intro g τ hτ
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_mem _, fun _ _ => by simp⟩
  have hYpos := hτ.2.det_pos
  have hval : ∀ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (symplecticDenominator γ τ).det →
      ((symplecticAction γ τ).map Complex.im).det =
        (τ.map Complex.im).det / normSq (symplecticDenominator γ τ).det := by
    intro γ hγ hM
    have h := normSq_det_mul_det (denominator_congr hγ hτ.1 hM)
    have hpos : 0 < normSq (symplecticDenominator γ τ).det := normSq_pos.mpr hM.ne_zero
    rw [eq_div_iff hpos.ne', mul_comm]
    exact h
  have hsing : ∀ γ, ¬ IsUnit (symplecticDenominator γ τ).det →
      ((symplecticAction γ τ).map Complex.im).det = 0 := by
    intro γ hM
    have h0 : symplecticAction γ τ = 0 := by
      rw [symplecticAction, nonsing_inv_apply_not_isUnit _ hM, Matrix.mul_zero]
    have h1 : (0 : Matrix (Fin g) (Fin g) ℂ).map Complex.im = 0 := by
      ext
      simp
    rw [h0, h1]
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    exact det_zero
  choose K hK using bottomMinor_bound hτ
  set T := {x : ℝ | ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (symplecticDenominator γ τ).det ∧
    normSq (symplecticDenominator γ τ).det ≤ 1 ∧ normSq (symplecticDenominator γ τ).det = x}
  have hfinZ : ∀ p, {n : ℤ | |(n : ℝ)| ≤ K p}.Finite := by
    intro p
    refine (Set.finite_Icc (-⌈K p⌉) ⌈K p⌉).subset fun n hn => ?_
    have h1 := Int.le_ceil (K p)
    have h2 : -(K p) ≤ (n : ℝ) ∧ (n : ℝ) ≤ K p := abs_le.mp hn
    constructor
    · have h3 : ((-⌈K p⌉ : ℤ) : ℝ) ≤ n := by
        push_cast
        linarith [h2.1]
      exact_mod_cast h3
    · have h3 : (n : ℝ) ≤ ⌈K p⌉ := by linarith [h2.2]
      exact_mod_cast h3
  have hfin : T.Finite := by
    refine ((Set.Finite.pi fun p => hfinZ p).image fun w : (Fin g → Fin g ⊕ Fin g) → ℤ =>
      normSq (∑ p, (∏ i, fromRows τ 1 (p i) i) * (w p : ℂ))).subset ?_
    rintro x ⟨γ, hγ, hM, hle, rfl⟩
    refine ⟨bottomMinor γ, Set.mem_univ_pi.mpr fun p => hK p γ hγ hM hle, ?_⟩
    rw [det_denominator_eq_sum]
  have hone : symplecticDenominator (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
    rw [← fromBlocks_one, denominator_fromBlocks]
    simp
  have hne : T.Nonempty :=
    ⟨1, 1, one_mem _, by rw [hone, det_one]; exact isUnit_one, by rw [hone, det_one, map_one],
      by rw [hone, det_one, map_one]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := Set.exists_min_image T id hfin hne
  obtain ⟨γ₀, hγ₀, hM₀, hle₀, rfl⟩ := hx₀
  refine ⟨γ₀, hγ₀, fun γ hγ => ?_⟩
  have hpos₀ : 0 < normSq (symplecticDenominator γ₀ τ).det := normSq_pos.mpr hM₀.ne_zero
  rw [hval γ₀ hγ₀ hM₀]
  by_cases hM : IsUnit (symplecticDenominator γ τ).det
  · rw [hval γ hγ hM]
    refine div_le_div_of_nonneg_left hYpos.le hpos₀ ?_
    by_cases hle : normSq (symplecticDenominator γ τ).det ≤ 1
    · exact hmin _ ⟨γ, hγ, hM, hle, rfl⟩
    · exact hle₀.trans (not_le.mp hle).le
  · rw [hsing γ hM]
    exact div_nonneg hYpos.le hpos₀.le

end AbcNumberFields.ThetaHeights
