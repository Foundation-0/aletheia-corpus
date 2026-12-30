module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ComplexCharacteristics
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SymplecticParity
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma exp_mul_exp_mul_eq {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev complexMatrix (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma intVector_mulVec (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVector (A *ᵥ n) = complexMatrix A *ᵥ intVector n := by
  ext j
  simp [intVector, mulVec, dotProduct]

private lemma intVector_neg (n : Fin g → ℤ) : intVector (-n) = -intVector n := by
  ext j
  simp [intVector]

private lemma mulVec_dotProduct' (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem transformed_add_intVector {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = complexMatrix A - τ' * complexMatrix C) (hN : ((complexMatrix C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ intVector (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ intVector (C *ᵥ n)) -
        Real.pi * I * (intVector n ⬝ᵥ ((complexMatrix C)ᵀ * complexMatrix A) *ᵥ intVector n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVector n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaSeries τ' a b (P *ᵥ (z + intVector n)) *
        exp (-(Real.pi * I * ((z + intVector n) ⬝ᵥ ((complexMatrix C)ᵀ * P) *ᵥ (z + intVector n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVector n)) *
        (thetaSeries τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((complexMatrix C)ᵀ * P) *ᵥ z)))) := by
  set N := (complexMatrix C)ᵀ * P with hNdef
  set nv := intVector n
  have hsplit : P *ᵥ (z + nv) = P *ᵥ z + τ' *ᵥ intVector (-(C *ᵥ n)) + intVector (A *ᵥ n) := by
    rw [intVector_neg, intVector_mulVec, intVector_mulVec, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, thetaSeries_add_intVector, thetaSeries_add_mulVec_intVector hτ', ← ha n]
  have f1 : intVector (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ intVector (-(C *ᵥ n)) =
      nv ⬝ᵥ ((complexMatrix C)ᵀ * complexMatrix A) *ᵥ nv - nv ⬝ᵥ N *ᵥ nv := by
    rw [intVector_neg, intVector_mulVec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * complexMatrix C = complexMatrix A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : intVector (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(nv ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ intVector (C *ᵥ n) := by
    rw [intVector_neg, neg_dotProduct, dotProduct_add, hNdef, ← mulVec_mulVec,
      ← mulVec_dotProduct', dotProduct_comm (intVector (C *ᵥ n)) b, intVector_mulVec]
    ring
  have f4 : (z + nv) ⬝ᵥ N *ᵥ (z + nv) = z ⬝ᵥ N *ᵥ z + 2 * (nv ⬝ᵥ N *ᵥ z) + nv ⬝ᵥ N *ᵥ nv := by
    have := dotProduct_mulVec_comm_of_isSymm hN z nv
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine exp_mul_exp_mul_eq ?_
  rw [f1, f2, f4]
  ring

private theorem transformed_add_mulVec_intVector {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * complexMatrix D - complexMatrix B)
    (hQ : ((complexMatrix D)ᵀ + τ * (complexMatrix C)ᵀ) * P = 1)
    (hN : ((complexMatrix C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ intVector (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ intVector (D *ᵥ m)) -
        Real.pi * I * (intVector m ⬝ᵥ ((complexMatrix D)ᵀ * complexMatrix B) *ᵥ intVector m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ intVector m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaSeries τ' a b (P *ᵥ (z + τ *ᵥ intVector m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ intVector m) ⬝ᵥ ((complexMatrix C)ᵀ * P) *ᵥ
          (z + τ *ᵥ intVector m)))) =
      exp (-(Real.pi * I * (intVector m ⬝ᵥ τ *ᵥ intVector m)) -
          2 * Real.pi * I * (intVector m ⬝ᵥ (z + β))) *
        (thetaSeries τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((complexMatrix C)ᵀ * P) *ᵥ z)))) := by
  set N := (complexMatrix C)ᵀ * P with hNdef
  set mv := intVector m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ intVector (D *ᵥ m) + intVector (-(B *ᵥ m)) := by
    rw [intVector_neg, intVector_mulVec, intVector_mulVec, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, thetaSeries_add_intVector, thetaSeries_add_mulVec_intVector hτ']
  have hb' := hb m
  have hQ' : (complexMatrix D)ᵀ * P + τ * (N) = 1 := by
    rw [hNdef, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have g13 : intVector (D *ᵥ m) ⬝ᵥ τ' *ᵥ intVector (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((complexMatrix D)ᵀ * complexMatrix B) *ᵥ mv := by
    rw [intVector_mulVec, mulVec_dotProduct', mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (complexMatrix D)ᵀ * τ' * complexMatrix D + τ * N * τ =
        τ + (complexMatrix D)ᵀ * complexMatrix B := by
      rw [Matrix.mul_assoc _ τ', show τ' * complexMatrix D = P * τ + complexMatrix B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : intVector (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [intVector_mulVec, mulVec_dotProduct', mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have f4 : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := dotProduct_mulVec_comm_of_isSymm hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ intVector (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ intVector (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((complexMatrix D)ᵀ * complexMatrix B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine exp_mul_exp_mul_eq ?_
  rw [f4, dotProduct_add, dotProduct_comm (intVector (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * g13 - 2 * ↑Real.pi * I * g2

private lemma complex_block_relations {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (complexMatrix A)ᵀ * complexMatrix C = (complexMatrix C)ᵀ * complexMatrix A ∧
      (complexMatrix B)ᵀ * complexMatrix D = (complexMatrix D)ᵀ * complexMatrix B ∧
      (complexMatrix A)ᵀ * complexMatrix D - (complexMatrix C)ᵀ * complexMatrix B = 1 ∧
      complexMatrix C * (complexMatrix D)ᵀ = complexMatrix D * (complexMatrix C)ᵀ ∧
      (complexMatrix D)ᵀ * complexMatrix A - (complexMatrix B)ᵀ * complexMatrix C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := symplectic_block_relations h
  have h₆ := symplectic_transpose_mul_sub h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → complexMatrix X = complexMatrix Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      complexMatrix (X * Y) = complexMatrix X * complexMatrix Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      complexMatrix (X - Y) = complexMatrix X - complexMatrix Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have hone : complexMatrix (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have htr : ∀ X : Matrix (Fin g) (Fin g) ℤ, complexMatrix Xᵀ = (complexMatrix X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, htr, htr] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, htr, htr] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, htr, htr, hone] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, htr, htr] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, htr, htr, hone] at this

theorem symplectic_transform_matrices (hact : SymplecticActionSiegel)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel (symplecticAction γ τ) ∧ IsUnit ((symplecticDenominator γ τ)⁻¹ᵀ).det ∧
      (symplecticDenominator γ τ)⁻¹ᵀ =
        complexMatrix γ.toBlocks₁₁ - symplecticAction γ τ * complexMatrix γ.toBlocks₂₁ ∧
      (symplecticDenominator γ τ)⁻¹ᵀ * τ =
        symplecticAction γ τ * complexMatrix γ.toBlocks₂₂ - complexMatrix γ.toBlocks₁₂ ∧
      ((complexMatrix γ.toBlocks₂₂)ᵀ + τ * (complexMatrix γ.toBlocks₂₁)ᵀ) *
        (symplecticDenominator γ τ)⁻¹ᵀ = 1 ∧
      ((complexMatrix γ.toBlocks₂₁)ᵀ * (symplecticDenominator γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨hdet, hsieg, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    complex_block_relations (fromBlocks_toBlocks_mem_symplecticGroup hγ)
  set Ac := complexMatrix γ.toBlocks₁₁
  set Bc := complexMatrix γ.toBlocks₁₂
  set Cc := complexMatrix γ.toBlocks₂₁
  set Dc := complexMatrix γ.toBlocks₂₂
  set Q := symplecticDenominator γ τ with hQdef
  set τ' := symplecticAction γ τ with hτ'def
  have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdet
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hdet
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQQ, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have hQt : Qᵀ = Dcᵀ + τ * Ccᵀ := by
    rw [hQdef, symplecticDenominator, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hτ'Q : Qᵀ * τ' = τ * Acᵀ + Bcᵀ := by
    conv_lhs => rw [← hsieg.1.eq]
    rw [hτ'def, symplecticAction, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      symplecticNumerator, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨hsieg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q hdet)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hτ'Q, hQt]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hτ'Q, hQt]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← hQt, hQP]
  · have hC : Q * Ccᵀ = Cc * Qᵀ := by
      rw [hQt, hQdef, symplecticDenominator, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : Ccᵀ * Q⁻¹ᵀ = Q⁻¹ * Cc := by
      calc Ccᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * Ccᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * Cc := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma halfVector_dotProduct_intVector (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ intVector v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, intVector, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma intVector_dotProduct_complexMatrix (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVector n ⬝ᵥ complexMatrix S *ᵥ intVector n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← intVector_mulVec]
  simp [dotProduct, intVector]

private lemma complexMatrix_transpose_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (complexMatrix X)ᵀ * complexMatrix Y = complexMatrix (Xᵀ * Y) := by
  rw [show complexMatrix (Xᵀ * Y) = complexMatrix Xᵀ * complexMatrix Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma exp_pi_mul_two_mul_int (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma transformedCharacteristic_add_intVector {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ intVector (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ intVector (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (intVector n ⬝ᵥ ((complexMatrix γ.toBlocks₂₁)ᵀ *
          complexMatrix γ.toBlocks₁₁) *ᵥ intVector n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ intVector n)) := by
  have hb := fromBlocks_toBlocks_mem_symplecticGroup hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := symplectic_block_relations hb
  obtain ⟨k, hk⟩ := exists_transpose_mulVec_diag_left hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := exists_dotProduct_mulVec_eq_diag_add hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, halfVector_dotProduct_intVector,
    halfVector_dotProduct_intVector, complexMatrix_transpose_mul,
    intVector_dotProduct_complexMatrix]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_mul_two_mul_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma transformedCharacteristic_add_mulVec {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          intVector (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          intVector (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (intVector m ⬝ᵥ ((complexMatrix γ.toBlocks₂₂)ᵀ *
          complexMatrix γ.toBlocks₁₂) *ᵥ intVector m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ intVector m))) := by
  have hb := fromBlocks_toBlocks_mem_symplecticGroup hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := symplectic_block_relations hb
  obtain ⟨k, hk⟩ := exists_transpose_mulVec_diag_right hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := exists_dotProduct_mulVec_eq_diag_add hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have hk2 := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at hk2
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hk2
    linear_combination (-1 : ℤ) * hk2
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, halfVector_dotProduct_intVector,
    halfVector_dotProduct_intVector, complexMatrix_transpose_mul,
    intVector_dotProduct_complexMatrix]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_mul_two_mul_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem exists_transformed_thetaSeries_eq (hact : SymplecticActionSiegel) (hspan : LevelThetaSpan)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      thetaSeries (symplecticAction γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((complexMatrix γ.toBlocks₂₁)ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaSeries τ 0 0 z := by
  obtain ⟨hsieg, -, hP₁, hP₂, hQ, hN⟩ := symplectic_transform_matrices hact hγ hτ
  refine exists_eq_mul_thetaSeries hspan hτ 0 0 ?_
    (fun n z => transformed_add_intVector hsieg.1 hP₁ hN _ _ 0
      (transformedCharacteristic_add_intVector hγ) n z)
    (fun m z => transformed_add_mulVec_intVector hτ.1 hsieg.1 hP₂ hQ hN _ _ 0
      (transformedCharacteristic_add_mulVec hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((complexMatrix γ.toBlocks₂₁)ᵀ *
      (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (differentiable_thetaSeries_div_mulVec 2 two_pos hsieg _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem exists_transformed_thetaSeries_eq_ne_zero (hact : SymplecticActionSiegel)
    (hspan : LevelThetaSpan) (hnz : ThetaFunctionNonzero)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      thetaSeries (symplecticAction γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((complexMatrix γ.toBlocks₂₁)ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaSeries τ 0 0 z := by
  obtain ⟨s, hs⟩ := exists_transformed_thetaSeries_eq hact hspan hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨hsieg, hPu, -⟩ := symplectic_transform_matrices hact hγ hτ
  set P := (symplecticDenominator γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ hsieg
    (residueOf 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      residueOf 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 hPu)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, thetaSeries_div_eq 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end AbcNumberFields.ThetaHeights
