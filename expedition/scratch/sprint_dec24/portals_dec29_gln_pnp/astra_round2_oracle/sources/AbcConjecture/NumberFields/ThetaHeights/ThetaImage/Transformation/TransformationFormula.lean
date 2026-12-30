module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.TransformedThetaSeries
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.CharacteristicPermutation

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g M : ℕ}

private lemma eq_exp_neg_mul {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem thetaSeries_transform_of_zero {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * thetaSeries τ' d₁ d₂ (P *ᵥ w) =
      s * thetaSeries τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    thetaSeries τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaSeries τ m₁ m₂ z := by
  obtain ⟨v, hv⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← hv] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have hzv : z + τ *ᵥ m₁ + m₂ = z + v := by rw [hv]; abel
  have k1 := thetaSeries_eq_exp_mul_thetaSeries_zero hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have k2 := thetaSeries_eq_exp_mul_thetaSeries_zero hτ' d₁ d₂ (P *ᵥ (z + v))
  have k4 := thetaSeries_eq_exp_mul_thetaSeries_zero hτ m₁ m₂ z
  rw [hw] at k2
  rw [hzv] at k4
  have e2 := eq_exp_neg_mul k2
  have e4 := eq_exp_neg_mul k4
  have e3 : thetaSeries τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * thetaSeries τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [k1, e2, e3, e4]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have S6 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have S2 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have S3 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have S4 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := dotProduct_mulVec_comm_of_isSymm hτ' _ _
  have S7 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := dotProduct_mulVec_comm_of_isSymm hN _ _
  have S5 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [hv, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * S6 + (Real.pi * I) * S4 + (Real.pi * I) * S1 +
      (Real.pi * I) * S2 + (2 * Real.pi * I) * S3 + (Real.pi * I) * S7 + (Real.pi * I) * S5
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        thetaSeries τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma map_mulVec_residueVector (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, residueVector, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem characteristicAction_spec (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : Characteristic g M) :
    ∃ k l : Fin g → ℤ,
      residueVector M (characteristicAction γ hM c).1 + intVector k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      residueVector M (characteristicAction γ hM c).2 + intVector l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := characteristicMatrix γ *ᵥ characteristicVector c +
    ((2 * t / 2 : ℕ) : ℤ) • characteristicShift γ with hV
  have hres := characteristicVector_vectorCharacteristic hM V
  have hMc : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((characteristicAction γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, characteristicMatrix, characteristicVector, characteristicShift,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have hdiv := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at hdiv
    have hc := congrArg (fun s : ℤ => (s : ℂ)) hdiv
    have ht0 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, map_mulVec_residueVector, residueVector, intVector]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((characteristicAction γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, characteristicMatrix, characteristicVector, characteristicShift,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have hdiv := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at hdiv
    have hc := congrArg (fun s : ℤ => (s : ℂ)) hdiv
    have ht0 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, map_mulVec_residueVector, residueVector, intVector]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem exp_characteristic_pow (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ intVector l)) ^ (8 * M ^ 2) = 1 := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hXY : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) =
      ((∑ j, X j * Y j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hab : (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) =
      ((∑ j, a j * b j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hXe : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) =
      ((∑ j, X j * e j : ℤ) : ℂ) / (2 * M) := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hrl : (fun j => (r j : ℂ) / M) ⬝ᵥ intVector l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, intVector]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, hrl, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma residueVector_eq (a : Fin g → Fin M) :
    residueVector M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [residueVector]

theorem thetaFunctionTransformationOf_holds : ThetaFunctionTransformationOf := by
  intro hact hmem hspan hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : symplecticAction γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l hkl using fun c => characteristicAction_spec γ hMpos hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at hkl
  let π := characteristicEquiv hγ hMpos
  let K : Characteristic g M → ℂ := fun c =>
    (D *ᵥ residueVector M c.1 - C *ᵥ residueVector M c.2) ⬝ᵥ
        (A *ᵥ residueVector M c.2 - B *ᵥ residueVector M c.1) / 2 -
      residueVector M c.1 ⬝ᵥ residueVector M c.2 / 2 +
      (D *ᵥ residueVector M c.1 - C *ᵥ residueVector M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - residueVector M (π c).1 ⬝ᵥ intVector (l c))),
    fun c => ?_, fun T hT => characteristicEquiv_isTransversal hγ hMpos hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ residueVector M c.1 - C *ᵥ residueVector M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, map_mulVec_residueVector, map_mulVec_residueVector]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ residueVector M c.2 - B *ᵥ residueVector M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, map_mulVec_residueVector, map_mulVec_residueVector]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, residueVector_eq c.1, residueVector_eq c.2, residueVector_eq (π c).1, hd₂]
    exact exp_characteristic_pow hMpos _ _ _ _ _ _ _
  obtain ⟨hT, hPunit, hPA, hPτ, hPQ, hNs⟩ := symplectic_transform_matrices hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_transformed_thetaSeries_eq_ne_zero hact hspan hnz hγ hτ
  simp only [complexMatrix, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at hPA hPτ hPQ hNs hs hPunit
  set P := (symplecticDenominator γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, hPunit, fun z c => ?_⟩
  have hx : symplecticAction γ τ *ᵥ (D *ᵥ residueVector M c.1 - C *ᵥ residueVector M c.2) + (A *ᵥ residueVector M c.2 - B *ᵥ residueVector M c.1) =
      P *ᵥ (τ *ᵥ residueVector M c.1 + residueVector M c.2) := by
    rw [mulVec_add, mulVec_mulVec, hPτ, hPA, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := hNs.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ residueVector M c.1 - C *ᵥ residueVector M c.2) = residueVector M c.1 - N *ᵥ (τ *ᵥ residueVector M c.1 + residueVector M c.2) := by
    have e1' : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, e1', e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      thetaSeries (symplecticAction γ τ) d₁ d₂ (P *ᵥ w) = s * thetaSeries τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := thetaSeries_transform_of_zero hτ.1 hT.1 hNs d₁ d₂ s hs'
    (residueVector M c.1) (residueVector M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := hkl c
  rw [← h1, ← h2, thetaSeries_add_intVector_left, thetaSeries_add_intVector_right] at hgen
  rw [thetaFunction_eq_thetaSeries, thetaFunction_eq_thetaSeries,
    show π c = characteristicAction γ hMpos c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (residueVector M (characteristicAction γ hMpos c).1 ⬝ᵥ intVector (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end AbcNumberFields.ThetaHeights
