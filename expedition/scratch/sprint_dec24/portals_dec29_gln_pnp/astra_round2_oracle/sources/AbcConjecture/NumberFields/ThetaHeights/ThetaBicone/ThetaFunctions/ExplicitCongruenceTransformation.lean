module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ExplicitTransformation
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.TransformedThetaSeries
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SiegelSymplecticAction
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.LevelTheta.Span
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.ThetaFunctionSmooth
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaFunctionNonzero
import AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma mulVec_dotProduct_eq (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma congruence_block_parity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    symplectic_block_relations (fromBlocks_toBlocks_mem_symplecticGroup hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def phaseNumerator (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma phaseNumerator_sub_dvd {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ phaseNumerator α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      phaseNumerator α β κ δ N (N * (2 * t)) a b := by
  have G1 : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [mulVec_dotProduct_eq, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [mulVec_dotProduct_eq, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G3 : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have G4 : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [mulVec_dotProduct_eq, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G5 : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [phaseNumerator, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (G1 + G2 - G3 - G4 + G5)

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

private lemma map_mulVec_residueVector {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ residueVector M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, residueVector, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma intVector_add (u v : Fin g → ℤ) : intVector (u + v) = intVector u + intVector v := by
  ext j; simp [intVector]

private lemma intCast_dotProduct (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = intVector u ⬝ᵥ intVector v := by
  simp [dotProduct, intVector]

private lemma residueVector_eq_smul {M : ℕ} (a : Fin g → Fin M) :
    residueVector M a = (M : ℂ)⁻¹ • intVector (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [residueVector, intVector, div_eq_inv_mul]

private lemma phase_eq {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • intVector a + intVector p) ⬝ᵥ ((M : ℂ)⁻¹ • intVector b + intVector q) / 2 -
        ((M : ℂ)⁻¹ • intVector a) ⬝ᵥ ((M : ℂ)⁻¹ • intVector b) / 2 +
        ((M : ℂ)⁻¹ • intVector a + intVector p) ⬝ᵥ intVector e =
      ((M : ℂ)⁻¹ • intVector a) ⬝ᵥ intVector (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [intVector_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, intCast_dotProduct]
  field_simp
  ring

private theorem exists_congruence_transformation_scalar (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', SameClass M N c c' → ε c = ε c') ∧
          ∀ τ, Siegel τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            thetaFunction M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaFunction M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, hMt⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hMt; omega
    · exact h
  have hMtZ : (M : ℤ) = N * (2 * t) := by rw [hMt]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [hMtZ, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hD₁ : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := congruence_block_parity hγ hr0 hA₁ hB₁ hC₁ hD₁
  obtain ⟨W, hW⟩ : ∃ W : Characteristic g M → ℤ, ∀ c, W c = phaseNumerator α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [hMt, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v hv using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := hv j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := phaseNumerator_sub_dvd h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have hWk : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, hMtZ]; linear_combination hk
    have hk1 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [hWk, hsplit, Complex.exp_add, hk1, mul_one]
  have hact := symplecticActionSiegel_holds
  set Ac := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hAc
  set Bc := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set Cc := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hCc
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hDc
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, hPunit, hPA, hPτ, hPQ, hNs⟩ := symplectic_transform_matrices hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_transformed_thetaSeries_eq_ne_zero hact levelThetaSpan_holds
    thetaFunctionNonzero_holds hγ hτ
  simp only [complexMatrix, ← hAc, ← hBc, ← hCc, ← hDc, ← hd₁, ← hd₂] at hPA hPτ hPQ hNs hs hPunit
  set P := (symplecticDenominator γ τ)⁻¹ᵀ with hP
  set Nm := Ccᵀ * P with hNm
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set pv : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with hpv
  set qv : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have hd₁e : d₁ = intVector e₁ := by
    ext i
    simp only [hd₁, he₁, intVector]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hd₂e : d₂ = intVector e₂ := by
    ext i
    simp only [hd₂, he₂, intVector]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hxeq : Dc *ᵥ residueVector M c.1 - Cc *ᵥ residueVector M c.2 =
      residueVector M c.1 + intVector pv := by
    rw [hDc, hCc, map_mulVec_residueVector, map_mulVec_residueVector]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * pv j := by
      rw [hD₁, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hpv, Pi.sub_apply]
      rw [hMtZ, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, residueVector, intVector]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have hyeq : Ac *ᵥ residueVector M c.2 - Bc *ᵥ residueVector M c.1 =
      residueVector M c.2 + intVector qv := by
    rw [hAc, hBc, map_mulVec_residueVector, map_mulVec_residueVector]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * qv j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [hMtZ, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, residueVector, intVector]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : symplecticAction γ τ *ᵥ (Dc *ᵥ residueVector M c.1 - Cc *ᵥ residueVector M c.2) +
      (Ac *ᵥ residueVector M c.2 - Bc *ᵥ residueVector M c.1) =
      P *ᵥ (τ *ᵥ residueVector M c.1 + residueVector M c.2) := by
    rw [mulVec_add, mulVec_mulVec, hPτ, hPA, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * Cc = Nm := by
    have h := hNs.eq
    simp only [hNm, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + Nm * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ residueVector M c.1 - Cc *ᵥ residueVector M c.2) =
      residueVector M c.1 - Nm *ᵥ (τ *ᵥ residueVector M c.1 + residueVector M c.2) := by
    have e1' : Pᵀ * Dc = 1 - Nm * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, e1', e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [hxeq, hyeq] at hx
  rw [hxeq] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ Nm *ᵥ w))) *
      thetaSeries (symplecticAction γ τ) d₁ d₂ (P *ᵥ w) = s * thetaSeries τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := thetaSeries_transform_of_zero hτ.1 hTs.1 hNs d₁ d₂ s hs'
    (residueVector M c.1) (residueVector M c.2) _ _ z hx hy
  have hx1 : residueVector M c.1 + intVector pv + intVector e₁ =
      residueVector M c.1 + intVector (pv + e₁) := by rw [intVector_add, add_assoc]
  have hy1 : residueVector M c.2 + intVector qv + intVector e₂ =
      residueVector M c.2 + intVector (qv + e₂) := by rw [intVector_add, add_assoc]
  rw [hd₁e, hd₂e, hx1, hy1, thetaSeries_add_intVector_left, thetaSeries_add_intVector_right,
    residueVector_eq_smul c.1, residueVector_eq_smul c.2, phase_eq hM] at hgen
  rw [show siegelAction γ τ = symplecticAction γ τ from rfl, thetaFunction_eq_thetaSeries,
    thetaFunction_eq_thetaSeries, residueVector_eq_smul c.1, residueVector_eq_smul c.2]
  have hWc : W c = pv ⬝ᵥ b - a ⬝ᵥ qv + (M : ℤ) * (pv ⬝ᵥ qv) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((pv ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨pv ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • intVector a) ⬝ᵥ intVector (qv + e₂))))
  rw [hgen]
  simp only [hWc, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma siegelChart_siegelCoords_sub {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hτ₀ : τ₀.IsSymm) : siegelChart τ₀ (siegelCoords (τ - τ₀)) = τ := by
  change τ₀ + siegelMatrix (siegelCoords (τ - τ₀)) = τ
  rw [siegelMatrix_siegelCoords (hτ.sub hτ₀)]
  abel

private lemma continuous_siegelCoords : Continuous (siegelCoords (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold siegelCoords
  split_ifs <;> fun_prop

private theorem continuousOn_thetaFunction (M : ℕ) (c : Characteristic g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaFunction M x.1 x.2 c)
      {x | Siegel x.1} := by
  intro x₀ hx₀
  have hx₀' : Siegel x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := thetaFunctionSmooth_holds g M x₀.1 hx₀'
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (SiegelIndex g → ℂ) × (Fin g → ℂ) :=
    fun x => (siegelCoords (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_siegelCoords.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : siegelCoords (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [siegelCoords]
  have hmem : φ x₀ ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : Siegel x.1 := hx
    simp only [Function.comp_apply, φ, siegelChart_siegelCoords_sub hx'.1 hx₀'.1]
  · simp only [Function.comp_apply, φ, siegelChart_siegelCoords_sub hx₀'.1 hx₀'.1]

private lemma continuousAt_denominator_inv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : Siegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹) τ₀ := by
  have hu := (symplecticActionSiegel_holds g γ hγ τ₀ hτ₀).1
  have hd : Continuous (symplecticDenominator γ) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuousAt_denominator_invTranspose
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : Siegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAt_denominator_inv hγ hτ₀)

private lemma continuousAt_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ₀ : Siegel τ₀) :
    ContinuousAt (siegelAction γ) τ₀ := by
  have hn : Continuous (symplecticNumerator γ) := by
    unfold symplecticNumerator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuousAt_denominator_inv hγ hτ₀))

private theorem continuousOn_scalar {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : Characteristic g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, Siegel τ → ∀ z c,
      thetaFunction M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaFunction M τ z c) :
    ContinuousOn S {τ | Siegel τ} := by
  intro τ₀ hτ₀
  have hτ₀' : Siegel τ₀ := hτ₀
  let c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := thetaFunctionNonzero_holds g M τ₀ hτ₀' c₀
  have hθ := continuousOn_thetaFunction M c₀
  have hP := continuousAt_denominator_invTranspose hγ hτ₀'
  have hden : ContinuousWithinAt (fun τ => thetaFunction M τ z₀ c₀) {τ | Siegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaFunction M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) hτ₀')
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have hmv : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hmap : ContinuousAt (fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuousAt_siegelAction hγ hτ₀').prodMk (hmv.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => thetaFunction M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | Siegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaFunction M x.1 x.2 c₀)
      (f := fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (symplecticActionSiegel_holds g γ hγ τ₀ hτ₀').2.1) hmap.continuousWithinAt
      (fun τ (hτ : Siegel τ) => (symplecticActionSiegel_holds g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have hexp := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | Siegel τ})
  have hne : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel τ}, thetaFunction M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((hexp.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hne, self_mem_nhdsWithin] with τ hτ hτS
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ hτS z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ hτ₀' z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem thetaCongruenceTransformationExplicit_holds : ThetaCongruenceTransformationExplicit := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := exists_congruence_transformation_scalar g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : Siegel τ then (hτ τ h).choose else 0
  have hS : ∀ τ, Siegel τ → S τ ≠ 0 ∧ ∀ z c,
      thetaFunction M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaFunction M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuousOn_scalar hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (symplecticDenominator γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (symplecticDenominator γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuousAt_denominator_invTranspose hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuousAt_denominator_invTranspose hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end AbcNumberFields.ThetaHeights
