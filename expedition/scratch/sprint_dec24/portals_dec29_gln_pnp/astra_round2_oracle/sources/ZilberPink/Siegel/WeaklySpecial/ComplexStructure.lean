import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex

variable {g : ℕ}

private abbrev realPart (τ : Pt g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev imagPart (τ : Pt g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma complexStructure_eq_fromBlocks (τ : Pt g) : cx τ = fromBlocks (realPart τ * (imagPart τ)⁻¹)
    (-(imagPart τ + realPart τ * (imagPart τ)⁻¹ * realPart τ)) (imagPart τ)⁻¹
    (-((imagPart τ)⁻¹ * realPart τ)) := rfl

private lemma isUnit_det_im {τ : Pt g} (h : τ ∈ siegel g) : IsUnit (imagPart τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma isSymm_re_im {τ : Pt g} (h : τ.IsSymm) : (realPart τ).IsSymm ∧ (imagPart τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma complexStructure_mul_self₂ {τ : Pt g} (h : τ ∈ siegel g) : cx τ * cx τ = -1 := by
  have hu := isUnit_det_im h
  have h1 : imagPart τ * (imagPart τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (imagPart τ)⁻¹ * imagPart τ = 1 := nonsing_inv_mul _ hu
  have h1' (M : Matrix (Fin g) (Fin g) ℝ) : imagPart τ * ((imagPart τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (imagPart τ)⁻¹ * (imagPart τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [complexStructure_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h1', h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma isSymplecticLie_complexStructure {τ : Pt g} (h : τ ∈ siegel g) : IsSymplecticLie (cx τ) := by
  obtain ⟨hx, hy⟩ := isSymm_re_im h.1
  have hw : ((imagPart τ)⁻¹)ᵀ = (imagPart τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [IsSymplecticLie, complexStructure_eq_fromBlocks, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma quadraticForm_eq_conj_fromBlocks {τ : Pt g} (h : τ ∈ siegel g) : qf τ =
    (fromBlocks 1 (-realPart τ) 0 1)ᵀ * fromBlocks (imagPart τ)⁻¹ 0 0 (imagPart τ) *
      fromBlocks 1 (-realPart τ) 0 1 := by
  obtain ⟨hx, -⟩ := isSymm_re_im h.1
  rw [qf, complexStructure_eq_fromBlocks, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma posDef_fromBlocks_diag {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v hv => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact hv (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma siegelQuadForm_posDef {τ : Pt g} (h : τ ∈ siegel g) : (qf τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-realPart τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [quadraticForm_eq_conj_fromBlocks h, ← conjTranspose_eq_transpose_of_trivial]
  exact (posDef_fromBlocks_diag h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma siegelQuadForm_det {τ : Pt g} (h : τ ∈ siegel g) : (qf τ).det = 1 := by
  rw [quadraticForm_eq_conj_fromBlocks h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (isUnit_det_im h), mul_one, one_mul, mul_one]

private lemma isComplexStructure_iff (τ : Pt g) (A : Mat g ℝ) :
    IsComplexStructureOf τ A ↔
      A * fromBlocks (imagPart τ) (realPart τ) 0 1 = fromBlocks (realPart τ) (-imagPart τ) 1 0 := by
  have hre : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have him : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have hext : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hFre : (fromRows τ (1 : Pt g)).map re = fromRows (realPart τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hFim : (fromRows τ (1 : Pt g)).map im = fromRows (imagPart τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (imagPart τ) (realPart τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (imagPart τ) 0) (fromRows (realPart τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (realPart τ) (-imagPart τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (realPart τ) 1) (-fromRows (imagPart τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have hIre : (I • fromRows τ (1 : Pt g)).map re = -(fromRows τ (1 : Pt g)).map im := by
    ext i j; simp
  have hIim : (I • fromRows τ (1 : Pt g)).map im = (fromRows τ (1 : Pt g)).map re := by
    ext i j; simp
  rw [IsComplexStructureOf, hext, hre, him, hIre, hIim, hFre, hFim, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma complexStructure_mul_fromBlocks {τ : Pt g} (h : τ ∈ siegel g) :
    cx τ * fromBlocks (imagPart τ) (realPart τ) 0 1 =
      fromBlocks (realPart τ) (-imagPart τ) 1 0 := by
  have h2 : (imagPart τ)⁻¹ * imagPart τ = 1 := nonsing_inv_mul _ (isUnit_det_im h)
  rw [complexStructure_eq_fromBlocks, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma isComplexStructure_iff_eq {τ : Pt g} (h : τ ∈ siegel g) (A : Mat g ℝ) : IsComplexStructureOf τ A ↔ A = cx τ := by
  have hK : IsUnit (fromBlocks (imagPart τ) (realPart τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_det_im h
  rw [isComplexStructure_iff, ← complexStructure_mul_fromBlocks h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma injOn_complexStructure : Set.InjOn cx (siegel g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [complexStructure_eq_fromBlocks, complexStructure_eq_fromBlocks, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have him : imagPart τ₁ = imagPart τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (isUnit_det_im h₁), hC,
      nonsing_inv_nonsing_inv _ (isUnit_det_im h₂)]
  have hre : realPart τ₁ = realPart τ₂ := by
    have e1 : realPart τ₁ = realPart τ₁ * (imagPart τ₁)⁻¹ * imagPart τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_im h₁), Matrix.mul_one]
    have e2 : realPart τ₂ = realPart τ₂ * (imagPart τ₂)⁻¹ * imagPart τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_im h₂), Matrix.mul_one]
    rw [e1, e2, hA, him]
  ext i j
  exact Complex.ext (congrFun (congrFun hre i) j) (congrFun (congrFun him i) j)

private lemma continuousOn_complexStructure : ContinuousOn cx (siegel g) := by
  have hre : Continuous (realPart : Pt g → _) := continuous_id.matrix_map continuous_re
  have him : Continuous (imagPart : Pt g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : Pt g => (imagPart τ)⁻¹) (siegel g) := by
    have hdet : ContinuousOn (fun τ : Pt g => ((imagPart τ).det)⁻¹) (siegel g) :=
      (him.matrix_det.continuousOn).inv₀ fun τ h => (isUnit_det_im h).ne_zero
    have := hdet.smul (him.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have hre' : Continuous ((siegel g).domRestrict (realPart : Pt g → _)) :=
    hre.comp continuous_subtype_val
  have him' : Continuous ((siegel g).domRestrict (imagPart : Pt g → _)) :=
    him.comp continuous_subtype_val
  show Continuous fun τ : siegel g => fromBlocks (realPart τ.1 * (imagPart τ.1)⁻¹)
    (-(imagPart τ.1 + realPart τ.1 * (imagPart τ.1)⁻¹ * realPart τ.1)) (imagPart τ.1)⁻¹
    (-((imagPart τ.1)⁻¹ * realPart τ.1))
  exact Continuous.matrix_fromBlocks (hre'.matrix_mul hinv)
    ((him'.add ((hre'.matrix_mul hinv).matrix_mul hre')).neg) hinv (hinv.matrix_mul hre').neg

private lemma siegel_nonempty : (siegel g).Nonempty := by
  refine ⟨I • (1 : Pt g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : Pt g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem L1_holds : L1 := fun _ =>
  ⟨fun _ h => ⟨complexStructure_mul_self₂ h, isSymplecticLie_complexStructure h, siegelQuadForm_posDef h, siegelQuadForm_det h, isComplexStructure_iff_eq h⟩,
    injOn_complexStructure, continuousOn_complexStructure, siegel_nonempty⟩

end SiegelZilberPink
