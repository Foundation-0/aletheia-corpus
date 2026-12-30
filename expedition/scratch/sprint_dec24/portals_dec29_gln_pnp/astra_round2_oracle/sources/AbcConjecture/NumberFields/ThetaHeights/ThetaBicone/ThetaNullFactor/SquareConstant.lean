module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorSquare
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaNullFactor.ThetaSquare
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.NoCommonZero

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma thetaSeries_zero_transform {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, thetaSeries τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * thetaSeries τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    thetaSeries τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * thetaSeries τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have k1 := thetaSeries_eq_exp_mul_thetaSeries_zero hτ' x y 0
  have k2 := thetaSeries_eq_exp_mul_thetaSeries_zero hτ m₁ m₂ 0
  simp only [zero_add] at k1 k2
  rw [hx] at k1
  rw [← hw] at k2
  have hsw : thetaSeries τ' 0 0 (P *ᵥ w) =
      s * thetaSeries τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [k1, k2, hsw]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have S2 : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have S3 : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, S2, S3]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * thetaSeries τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * thetaSeries τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev halfVector (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma intVector_half {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    intVector (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [intVector, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma exists_thetaSeries_half_transform {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : CongruentOne 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ,
      IsThetaNullFactor γ τ s →
        thetaSeries (siegelAction γ τ) (halfVector u) (halfVector v) 0 =
          ε * s * thetaSeries τ (halfVector u) (halfVector v) 0 := by
  set Ac := complexMatrix γ.toBlocks₁₁ with hAc
  set Bc := complexMatrix γ.toBlocks₁₂ with hBc
  set Cc := complexMatrix γ.toBlocks₂₁ with hCc
  set Dc := complexMatrix γ.toBlocks₂₂ with hDc
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      complexMatrix (X - 1) = complexMatrix X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [complexMatrix, h]
  have hev : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set kv : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have hk2 : ∀ i, 2 ∣ kv i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (hev _ hD u i) (hev _ hC v i)
  have hl2 : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (hev _ hA v i) (hev _ hB u i)
  set k : Fin g → ℤ := fun i => kv i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := halfVector u + intVector k with hxdef
  set y : Fin g → ℂ := halfVector v + intVector l with hydef
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = complexMatrix X *ᵥ halfVector p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, complexMatrix, Matrix.map_apply, halfVector]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ halfVector u - Cc *ᵥ halfVector v := by
    rw [hxdef, intVector_half hk2]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hDc, hCc]
    simp only [Pi.sub_apply, halfVector]
    ring
  have hye : y = Ac *ᵥ halfVector v - Bc *ᵥ halfVector u := by
    rw [hydef, intVector_half hl2]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hAc, hBc]
    simp only [Pi.sub_apply, halfVector]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ intVector l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - halfVector u ⬝ᵥ halfVector v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨hsieg, -, hP₁, hP₂, hQ, hN⟩ := symplectic_transform_matrices symplecticActionSiegel_holds hγ hτ
  have hs' : ∀ w, thetaSeries (symplecticAction γ τ) 0 0 ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (Ccᵀ * (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * thetaSeries τ 0 0 w := fun w => hs w
  change thetaSeries (symplecticAction γ τ) (halfVector u) (halfVector v) 0 = _
  generalize (symplecticDenominator γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize symplecticAction γ τ = τ' at hs' hP₁ hP₂ hsieg ⊢
  have hPC : Pᵀ * Cc = Ccᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have hQt : Pᵀ * Dc + Pᵀ * Cc * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have hPD : Pᵀ * Dc = 1 - Ccᵀ * P * τ := by
    rw [← hQt, ← hPC]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ halfVector u + halfVector v) := by
    rw [hxe, hye, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = halfVector u - (Ccᵀ * P) *ᵥ (τ *ᵥ halfVector u + halfVector v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hPD, hPC]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := thetaSeries_zero_transform hτ.1 hsieg.1 s hs' _ _ x y hx hy
  have hshift : thetaSeries τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ intVector l)) * thetaSeries τ' (halfVector u) (halfVector v) 0 := by
    rw [hydef, thetaSeries_add_intVector_right, hxdef, thetaSeries_add_intVector_left]
  have hfin : thetaSeries τ' (halfVector u) (halfVector v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ intVector l))) * thetaSeries τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma thetaConstant_two_eq (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g 2) :
    thetaConstant 2 τ c = thetaSeries τ (halfVector fun j => ((c.1 j : ℕ) : ℤ))
      (halfVector fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold thetaConstant
  rw [thetaFunction_eq_thetaSeries]
  congr 1 <;> ext j <;> simp [residueVector, halfVector]

private lemma mem_siegelDomain_of_siegel {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ siegelDomain g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_siegel : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have hmap : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [hmap]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma continuousOn_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (siegelAction γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro τ hτ
  have hdet : IsUnit (siegelActionDenom γ τ).det := (symplecticActionSiegel_holds g γ hγ τ hτ).1
  have hden : Continuous (siegelActionDenom γ) := by
    unfold siegelActionDenom
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (siegelActionDenom γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (siegelActionDenom γ τ).det := by
      have := NormedRing.inverse_continuousAt hdet.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (siegelAction γ) τ := by
    unfold siegelAction
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem thetaNullFactorConstant_holds : ThetaNullFactorConstant := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, hmod⟩ :=
    thetaConstantModular_holds symplecticActionSiegel_holds g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : Characteristic g 2 => exists_thetaSeries_half_transform hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, Siegel τ → ∀ s, IsThetaNullFactor γ τ s → ∀ c,
      thetaConstant 2 (siegelAction γ τ) c = ε c * s * thetaConstant 2 τ c := by
    intro τ hτ s hs c
    rw [thetaConstant_two_eq, thetaConstant_two_eq]
    exact hε c τ hτ s hs
  have hdet : ∀ τ, Siegel τ → (siegelActionDenom γ τ).det ≠ 0 := fun τ hτ =>
    (symplecticActionSiegel_holds g γ hγ τ hτ).1.ne_zero
  set T : Matrix (Characteristic g 2) (Characteristic g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have hSfin : S.Finite := Finset.finite_toSet _
  have hval : ∀ τ, Siegel τ → ∀ s, IsThetaNullFactor γ τ s →
      s ^ 2 / (siegelActionDenom γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, hh2, hrel⟩ := hmod τ hτ
    have hd := hdet τ hτ
    have hh2' : h ^ 2 = (siegelActionDenom γ τ).det := hh2
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← hh2']; ring)
    set V : Characteristic g 2 → ℂ := fun c => thetaConstant 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := thetaNoCommonZero_holds g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have hTV : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) hh0]
      linear_combination -e
    have hker : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have hsc : (Matrix.scalar (Characteristic g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, hsc, hTV, sub_self]
    have hdet0 : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, hker⟩
    have hroot : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact hdet0
    have : s ^ 2 / (siegelActionDenom γ τ).det = (s / h) ^ 2 := by
      rw [← hh2']; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, hroot, rfl⟩
  have huniq : ∀ τ, Siegel τ → ∀ s s', IsThetaNullFactor γ τ s → IsThetaNullFactor γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := thetaNoCommonZero_holds g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : Siegel τ then
    (exists_isThetaNullFactor hγ h2 hτ).choose ^ 2 / (siegelActionDenom γ τ).det else 0 with hFdef
  have hF : ∀ τ (hτ : Siegel τ) s, IsThetaNullFactor γ τ s →
      F τ = s ^ 2 / (siegelActionDenom γ τ).det := by
    intro τ hτ s hs
    rw [hFdef]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (exists_isThetaNullFactor hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (siegelActionDenom γ τ).det := by
    unfold siegelActionDenom
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | Siegel τ} := by
    intro τ₀ hτ₀
    obtain ⟨c₀, hc₀⟩ := thetaNoCommonZero_holds g 2 (dvd_refl 2) two_pos τ₀ hτ₀
    have hθc : ContinuousOn (fun τ => thetaConstant 2 τ c₀) {τ | Siegel τ} :=
      ((generatorsRegular_holds g 2).1 c₀).2.mono fun τ hτ => mem_siegelDomain_of_siegel hτ
    have hθγ : ContinuousOn (fun τ => thetaConstant 2 (siegelAction γ τ) c₀) {τ | Siegel τ} :=
      ((generatorsRegular_holds g 2).1 c₀).2.comp (continuousOn_siegelAction hγ)
        fun τ hτ => mem_siegelDomain_of_siegel (symplecticActionSiegel_holds g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (thetaConstant 2 (siegelAction γ τ) c₀ / (ε c₀ * thetaConstant 2 τ c₀)) ^ 2 /
        (siegelActionDenom γ τ).det with hGdef
    have hG : ContinuousWithinAt G {τ | Siegel τ} τ₀ :=
      (((hθγ τ₀ hτ₀).div (continuousWithinAt_const.mul (hθc τ₀ hτ₀))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (hdet τ₀ hτ₀)
    have hFG : ∀ τ, Siegel τ → thetaConstant 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ hne
      obtain ⟨s, -, hs⟩ := exists_isThetaNullFactor hγ h2 hτ
      rw [hF τ hτ s hs, hGdef]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * thetaConstant 2 τ c₀ / (ε c₀ * thetaConstant 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) hne)]; ring
      rw [hq]
    have hne : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel τ}, thetaConstant 2 τ c₀ ≠ 0 :=
      (hθc τ₀ hτ₀).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have hev : F =ᶠ[nhdsWithin τ₀ {τ | Siegel τ}] G := by
      filter_upwards [self_mem_nhdsWithin, hne] with τ hτ hτne
      exact hFG τ hτ hτne
    exact hG.congr_of_eventuallyEq hev (hFG τ₀ hτ₀ hc₀)
  have hτI : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | Siegel τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := exists_isThetaNullFactor hγ h2 hτ
    rw [hF τ hτ s hs]
    exact hval τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_siegel.isPreconnected.constant_of_mapsTo hSfin.isDiscrete hcont hmaps hτ hτI
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (hdet τ hτ)]

end AbcNumberFields.ThetaHeights
