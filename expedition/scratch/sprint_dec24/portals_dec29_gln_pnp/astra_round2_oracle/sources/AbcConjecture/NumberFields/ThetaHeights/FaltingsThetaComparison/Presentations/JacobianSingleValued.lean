module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SquareMultiplier
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ArchimedeanNorm.Analytic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g M : ℕ}

private def zJacobianMatrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Characteristic g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (thetaFunction M τ z (I s)) fun j =>
      fderiv ℂ (fun w => thetaFunction M τ w (I s)) z (Pi.single j 1)

private def borderedMatrix (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma det_borderedMatrix (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (borderedMatrix a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : borderedMatrix a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [borderedMatrix, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma hasFDerivAt_mulVec_add (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma zJacobian_mul_det {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (hτ' : Siegel τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, thetaFunction M τ' (A *ᵥ z + b) c = u z * thetaFunction M τ z c)
    (I : Option (Fin g) → Characteristic g M) :
    zJacobian M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * zJacobian M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, Siegel σ → ∀ c : Characteristic g M,
      Differentiable ℂ fun w => thetaFunction M σ w c :=
    fun hσ c => ArchSqNormAnalytic.differentiable_thetaFunction hσ.2 c
  have hL : ∀ (c : Characteristic g M) (j : Fin g),
      fderiv ℂ (fun z => thetaFunction M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => thetaFunction M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (hasFDerivAt_mulVec_add A b z₀)
    have h1 : HasFDerivAt (fun z => thetaFunction M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have hv : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : Characteristic g M) (j : Fin g),
      fderiv ℂ (fun z => thetaFunction M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => thetaFunction M τ w c) z₀ (Pi.single j 1) +
          thetaFunction M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => thetaFunction M τ' (A *ᵥ z + b) c) =
        fun z => u z * thetaFunction M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have hmat : zJacobianMatrix M τ' (A *ᵥ z₀ + b) I * borderedMatrix 1 0 A =
      zJacobianMatrix M τ z₀ I *
        borderedMatrix (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, borderedMatrix, zJacobianMatrix, hrel]
      ring
    | some j =>
      have e1 : (zJacobianMatrix M τ' (A *ᵥ z₀ + b) I * borderedMatrix 1 0 A) s (some j) =
          fderiv ℂ (fun z => thetaFunction M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, borderedMatrix, zJacobianMatrix]
      have e2 : (zJacobianMatrix M τ z₀ I *
          borderedMatrix (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => thetaFunction M τ w (I s)) z₀ (Pi.single j 1) +
            thetaFunction M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, borderedMatrix, zJacobianMatrix,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det hmat
  rw [det_mul, det_mul, det_borderedMatrix, det_borderedMatrix, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (zJacobianMatrix M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (zJacobianMatrix M τ z₀ I).det
  rw [this]
  ring

private def levelLatticeFactor (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma differentiable_levelLatticeFactor (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (levelLatticeFactor M τ p) := by
  unfold levelLatticeFactor
  simp only [dotProduct]
  fun_prop

private lemma thetaFunction_add_level_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : Characteristic g M) :
    thetaFunction M τ (z + (M : ℂ) • latticePoint τ p q) c =
      levelLatticeFactor M τ p z * thetaFunction M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hlat : (M : ℂ) • latticePoint τ p q =
      latticePoint τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [latticePoint, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlat, thetaQuasiPeriodic_holds g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma congruentOne_of_mul_two {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : CongruentOne (M * 2) γ) : CongruentOne M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem wronskianSingleValued_of_stages (hB : ThetaNullsGiveTorsionValues)
    (hE : TorsionValuesGiveImage) (hLift : TorusMapLift) (hPer : LiftPeriodic)
    (hAff : TorusMapAffine) (hInj : ThetaMapInjective) (hJ : AffineTorusMapSymplectic)
    (hT : ThetaFunctionCongruenceTransformation) (hC : NullClassNonzero)
    (hV : ThetaVectorNonzero) (hS : ThetaSquareMultiplierTrivial) :
    WronskianSingleValued := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := nullMapCongruent_of_stages hB hE hLift hPer hAff hInj hJ g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM hdiv I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ hdiv
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * thetaConstant M τ₁ c = s₂ * thetaConstant M τ₂ c := fun c => by
    simpa [biconeScaled, thetaVector] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * thetaFunction M τ₁ z₁ c = t₂ * thetaFunction M τ₂ z₂ c := fun c => by
    simpa [biconeScaled] using congrFun heq (Sum.inr c)
  let c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have hnull : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ c, thetaConstant M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have hfun : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      ∃ c, thetaFunction M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [thetaFunctionVector] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := hnull τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := hnull τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := hfun τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := hfun τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have hκe : thetaConstant M τ₂ = (s₁ / s₂) • thetaConstant M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have hprop : NullProportional M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, hκe⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ hdiv) τ₁ τ₂ h₁ h₂ hprop
  obtain ⟨ε, hεc, hτε⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ hdiv) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := hτε τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', hsame, hne⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun hκe c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [thetaConstant, Pi.smul_apply, smul_eq_mul] at e₁ hne
    rw [hεc c c' hsame]
    apply mul_right_cancel₀ hne
    rw [← e₁, e₂]
  obtain ⟨u, hu_def⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, thetaFunction M (siegelAction γ τ₁) (A *ᵥ z) c =
      u z * thetaFunction M τ₁ z c := by
    intro z c
    rw [hθ z c, hu_def]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [hu_def]
    simp only
    field_simp [hh 0]
  have hdet : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ hdiv) γ hγ
      (congruentOne_of_mul_two hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at hdet
    exact hdet
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have huz : ∀ z, u z ≠ 0 := fun z => hu_def ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with hw_def
  have hw : A *ᵥ w = z₂ := by
    rw [hw_def, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have htw : ∀ c, thetaFunction M τ₁ w c = (t₁ / (t₂ * u w)) * thetaFunction M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, huz w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (huz w)),
      funext fun c => by simpa [thetaFunctionVector] using htw c⟩
  have hlat : ∀ z c, thetaFunction M τ₁ (1 *ᵥ z + (M : ℂ) • latticePoint τ₁ p q) c =
      levelLatticeFactor M τ₁ p z * thetaFunction M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact thetaFunction_add_level_lattice h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := hfun τ₁ w h₁
    have hθd := ArchSqNormAnalytic.differentiable_thetaFunction h₁.2 c
    have hθd' := ArchSqNormAnalytic.differentiable_thetaFunction h₂.2 c
    have hev : ∀ᶠ z in nhds w, thetaFunction M τ₁ z c ≠ 0 :=
      (hθd w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => thetaFunction M (siegelAction γ τ₁) (A *ᵥ z) c *
        (thetaFunction M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => thetaFunction M (siegelAction γ τ₁) (A *ᵥ z + 0) c) w :=
        (hθd' _).comp w (hasFDerivAt_mulVec_add A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((hθd w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have J1 := zJacobian_mul_det h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have J2 := zJacobian_mul_det h₁ h₁ 1 ((M : ℂ) • latticePoint τ₁ p q) _ z₁
    ((differentiable_levelLatticeFactor M τ₁ p) z₁) hlat I
  rw [add_zero, hw] at J1
  rw [one_mulVec, ← hpq, det_one, mul_one] at J2
  have ht' : t₁ = t₂ * u w * levelLatticeFactor M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := hfun τ₁ z₁ h₁
    have e := ht c
    have e2 : thetaFunction M τ₁ w c = levelLatticeFactor M τ₁ p z₁ * thetaFunction M τ₁ z₁ c := by
      rw [hpq]
      exact thetaFunction_add_level_lattice h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * zJacobian M (siegelAction γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * J1 - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * J2

end AbcNumberFields.ThetaHeights
