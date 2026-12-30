module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def chartJacobianMatrix (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def chartDerivMatrix (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def factorMatrix (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma eq_sum_single (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma chartJacobianMatrix_mul {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (hΦ0 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    chartJacobianMatrix G * chartDerivMatrix Φ = chartJacobianMatrix fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [chartJacobianMatrix, chartDerivMatrix, Matrix.mul_apply, Fintype.sum_option, hΦ0]
  | some p =>
    have hGΦ : DifferentiableAt ℂ (G s) (Φ 0) := by rw [hΦ0]; exact hG s
    simp only [chartJacobianMatrix, chartDerivMatrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 hGΦ hΦ, ContinuousLinearMap.comp_apply, hΦ0]
    conv_rhs => rw [eq_sum_single (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma chartJacobianMatrix_smul {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    chartJacobianMatrix (fun s t => S t * κ s * F s t) =
      diagonal κ * (chartJacobianMatrix F * factorMatrix S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [chartJacobianMatrix, factorMatrix, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [chartJacobianMatrix, factorMatrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma det_factorMatrix (S : (ι → ℂ) → ℂ) :
    (factorMatrix S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have hblocks : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (factorMatrix S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [factorMatrix, diagonal_apply]
  rw [hblocks, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma det_chartJacobianMatrix_transport {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (hΦ0 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (chartJacobianMatrix G).det * (chartDerivMatrix Φ).det =
      (∏ s, κ s) * (chartJacobianMatrix F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have hcongr : chartJacobianMatrix (fun s => G s ∘ Φ) =
      chartJacobianMatrix (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [chartJacobianMatrix, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [chartJacobianMatrix, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, chartJacobianMatrix_mul hΦ0 hΦ hG, hcongr, chartJacobianMatrix_smul κ hF hS,
    det_mul, det_mul, det_diagonal, det_factorMatrix, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma siegelChart_zero (τ : Matrix (Fin g) (Fin g) ℂ) : siegelChart τ 0 = τ := by
  simp [siegelChart]

private lemma siegelChart_smul_single (σ : Matrix (Fin g) (Fin g) ℂ) (p : SiegelIndex g)
    (t : ℂ) : siegelChart σ (t • Pi.single p 1) = σ + t • siegelDirection p := by
  simp [siegelChart, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma thetaConstantDeriv_eq {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : Characteristic g M} (p : SiegelIndex g)
    (hd : DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart σ t) c) 0) :
    thetaConstantDeriv M σ c p = fderiv ℂ (fun t => thetaConstant M (siegelChart σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold thetaConstantDeriv
  have hfun : (fun t : ℂ => thetaConstant M (σ + t • siegelDirection p) c) =
      (fun t => thetaConstant M (siegelChart σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ) := by
    funext t
    simp [siegelChart_smul_single]
  have hline : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : SiegelIndex g → ℂ)
  rw [hfun, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)).deriv]

private lemma frameJacobian_eq_det {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart σ t) (f s)) 0) :
    frameJacobian M σ f =
      (chartJacobianMatrix fun s t => thetaConstant M (siegelChart σ t) (f s)).det := by
  unfold frameJacobian
  congr 1
  ext s t
  cases t with
  | none => simp [chartJacobianMatrix, siegelChart_zero]
  | some p => simp [chartJacobianMatrix, thetaConstantDeriv_eq p (hd s)]


private def chartCoord (X : Matrix (Fin g) (Fin g) ℂ) : SiegelIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma siegelDirection_apply (p : SiegelIndex g) (i j : Fin g) :
    siegelDirection p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [siegelDirection, Matrix.single_apply]

private lemma siegelChart_chartCoord (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    siegelChart σ (chartCoord X) = σ + X := by
  ext i j
  simp only [siegelChart, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    siegelDirection_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : SiegelIndex g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : SiegelIndex g, (if p.1.2 = i ∧ p.1.1 = j then chartCoord X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [chartCoord, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : SiegelIndex g =>
      if p.1.2 = i ∧ p.1.1 = i then chartCoord X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [chartCoord]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : SiegelIndex g, (if p.1.1 = i ∧ p.1.2 = j then chartCoord X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [chartCoord, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma differentiableAt_mul_apply {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma differentiableAt_det {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma differentiableAt_inv_apply {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((differentiableAt_det hP).inv h0).mul (differentiableAt_det fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma differentiableAt_affine_apply {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (differentiableAt_mul_apply (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma differentiableAt_siegelChart_apply (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : SiegelIndex g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => siegelChart τ t i j) t₀ := by
  simp only [siegelChart, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma differentiableAt_symplecticAction_apply
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (symplecticDenominator γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => symplecticAction γ (siegelChart τ t) i j) 0 := by
  have hC := differentiableAt_siegelChart_apply τ (0 : SiegelIndex g → ℂ)
  unfold symplecticAction symplecticNumerator symplecticDenominator
  refine differentiableAt_mul_apply (differentiableAt_affine_apply _ _ hC)
    (differentiableAt_inv_apply (differentiableAt_affine_apply _ _ hC) ?_) i j
  simpa [siegelChart_zero, symplecticDenominator] using h0

private def actionCoord (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : SiegelIndex g → ℂ) : SiegelIndex g → ℂ :=
  chartCoord (symplecticAction γ (siegelChart τ t) - symplecticAction γ τ)

private lemma actionCoord_zero (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : actionCoord γ τ 0 = 0 := by
  ext p
  simp [actionCoord, chartCoord, siegelChart_zero]

private lemma differentiableAt_actionCoord (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (symplecticDenominator γ τ).det ≠ 0) :
    DifferentiableAt ℂ (actionCoord γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := differentiableAt_symplecticAction_apply γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [actionCoord, chartCoord, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [actionCoord, chartCoord, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma differentiableAt_thetaConstant_chart (hS : ThetaConstantSmooth) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel σ) (c : Characteristic g M) :
    DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem frameJacobianTransportOf_holds : FrameJacobianTransportOf := by
  intro hAct hTransferStatement₂ hSmooth g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (symplecticAction γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := hTransferStatement₂ g M hM γ hγ
  have hMpos : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have hζ0 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hθ0 : ∀ τ', Siegel τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      thetaConstant M (symplecticAction γ τ') (π c) = s * ζ c * thetaConstant M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [thetaConstant] using h 0 c⟩
  obtain ⟨hden, hγτ, -⟩ := hAct g γ hγ τ hτ
  obtain ⟨ε, hε, hεS, -⟩ := hSmooth g M τ hτ
  set Φ := actionCoord γ τ with hΦdef
  set F : Option (SiegelIndex g) → (SiegelIndex g → ℂ) → ℂ :=
    fun s t => thetaConstant M (siegelChart τ t) (f s) with hFdef
  set G : Option (SiegelIndex g) → (SiegelIndex g → ℂ) → ℂ :=
    fun s u => thetaConstant M (siegelChart (symplecticAction γ τ) u) ((π ∘ f) s) with hGdef
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => differentiableAt_thetaConstant_chart hSmooth hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => differentiableAt_thetaConstant_chart hSmooth hγτ (π (f s))
  have hΦ0 : Φ 0 = 0 := actionCoord_zero γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := differentiableAt_actionCoord γ τ hden.ne_zero
  have hnear : ∀ᶠ t in 𝓝 (0 : SiegelIndex g → ℂ), Siegel (siegelChart τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => hεS t (by simpa using ht)⟩
  have comp_eq_chart : ∀ᶠ t in 𝓝 (0 : SiegelIndex g → ℂ),
      siegelChart (symplecticAction γ τ) (Φ t) = symplecticAction γ (siegelChart τ t) := by
    filter_upwards [hnear] with t ht
    rw [hΦdef, actionCoord, siegelChart_chartCoord _ _
      (((hAct g γ hγ _ ht).2.1.1).sub hγτ.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, thetaConstant M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [hFdef, siegelChart_zero] using hs₀
  have hFnear : ∀ᶠ t in 𝓝 (0 : SiegelIndex g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (SiegelIndex g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with hSdef
  have hGΦ : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [hΦ0]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) hGΦ hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (hζ0 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [hnear, comp_eq_chart, hFnear] with t ht hc hne
    obtain ⟨σ, -, hσ⟩ := hθ0 _ ht
    simp only [hGdef, hSdef, hFdef, hc, Function.comp_apply, hσ] at hne ⊢
    field_simp [hζ0 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, hσ0, hσ⟩ := hθ0 τ hτ
    simp only [hSdef, hGdef, hFdef, hΦ0, siegelChart_zero, Function.comp_apply, hσ] at hF0 ⊢
    simp [hσ0, hζ0 (f s₀), hF0]
  have key := det_chartJacobianMatrix_transport (fun s => ζ (f s)) hΦ0 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [frameJacobian_eq_det _ _ hG] at h
  rw [← frameJacobian_eq_det _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => hζ0 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end AbcNumberFields.ThetaHeights
