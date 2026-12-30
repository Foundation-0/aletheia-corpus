module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SymplecticGroup.SymmetricSubstitution

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem eventually_posDef {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, hYpos⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using hYpos hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem isHermitian_map_im_add_transpose (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem siegel_mem_siegelDomain {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel τ) :
    τ ∈ siegelDomain g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem isOpen_siegelDomain_pi : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ siegelDomain g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact eventually_posDef hc.continuousAt (fun y => isHermitian_map_im_add_transpose _) hx

private theorem eventually_siegel_line {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, Siegel (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [eventually_posDef hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem symplectic_block_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have k1 := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have k2 := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have k3 := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have k4 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at k1 k2 k3 k4
  refine ⟨add_neg_eq_zero.1 k1, ?_, ?_, add_neg_eq_zero.1 k4⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact k2
  · rw [sub_eq_add_neg]
    exact k3

private theorem symplecticAction_sub {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (symplecticDenominator γ τ).det) (hQ' : IsUnit (symplecticDenominator γ τ').det)
    (hs : (symplecticAction γ τ').IsSymm) :
    symplecticAction γ τ' - symplecticAction γ τ =
      ((symplecticDenominator γ τ')⁻¹)ᵀ * (τ' - τ) * (symplecticDenominator γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_block_relations hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hQd : symplecticDenominator γ τ = C * τ + D := rfl
  have hQd' : symplecticDenominator γ τ' = C * τ' + D := rfl
  have hNd : symplecticNumerator γ τ = A * τ + B := rfl
  have hNd' : symplecticNumerator γ τ' = A * τ' + B := rfl
  unfold symplecticAction at hs ⊢
  set Q := symplecticDenominator γ τ
  set Q' := symplecticDenominator γ τ'
  set N := symplecticNumerator γ τ
  set N' := symplecticNumerator γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have hQQ : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, hQQ, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, hQd, hQd', hNd', hNd, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have r3 : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, r3, h4, sub_self]
    simp [sub_eq_add_neg]
  have hQ'T : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ hQ'T,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem hasDerivAt_symplecticAction_line {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (symplecticDenominator γ τ).det)
    (hev : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (symplecticDenominator γ (τ + t • X)).det ∧
      (symplecticAction γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (symplecticAction γ (τ + t • X)))
      (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹))
      0 := by
  set Q := symplecticDenominator γ τ
  have hslope : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (symplecticAction γ (τ + t • X))) 0 t =
        Matrix.of.symm (((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
      with t ht ht0
    have hsub := symplecticAction_sub hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (symplecticAction γ (τ + t • X) - symplecticAction γ τ) =
      ((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 ht0)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (hslope.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => symplecticDenominator γ (τ + t • X) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (symplecticDenominator γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => symplecticDenominator γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def thetaOfEntries (M : ℕ) (c : Characteristic g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  thetaConstant M (Matrix.of x) c

private theorem thetaConstant_differentiableAt (hReg : ThetaMomentRegular)
    (hDer : ThetaDerivMoment) {M : ℕ} (c : Characteristic g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : DifferentiableAt ℂ (thetaOfEntries M c) (Matrix.of.symm τ) := by
  have hfun : thetaOfEntries M c = fun x => weightedThetaSeries M 1 (Matrix.of x) c :=
    funext fun x => (hDer g M _ c).1
  rw [hfun]
  exact ((hReg g M 1 c).2.2.1).differentiableAt
    (isOpen_siegelDomain_pi.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ siegelDomain g from
      siegel_mem_siegelDomain hτ))

private theorem hasDerivAt_line {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem thetaConstantDeriv_eq (hReg : ThetaMomentRegular) (hDer : ThetaDerivMoment)
    {M : ℕ} (c : Characteristic g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (p : SiegelIndex g) :
    thetaConstantDeriv M τ c p = fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm τ)
        (Matrix.of.symm (siegelDirection p)) / (2 * Real.pi * I) := by
  unfold thetaConstantDeriv
  congr 1
  exact (hasDerivAt_line (thetaConstant_differentiableAt hReg hDer c hτ) _).deriv


private theorem deriv_relation (hReg : ThetaMomentRegular) (hDer : ThetaDerivMoment)
    (hAct : SymplecticActionSiegel) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : Characteristic g M ≃ Characteristic g M} {ζ : Characteristic g M → ℂ}
    (hmod : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hX : X.IsSymm)
    (c c₀ : Characteristic g M) :
    fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm (symplecticAction γ τ))
          (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)) *
        (ζ c₀ * thetaConstant M τ (σ c₀)) +
      thetaConstant M (symplecticAction γ τ) c *
        (ζ c₀ * fderiv ℂ (thetaOfEntries M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (thetaOfEntries M c₀) (Matrix.of.symm (symplecticAction γ τ))
          (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)) *
        (ζ c * thetaConstant M τ (σ c)) +
      thetaConstant M (symplecticAction γ τ) c₀ *
        (ζ c * fderiv ℂ (thetaOfEntries M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have hev := eventually_siegel_line hτ hX
  have hcur := hasDerivAt_symplecticAction_line hγ hX hτ.1 (hAct g γ hγ τ hτ).1
    (hev.mono fun t ht => ⟨(hAct g γ hγ _ ht).1, (hAct g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => thetaOfEntries M c (Matrix.of.symm (symplecticAction γ (τ + t • X))))
      (fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm (symplecticAction γ τ))
        (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)))
      0 := by
    intro c
    have hd := thetaConstant_differentiableAt hReg hDer c (hAct g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (thetaOfEntries M c)
        (fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm (symplecticAction γ τ)))
        (Matrix.of.symm (symplecticAction γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) hcur
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => thetaOfEntries M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => hasDerivAt_line (thetaConstant_differentiableAt hReg hDer c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => thetaOfEntries M c (Matrix.of.symm (symplecticAction γ (τ + t • X))) *
        (ζ c₀ * thetaOfEntries M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => thetaOfEntries M c₀ (Matrix.of.symm (symplecticAction γ (τ + t • X))) *
        (ζ c * thetaOfEntries M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [hev] with t ht
    obtain ⟨h', -, hθ'⟩ := hmod _ ht
    change thetaConstant M (symplecticAction γ (τ + t • X)) c *
        (ζ c₀ * thetaConstant M (τ + t • X) (σ c₀)) =
      thetaConstant M (symplecticAction γ (τ + t • X)) c₀ *
        (ζ c * thetaConstant M (τ + t • X) (σ c))
    rw [hθ', hθ']
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [thetaOfEntries] using this

private theorem frameJacobian_transform (hReg : ThetaMomentRegular) (hDer : ThetaDerivMoment)
    (hAct : SymplecticActionSiegel) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : Characteristic g M ≃ Characteristic g M} {ζ : Characteristic g M → ℂ}
    (hζ0 : ∀ c, ζ c ≠ 0)
    (hmod : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {c₁ : Characteristic g M}
    (hc₁ : thetaConstant M τ c₁ ≠ 0) {h : ℂ} (hh2 : h ^ 2 = (symplecticDenominator γ τ).det)
    (hθ : ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    (f : Frame g M) :
    frameJacobian M (symplecticAction γ τ) f =
      h ^ frameDegree g * (∏ s, ζ (f s)) * frameJacobian M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (symplecticDenominator γ τ).det := (hAct g γ hγ τ hτ).1
  have hγτ : Siegel (symplecticAction γ τ) := (hAct g γ hγ τ hτ).2.1
  have hσc₀ : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * thetaConstant M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (hζ0 _) (by rwa [hσc₀])
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = symplecticDenominator γ τ := ⟨_, rfl⟩
  rw [← hQdef] at hQ hh2
  let a : SiegelIndex g → ℂ := fun p =>
    (fderiv ℂ (thetaOfEntries M (σ.symm c₁)) (Matrix.of.symm (symplecticAction γ τ))
        (Matrix.of.symm (siegelDirection p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (thetaOfEntries M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * siegelDirection p * Q))) /
      (ζ (σ.symm c₁) * thetaConstant M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (thetaOfEntries M c) (Matrix.of.symm (symplecticAction γ τ))
      (Matrix.of.symm (siegelDirection p)) =
      ζ c * (h * ∑ q, siegelSubst Q q p *
          fderiv ℂ (thetaOfEntries M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (siegelDirection q)) +
        thetaConstant M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * siegelDirection p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (siegelDirection_isSymm p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * siegelDirection p * Q) * Q⁻¹ = siegelDirection p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * siegelDirection p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * siegelDirection p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = siegelDirection p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := deriv_relation hReg hDer hAct hγ hmod hτ hXs c (σ.symm c₁)
    rw [← hQdef, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * siegelDirection p * Q) =
        ∑ q, siegelSubst Q q p • Matrix.of.symm (siegelDirection q) := by
      conv_lhs => rw [← sum_siegelCoord_smul hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (thetaOfEntries M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * siegelDirection p * Q)) = ∑ q, siegelSubst Q q p *
          fderiv ℂ (thetaOfEntries M c') (Matrix.of.symm τ) (Matrix.of.symm (siegelDirection q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := hζ0 _
    have ht : thetaConstant M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [hσc₀]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ :=
    Matrix.of fun s t => t.elim (thetaConstant M τ (σ (f s)))
      fun q => thetaConstantDeriv M τ (σ (f s)) q
  let T : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * siegelSubst Q q p
  have hJ : (Matrix.of fun s t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M (symplecticAction γ τ) (f s))
        fun p => thetaConstantDeriv M (symplecticAction γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, thetaConstantDeriv_eq hReg hDer _ hγτ,
        thetaConstantDeriv_eq hReg hDer _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (thetaOfEntries M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (siegelDirection i)) / (2 * Real.pi * I) * (h * siegelSubst Q i p) =
          h * (∑ q, siegelSubst Q q p * fderiv ℂ (thetaOfEntries M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (siegelDirection q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (SiegelIndex g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (SiegelIndex g)) T]
    have hblk : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (SiegelIndex g))
        (Equiv.optionEquivSumPUnit.{0, 0} (SiegelIndex g)) T =
        Matrix.fromBlocks (h • siegelSubst Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, det_siegelSubst]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M (symplecticAction γ τ) (f s))
        fun p => thetaConstantDeriv M (symplecticAction γ τ) (f s) p).det = _ * _ * W.det
  rw [hJ, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← hh2, card_siegelIndex,
    frameDegree]
  ring

theorem jacobianModularRootsOf_holds : JacobianModularRootsOf := by
  intro hTCM hReg hDer hAct hNZ g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, hmod⟩ := hTCM g M h2 hM γ hγ
  have hζ0 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, hh2, hθ⟩ := hmod τ hτ
  obtain ⟨c₁, hc₁⟩ := hNZ g M h2 hM τ hτ
  exact ⟨h, hh2, hθ, frameJacobian_transform hReg hDer hAct hγ hζ0 hmod hτ hc₁ hh2 hθ⟩

end AbcNumberFields.ThetaHeights
