import ZilberPink.Siegel.ThetaHeightComparison.SymmetricThetaConstants
import ZilberPink.Siegel.ThetaHeightComparison.Torelli
import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Main
import AbcConjecture.NumberFields.ThetaHeights.BiconeDimension.SiegelBound
import AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Bridge
open AbcNumberFields.ThetaHeights Matrix Complex MvPolynomial

variable {g : ℕ}

theorem red_holds : SiegelReductionExists := by
  intro g
  obtain ⟨c, hc, h⟩ := siegelReduction_proved g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (symplecticActionSiegel_holds g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem coneImage : ThetaConeImage :=
  thetaConeImage (thetaConeTrdegBound_holds symplecticActionSiegel_holds siegelReduction_proved)

theorem chart_coords (τ : Pt g) {Δ : Pt g} (hΔ : Δ.IsSymm) (s : ℂ) :
    siegelChart τ (s • siegelCoords Δ) = τ + s • Δ := by
  have := siegelMatrix_siegelCoords hΔ
  rw [siegelMatrix] at this
  rw [siegelChart]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem chart_diff (M : ℕ) {τ : Pt g} (hτ : Siegel τ) (c : Characteristic g M) :
    DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := thetaConstantSmooth_holds g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem base_hol (i : LevelCharacteristic g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => thetaNull₂ M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ siegel g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => siegelCoords (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [siegelCoords, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [siegelCoords, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart (Matrix.of τ₀) t) (ch i))
      (siegelCoords (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : siegelCoords (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [siegelCoords]
    rw [this]; exact chart_diff M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ siegel g}, thetaNull₂ M (Matrix.of τ) i = om i *
      thetaConstant M (siegelChart (Matrix.of τ₀) (siegelCoords (Matrix.of τ - Matrix.of τ₀))) (ch i) := by
    intro τ hτ
    have := chart_coords (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, nul_eq_om_mul_thetaConstant]
  exact ((h2.comp τ₀ h1).const_mul (om i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem base_mono (h2 : 2 ∣ M) (γ : Sp g) : ∃ (π : LevelCharacteristic g M ≃ LevelCharacteristic g M) (ζ : LevelCharacteristic g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ QuarterTransversals g M, T.map π.toEmbedding ∈ QuarterTransversals g M) ∧ ∀ τ ∈ siegel g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, thetaNull₂ M (act γ.1 τ) (π i) = s * ζ i * thetaNull₂ M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := thetaConstantModularRoots_holds symplecticActionSiegel_holds g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(ch.trans σ.symm).trans ch.symm, fun i => om (ch.symm (σ.symm (ch i))) * ζ (σ.symm (ch i)) / om i,
    fun i => by rw [div_pow, mul_pow, om_pow_eq_one, om_pow_eq_one, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (Characteristic g M) | IsQuarterTransversal M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((isQT_iff_isQuarterTransversal_map T).1 (mem_quarterTransversals.1 hT'))
    have e' : T.map ((ch.trans σ.symm).trans ch.symm).toEmbedding = T'.map ch.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (ch c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact mem_quarterTransversals.2 (isQT_map_symm_of_isQuarterTransversal T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (ch i))
      rw [σ.apply_symm_apply] at this
      have ho := om_ne_zero i
      rw [nul_eq_om_mul_thetaConstant, nul_eq_om_mul_thetaConstant]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show act γ.1 τ = symplecticAction γ.1 τ from rfl, this]
      field_simp

theorem base_chi (h4 : 4 ∣ M) (τ : Pt g) (hτ : τ ∈ siegel g) : ∃ T ∈ QuarterTransversals g M, ∏ i ∈ T, thetaNull₂ M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := thetaChiNonvanishing g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, mem_quarterTransversals.2 (isQT_map_symm_of_isQuarterTransversal T hT).1, ?_⟩
  rw [prod_eq, (isQT_map_symm_of_isQuarterTransversal T hT).2, toCh_thetaNull_eq_thetaConstant]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => om_ne_zero i) h

theorem eq_zero_of_deriv_nul_eq_mul (hJ : ∀ τ : Pt g, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0) (τ : Pt g)
    (hτ : τ ∈ siegel g) (Δ : Pt g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => thetaNull₂ M (τ + t • Δ) i) 0 = s * thetaNull₂ M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := hJ τ hτ
  have key : ∀ c : Characteristic g M, thetaConstant M τ c * -s +
      ∑ p, thetaConstantDeriv M τ c p * (2 * Real.pi * I * siegelCoords Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := ch.surjective c
    have h1 := h i
    simp only [nul_eq_om_mul_thetaConstant, deriv_const_mul_field', ← chart_coords τ hΔ] at h1
    rw [deriv_line (chart_diff M hτ (ch i))] at h1
    have h2 : ∀ p, thetaConstantDeriv M τ (ch i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) (ch i)) 0 (Pi.single p 1) := by
      intro p
      rw [thetaConstantDeriv, div_mul_cancel₀ _ two_pi_I_ne_zero, ← deriv_line (chart_diff M hτ (ch i))]
      have : ∀ t : ℂ, siegelChart τ (t • (Pi.single p 1 : SiegelIndex g → ℂ)) = τ + t • siegelDirection p := by
        intro t
        simp [siegelChart, Pi.single_apply]
      simp only [this]
    have h3 : siegelCoords Δ = ∑ p, siegelCoords Δ p • (Pi.single p 1 : SiegelIndex g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (om_ne_zero i) ?_
    rw [mul_add, show ∑ p, thetaConstantDeriv M τ (ch i) p * (2 * Real.pi * I * siegelCoords Δ p) =
      ∑ p, siegelCoords Δ p * (thetaConstantDeriv M τ (ch i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (SiegelIndex g) => o.elim (-s) fun p => 2 * Real.pi * I * siegelCoords Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : siegelCoords Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hv (some p))).resolve_left two_pi_I_ne_zero
  rw [← siegelMatrix_siegelCoords hΔ, h0]
  simp [siegelMatrix]

omit [NeZero M] in
theorem par_of_stab {γ : Sp g} (h : γ ∈ stab g M) : ∀ τ ∈ siegel g, Par (thetaNull₂ M τ) (thetaNull₂ M (act γ.1 τ)) := by
  have hS := siegelActionSiegel_holds g
  have hM := siegelActionMul_holds g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show act (1 : Sp g).1 τ = τ from siegelActionOne_holds g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (act δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show act (γ * δ).1 τ = act γ.1 (act δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (act γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show act (γ * γ⁻¹).1 τ = act γ.1 (act γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show act (1 : Sp g).1 τ = τ from siegelActionOne_holds g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem theta_base_quarter_holds : QuarterTransversalBase := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := chiDecayReduced_holds g c hc
  obtain ⟨M₂, p₂, h₂⟩ := coneImage g
  obtain ⟨M₃, p₃, h₃⟩ := nullMapCongruentTwo g
  obtain ⟨M₄, p₄, h₄⟩ := thetaFunctionCongruenceTransformation_holds g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := frameJacobianNonvanishing g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have d4 : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ d4
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨d4, base_hol, fun T hT => card_eq_four_pow_of_isQT (mem_quarterTransversals.1 hT), base_mono d2, base_chi d4, ?_, ?_, ?_, ?_,
    eq_zero_of_deriv_nul_eq_mul h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, r3, r4⟩ => ?_⟩
    obtain ⟨⟨c', k1⟩, k2, k3⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), r3, r4⟩
    refine ⟨⟨ch.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [nul_eq_om_mul_thetaConstant, norm_mul, norm_characteristic_phase, one_mul, Equiv.apply_symm_apply]
    · rw [nul_eq_om_mul_thetaConstant, norm_mul, norm_characteristic_phase, one_mul]; exact k2 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_characteristic_phase i, one_mul, toCh_thetaNull_eq_thetaConstant]
      exact k3 _ ((isQT_iff_isQuarterTransversal_map T).1 (mem_quarterTransversals.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toCharacteristicCoords x) (fun P hPm => by
        show eval (toCharacteristicCoords x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, eQ⟩ := Match.isForm_comp (homogeneousComponent_isHomogeneous k P) (toCharacteristicCoords (g := g) (M := M))
        refine (eQ x).trans (hP k Q hQ fun τ hτ => (eQ _).symm.trans ?_)
        show eval (toCharacteristicCoords (thetaNull₂ M τ)) _ = 0
        rw [toCh_thetaNull_eq_thetaConstant]
        exact eval_component P _ (fun s => hPm _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (isQT_iff_isQuarterTransversal_map T).1 (mem_quarterTransversals.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • thetaNull₂ M τ := toCh_injective (by rw [map_smul, toCh_thetaNull_eq_thetaConstant]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_eq_four_pow_of_isQT (mem_quarterTransversals.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, eκ⟩ := (par_iff τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, eκ⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (par_iff _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h0', e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h0' 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := nullClassNonzeroTwoOf_holds TorusJoin.thetaVectorNonzeroEven g M τ c hM d2 hτ
    have k1 := e1 0 c'
    have k2 := e2 0 c
    rw [mulVec_zero] at k1 k2
    have k3 : κ * thetaConstant M τ c' = h 0 * ε c' * thetaConstant M τ c' := by
      rw [← e] at k1
      exact (congrFun eκ c').symm.trans k1
    have k4 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn k3, mul_div_cancel_left₀ _ (h0 0)]
    rw [k4] at k2
    exact k2
  · intro γ hγ
    obtain ⟨τ, hτ, hfree⟩ := siegelGenericFree_holds g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (act γ.1 τ) hτ (siegelActionSiegel_holds g _ _ γ.2 hτ).2
      ((par_iff _ _).1 (par_of_stab hγ τ hτ))
    let d : Sp g := ⟨δ, hδ⟩
    have hM' := siegelActionMul_holds g
    have hfix : siegelAction (d⁻¹ * γ).1 τ = τ := by
      rw [show siegelAction (d⁻¹ * γ).1 τ = siegelAction d⁻¹.1 (act γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegelAction (d⁻¹ * d).1 τ = siegelAction d⁻¹.1 (siegelAction δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact siegelActionOne_holds g τ
    have hγe : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hfree _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hγe, h1, mul_one]; exact hcg
    · right; rw [hγe, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem base_holds : ThetaBaseExists := thetaBaseExists_of_quarterTransversalBase theta_base_quarter_holds

theorem quarter_transversal_good_level (hA : A1) : QuarterTransversalLevel := quarterTransversalLevel_of_base_of_reduction theta_base_quarter_holds red_holds hA

end SiegelZilberPink.Bridge
