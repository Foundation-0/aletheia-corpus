module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.LocalParameters
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ThetaFunctionTransformation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private lemma exists_congruence_representatives {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, CongruentOne L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with hred
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have hpick : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have hzero : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hpick, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun hzero i) j
    simp only [hred, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma siegel_of_isReducedPoint {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : IsReducedPoint c τ) : Siegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma isCompact_reducedBounded {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsReducedPoint c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have hent : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hcl : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsReducedPoint c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [IsReducedPoint, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (hent i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (hent i j)).abs)
        ((Complex.continuous_im.comp (hent i i)).min (Complex.continuous_im.comp (hent j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (hent i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (hent i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (hent i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset hcl ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, htr⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (htr.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have him : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) him)


private lemma continuousOn_symplecticAction {g : ℕ} (hA : SymplecticActionSiegel)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (symplecticAction γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro τ hτ
  have hdet : IsUnit (symplecticDenominator γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (symplecticNumerator γ) := by
    unfold symplecticNumerator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (symplecticDenominator γ) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (symplecticDenominator γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (symplecticDenominator γ τ).det := by
      have := NormedRing.inverse_continuousAt hdet.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (symplecticAction γ) τ := by
    unfold symplecticAction
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma exists_lower_bound_of_isCompact {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (hne : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (hne x₀ hx₀), fun x hx => hmin hx⟩

private lemma eval_chiProduct {g M : ℕ} (x : Characteristic g M → ℂ)
    (T : Finset (Characteristic g M)) : eval x (chiProduct T) = ∏ c ∈ T, x c := by
  simp [chiProduct]

private lemma trace_bounded_near {g M : ℕ} (hA : SymplecticActionSiegel)
    (hTr : ThetaFunctionTransformation) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : Characteristic g M → ℂ} {T : Finset (Characteristic g M)}
    (hT : IsQuarterTransversal M T) (hv : eval v (chiProduct T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), Siegel τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → IsReducedPoint c (symplecticAction γ τ') →
      s • thetaVector M τ' ∈ O → ∑ i, ((symplecticAction γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [eval_chiProduct] at hv
  have hχpos : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 hv
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with hηdef
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ hred hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have hmain : η * ‖thetaVector M τ'‖ ^ n < ∏ c ∈ T, ‖thetaVector M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖thetaVector M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖thetaVector M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖thetaVector M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖thetaVector M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, hπT, hform⟩ := hTr g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := hform τ' hτ'
    have hθ0 : ∀ c, thetaVector M (symplecticAction γ τ') (π c) =
        s₀ * ζ c * thetaVector M τ' c := by
      intro c
      have := hθ 0 c
      simpa [thetaVector, thetaConstant, mulVec_zero] using this
    have hζn : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖thetaVector M (symplecticAction γ τ') (π c)‖ =
        ‖s₀‖ * ‖thetaVector M τ' c‖ := by
      intro c; rw [hθ0, norm_mul, norm_mul, hζn, mul_one]
    have hsig := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, hχle⟩ := hdec _ hsig hred
    have hχ' := hχle _ (hπT T hT)
    rw [eval_chiProduct, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have hδle : δ ≤ ‖s₀‖ * ‖thetaVector M τ'‖ := by
      have h1 : ‖thetaConstant M (symplecticAction γ τ') c'‖ =
          ‖s₀‖ * ‖thetaVector M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have hδn : δ ^ n ≤ (‖s₀‖ * ‖thetaVector M τ'‖) ^ n := pow_le_pow_left₀ hδ.le hδle n
    have hs₀n : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((symplecticAction γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖thetaVector M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hδn hη.le
        _ = ‖s₀‖ ^ n * (η * ‖thetaVector M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖thetaVector M τ' c‖ := mul_lt_mul_of_pos_left hmain hs₀n
        _ ≤ _ := hχ'
    have hCpos : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((symplecticAction γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((symplecticAction γ τ') i i).im)) := by
      rw [div_lt_iff₀ hCpos]; linarith
    have hlog := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def liftCharacteristic {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : Characteristic g M) :
    Characteristic g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma thetaFunction_liftCharacteristic {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : Characteristic g M) :
    thetaFunction (M * K) τ z (liftCharacteristic K hK c) = thetaFunction M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [thetaFunction, liftCharacteristic, key]

private lemma sameClass_liftCharacteristic {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : Characteristic g M) :
    SameClass (M * K) M (liftCharacteristic K hK c) (liftCharacteristic K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [liftCharacteristic]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma theta_scalar_of_congruent {g M : ℕ}
    (hCong : ThetaFunctionCongruenceTransformation) (hA : SymplecticActionSiegel)
    (hNZ : ThetaVectorNonzeroEven) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, CongruentOne L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          thetaFunctionVector M (symplecticAction δ τ) (A *ᵥ z) =
            μ • thetaFunctionVector M τ z := by
  have hM2' : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := hCong g M hM2'
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, hεc, hετ⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := hετ τ hτ
  let c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have hvec : thetaFunctionVector M (symplecticAction δ τ) (A *ᵥ z) =
      (h z * ε (liftCharacteristic K hK c₀)) • thetaFunctionVector M τ z := by
    funext c
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
    rw [← thetaFunction_liftCharacteristic hK, ← thetaFunction_liftCharacteristic hK τ z c,
      hεc (liftCharacteristic K hK c₀) (liftCharacteristic K hK c)
        (sameClass_liftCharacteristic hM hK c₀ c)]
    exact hθ z (liftCharacteristic K hK c)
  refine ⟨h z * ε (liftCharacteristic K hK c₀), fun h0 => ?_, hvec⟩
  apply hNZ g M (symplecticAction δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [hvec, h0, zero_smul]

private lemma exists_real_coords {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with hYdef
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with hadef
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [hadef, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [hYdef, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma theta_period_box {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ thetaFunctionVector M τ z =
        μ • thetaFunctionVector M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := exists_real_coords hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hbox : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + latticePoint τ P Q := by
    rw [hz]
    funext i
    simp only [hw, latticePoint, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => hbox _, fun j => hbox _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
  rw [hzw, thetaQuasiPeriodic_holds g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma norm_scalar_le {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma norm_first_le {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • thetaVector M τ‖ ≤ ‖biconeScaled M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (biconeScaled M τ z s r) (Sum.inl c)

private lemma norm_second_le {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • thetaFunctionVector M τ z‖ ≤ ‖biconeScaled M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (biconeScaled M τ z s r) (Sum.inr c)

theorem biconeParametersBounded_of (hCont : BiconeScaledContinuousOn)
    (hCong : ThetaFunctionCongruenceTransformation) (hNZ : ThetaVectorNonzeroEven) :
    BiconeParametersBounded := by
  have hA : SymplecticActionSiegel := symplecticActionSiegel_holds
  have hRed : SiegelReduction := siegelReduction_of_stages symplecticActionSiegel_holds
    minkowskiReduction_holds imagDetMaximum_holds siegelReductionOf_holds
  intro g
  obtain ⟨c, hc, hred⟩ := hRed g
  obtain ⟨M₁, hM₁⟩ := chiDecayReduced_holds g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdiv τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdiv
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hMge : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdiv
    omega
  obtain ⟨C, δ, hδ, hdec⟩ := hM₁ M hMge
  obtain ⟨T, hT, hχ⟩ := thetaChiNonvanishing g M hM h4 τ hτ
  obtain ⟨B, O₁, hO₁, hB⟩ :=
    trace_bounded_near hA thetaFunctionTransformation_holds h2 hM hδ hdec hT hχ
  obtain ⟨L, hL, hscal⟩ := theta_scalar_of_congruent (g := g) hCong hA hNZ hM h2
  obtain ⟨R, hRsp, hRrep⟩ := exists_congruence_representatives (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ IsReducedPoint c σ ∧
    ∑ i, (σ i i).im ≤ B} with hS₀def
  have hS₀ : IsCompact S₀ := isCompact_reducedBounded hc B
  have hS₀sg : ∀ σ ∈ S₀, Siegel σ := fun σ hσ => siegel_of_isReducedPoint hc hσ.1 hσ.2.1
  set Kτ := ⋃ ρ ∈ R, symplecticAction ρ '' S₀ with hKτdef
  have hKτ : IsCompact Kτ := R.isCompact_biUnion fun ρ hρ =>
    hS₀.image_of_continuousOn ((continuousOn_symplecticAction hA (hRsp ρ hρ)).mono hS₀sg)
  have hKτsg : ∀ σ ∈ Kτ, Siegel σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, hσ₀, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (hRsp ρ hρ) σ₀ (hS₀sg σ₀ hσ₀)).2.1
  set Kw : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (Kτ ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with hKwdef
  have hKw : IsCompact Kw := by
    refine (hKτ.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hKwsg : Kw ⊆ {p | Siegel p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact hKτsg _ hq
  have hval : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      biconeScaled M p.1 p.2 1 1) {p | Siegel p.1} :=
    (hCont g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ), (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      thetaVector M p.1) Kw :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (hval.mono hKwsg)).congr fun p _ => by funext c; simp [biconeScaled]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      thetaFunctionVector M p.1 p.2) Kw :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (hval.mono hKwsg)).congr fun p _ => by funext c; simp [biconeScaled, thetaFunctionVector]
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_lower_bound_of_isCompact hKw hF₁ fun p hp =>
    hNZ g M p.1 0 hM h2 (hKwsg hp)
  obtain ⟨m₂, hm₂, hm₂le⟩ := exists_lower_bound_of_isCompact hKw hF₂ fun p hp =>
    hNZ g M p.1 p.2 hM h2 (hKwsg hp)
  set p₀ := biconeValue M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (Kw ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (hKw.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact hKwsg hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      hO₁
  · intro τ' z s r hτ' hx
    have h1 : s • thetaVector M τ' ∈ O₁ := hx.1
    have hxn : ‖biconeScaled M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, hγ₀, hγ₀red⟩ := hred τ' hτ'
    have hBτ := hB τ' s γ₀ hτ' hγ₀ hγ₀red h1
    have hσS₀ : symplecticAction γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ hγ₀ τ' hτ').2.1.1, hγ₀red, hBτ⟩
    obtain ⟨ρ, hρR, hcong⟩ := hRrep γ₀ hγ₀
    have hδsp : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (hRsp ρ hρR) hγ₀
    have hact : symplecticAction (ρ * γ₀) τ' = symplecticAction ρ (symplecticAction γ₀ τ') :=
      (hA g γ₀ hγ₀ τ' hτ').2.2 ρ (hRsp ρ hρR)
    have hτ''K : symplecticAction (ρ * γ₀) τ' ∈ Kτ := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, hρR, _, hσS₀, rfl⟩
    obtain ⟨A, hAz⟩ := hscal (ρ * γ₀) hδsp hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, hθ0⟩ := hAz 0
    obtain ⟨μ₁, hμ₁, hθz⟩ := hAz z
    rw [mulVec_zero] at hθ0
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, hbox⟩ := theta_period_box hM (hKτsg _ hτ''K) (A *ᵥ z)
    set τ'' := symplecticAction (ρ * γ₀) τ' with hτ''
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ Kw := ⟨(τ'', a, b), ⟨hτ''K, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : biconeScaled M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = biconeScaled M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun hθ0 c
        simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul] at e
        simp only [biconeScaled, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaVector,
          thetaConstant, e]
        field_simp
      · have e := congrFun hθz c
        have e' := congrFun hbox c
        simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [biconeScaled, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine norm_scalar_le hm₁ (hm₁le _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact norm_first_le τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine norm_scalar_le hm₂ (hm₂le _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact norm_second_le τ'' w _ _

end AbcNumberFields.ThetaHeights
