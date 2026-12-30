module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ChartCovers

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Filter Topology

variable {g : ℕ}

private def chartCoords (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : SiegelIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma continuous_chartCoords (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (chartCoords τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [chartCoords, h, ↓reduceIte]
    fun_prop
  · simp only [chartCoords, h, ↓reduceIte]
    fun_prop

private lemma chartCoords_self (τ₀ : Matrix (Fin g) (Fin g) ℂ) : chartCoords τ₀ τ₀ = 0 := by
  funext p
  simp [chartCoords]

private lemma siegelChart_chartCoords {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : siegelChart τ₀ (chartCoords τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with hDdef
  suffices hs : ∑ p, chartCoords τ₀ τ p • siegelDirection p = D by
    rw [siegelChart, hs, hDdef, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, siegelDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [chartCoords, hij.ne, hij.ne', hDdef]
    · rintro ⟨⟨a, b⟩, hab⟩ - hne
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hne
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [chartCoords, hDdef]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hne
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hne
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [chartCoords, hij.ne, hij.ne', hDdef]
      simpa [hDdef, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - hne
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) hne
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma fderiv_right_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma zJacobian_continuousOn (hsmooth : ThetaFunctionSmooth) (g M : ℕ)
    (I : Option (Fin g) → Characteristic g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => zJacobian M p.1 p.2 I)
      {p | Siegel p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : Siegel τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((SiegelIndex g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with hUdef
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (SiegelIndex g → ℂ) × (Fin g → ℂ) :=
    fun q => (chartCoords τ₀ q.1, q.2) with hΦdef
  have hΦ : Continuous Φ := (continuous_chartCoords τ₀).comp continuous_fst |>.prodMk continuous_snd
  have hΦ₀ : Φ (τ₀, z₀) ∈ U := by
    simp [hΦdef, hUdef, chartCoords_self, hε]
  have hUnhds : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds hΦ₀
  set F : Characteristic g M → (SiegelIndex g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => thetaFunction M (siegelChart τ₀ p.1) p.2 c with hFdef
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (SiegelIndex g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with hGdef
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (SiegelIndex g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt hUnhds).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUnhds).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel p.1}] (τ₀, z₀),
      zJacobian M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds hUnhds)] with q hq hqU
    obtain ⟨τ, z⟩ := q
    have hτ : Siegel τ := hq
    have comp_eq_chart : siegelChart τ₀ (chartCoords τ₀ τ) = τ := siegelChart_chartCoords h₀.1 hτ.1
    simp only [hGdef, zJacobian]
    congr 1
    ext s t
    cases t with
    | none => simp [hFdef, hΦdef, comp_eq_chart]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hqU)
      have := fderiv_right_eq hd
      simp only [Matrix.of_apply, Option.elim_some, hΦdef]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [hFdef, comp_eq_chart]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def parameterWronskian (M : ℕ) (I : Option (Fin g) → Characteristic g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (zJacobian M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma biconeWronskian_eq {M : ℕ} (I : Option (Fin g) → Characteristic g M)
    (hsv : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      biconeScaled M τ₁ z₁ s₁ t₁ = biconeScaled M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * zJacobian M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * zJacobian M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : Siegel p.1) :
    biconeWronskian M I (biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2) = parameterWronskian M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p'.1 ∧ biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        biconeScaled M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [biconeWronskian, dite_eq_left_of_eq_true (eq_true h), parameterWronskian, ← mul_div_assoc,
    ← mul_div_assoc, hsv _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma continuousOn_parameterWronskian (hsmooth : ThetaFunctionSmooth) {M : ℕ}
    (I : Option (Fin g) → Characteristic g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      parameterWronskian M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | Siegel (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | Siegel (Matrix.of w.1)} {p | Siegel p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      zJacobian M (Matrix.of w.1) w.2.1 I) {w | Siegel (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => zJacobian M p.1 p.2 I)
      (zJacobian_continuousOn hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold parameterWronskian
  exact h2.continuousOn.mul (h1.div_const _)

private def rescale {M : ℕ} (a c : ℂ) (y : Characteristic g M ⊕ Characteristic g M → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma continuous_rescale {M : ℕ} (a c : ℂ) :
    Continuous (rescale (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [rescale, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [rescale, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma rescale_biconeScaled {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    rescale a c (biconeScaled M τ z s t) = biconeScaled M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [rescale, biconeScaled, mul_assoc]

private lemma biconeScaled_one_one {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    biconeScaled M τ z 1 1 = biconeValue M τ z := by
  funext k
  cases k <;> simp [biconeScaled, biconeValue, thetaVector]

private lemma scalar_ne_zero {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
      MvPolynomial.eval (fun c => biconeScaled M τ z s r (Sum.inl c)) (chiProduct T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, hne⟩ := h
  have hzero : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn hzero
  apply hne
  simp only [chiProduct, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [biconeScaled])

public theorem wronskianContinuousOnBicone_holds (hsv : WronskianSingleValued)
    (hsmooth : ThetaFunctionSmooth) (himage : ThetaBiconeImage)
    (hnear : BiconeParametersNear) : WronskianContinuousOnBicone := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hsv g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, hM₃, h₃⟩ := hnear g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have hsvM := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have himM := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have hnearM := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, hxeq⟩ := himM x hx.1 hx.2.1 hx.2.2
  have hx' : x = biconeScaled M τ z s r := hxeq
  have hs : s ≠ 0 := scalar_ne_zero (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [biconeScaled, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, thetaFunction M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_parameterWronskian hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with hεdef
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have hsε : ‖s‖ * ε < δ := by
    rw [hεdef, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [hεdef, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, hOp⟩ := hnearM τ z hτ hθ ε hε
  have hRx : rescale s⁻¹ r⁻¹ x = biconeValue M τ z := by
    rw [hx', rescale_biconeScaled, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, biconeScaled_one_one]
  have hpre : rescale s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (continuous_rescale s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [hRx])
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', hδ', fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, hyeq⟩ := himM y hy.1 hy.2.1 hy.2.2
  have hy' : y = biconeScaled M τ' z' s₁ r₁ := hyeq
  have hyO : rescale s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', rescale_biconeScaled] at hyO
  obtain ⟨τ'', z'', s', r', hτ'', heq, hτc, hzc, hsc, hrc⟩ := hOp τ' z' _ _ hτ' hyO
  have hy'' : y = biconeScaled M τ'' z'' (s * s') (r * r') := by
    rw [← rescale_biconeScaled, heq, rescale_biconeScaled, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [hy'', hx', biconeWronskian_eq I hsvM (τ'', z'', s * s', r * r') hτ'',
    biconeWronskian_eq I hsvM (τ, z, s, r) hτ]
  refine hVδ (x := (fun i j => τ'' i j, z'', s * s', r * r')) hτ'' ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (hτc i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (hzc j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hsc.le (norm_nonneg s)).trans_lt hsε
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end AbcNumberFields.ThetaHeights
