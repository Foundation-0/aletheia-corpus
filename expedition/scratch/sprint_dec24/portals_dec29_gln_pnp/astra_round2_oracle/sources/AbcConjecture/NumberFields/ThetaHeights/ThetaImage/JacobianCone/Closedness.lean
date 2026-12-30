module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

private lemma symplecticAction_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [symplecticAction, symplecticNumerator, symplecticDenominator, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma exists_symplectic_inverse (hA : SymplecticActionSiegel) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, symplecticAction β (symplecticAction γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, symplecticAction_one]

private def siegelCoord {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : SiegelIndex g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma sum_siegelCoord_smul {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : SiegelIndex g, siegelCoord A p • siegelDirection p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, siegelDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [siegelCoord, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [siegelCoord]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [siegelCoord, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma siegelChart_siegelCoord {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : siegelChart τ (siegelCoord (A - τ)) = A := by
  rw [siegelChart, sum_siegelCoord_smul (hA.sub hτ), add_sub_cancel]

private lemma tendsto_of_chart {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (siegelChart τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => siegelCoord (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold siegelCoord
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : siegelCoord (τ - τ) = 0 := by
    funext p
    simp [siegelCoord]
  have ht : Tendsto (fun n => siegelCoord (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : siegelChart τ 0 = τ := by simp [siegelChart]
  simp only [Function.comp_def, siegelChart_siegelCoord hτ (hu _), hc0] at hat
  exact hat

private lemma norm_entry_le_of_reduced {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsReducedPoint c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have him : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) him)

private lemma siegel_of_tendsto_reduced {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (hred : ∀ n, IsReducedPoint c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : Siegel τ := by
  have hent : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hent j i).congr fun n => (hsymm n).apply i j) (hent i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hent i i))
      (Eventually.of_forall fun n => (hred n).1 i)
  have hform : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (hred n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := hform x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma le_of_lt_mul_exp {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have hexp := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have hlog := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' hexp.ne', Real.log_exp] at hlog
  rw [le_div_iff₀ hδ]
  linarith

private lemma finite_rootsOfOrder {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma mem_jacobianCone_of_limit (hA : SymplecticActionSiegel) (hJ : JacobianModularRoots)
    (hθ : ThetaConstantSmooth) (hW : FrameJacobianSmooth) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : Characteristic g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (jacobianCone g M))
    {T : Finset (Characteristic g M)} (hT : IsQuarterTransversal M T)
    (hχ : eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) : x ∈ jacobianCone g M := by
  classical
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using hu_mem
  choose γ hγ hred using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => symplecticAction (γ k) (τ k)
  have hτ'S : ∀ k, Siegel (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ hβτ using fun k => exists_symplectic_inverse hA (hγ k) (hτ k)
  choose σ ζ hζ hσT hmod using fun k => hJ g M h2 hM (β k) (hβ k)
  choose h hh2 hhθ hhW using fun k => hmod k (τ' k) (hτ'S k)
  have hrelθ : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * thetaConstant M (τ' k) (σ k c) := by
    intro k c
    have e := hhθ k c
    rw [hβτ k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have hrelW : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ frameDegree g * (∏ s, ζ k (f s)) *
      frameJacobian M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := hhW k f
    rw [hβτ k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have hζn : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u hu_lim)
  have hBk : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBk 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (hτ'S k) (hred k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (hBk k)
    rw [hrelθ, Equiv.apply_symm_apply, norm_mul, norm_mul, hζn, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hχform : ∀ (S : Finset (Characteristic g M)) (y : Characteristic g M → ℂ),
      eval y (chiProduct S) = ∏ c ∈ S, y c := by
    intro S y
    simp [chiProduct, map_prod]
  have hχlim : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp hu_lim
  have hχ0 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [hχform] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have hev : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp hχlim).eventually (lt_mem_nhds (half_lt_self hχ0))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have htr : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply le_of_lt_mul_exp (half_pos hχ0) hδ
    have hprod : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (thetaVector M (τ' k)) (chiProduct (T.map (σ k).toEmbedding)) := by
      rw [hχform, Finset.prod_map]
      simp only [hrelθ, Finset.prod_mul_distrib, Finset.prod_const, thetaVector,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => hζn k c
    have hdec := (hCD (τ' k) (hτ'S k) (hred k)).2.2 _ (hσT k T hT)
    rw [hprod, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) hdec (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (Characteristic g M ≃ Characteristic g M)) ×ˢ
      Set.pi Set.univ (fun _ : Characteristic g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => finite_rootsOfOrder hN)
  have hfreq : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (Characteristic g M ≃ Characteristic g M)) ×ˢ
      Set.pi Set.univ (fun _ : Characteristic g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, ζ₀⟩, -, hi⟩ := hIfin.frequently_exists.1 hfreq
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop (hi.and_eventually hev)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have hPmem : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (norm_entry_le_of_reduced hc0 (hred _) (htr _ (hφP n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨τL, μL⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hPmem
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have hτlim : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (τL : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 τL) := (continuous_fst.tendsto _).comp hlim
    have hfun : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [hfun]
    exact e
  have hμlim : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 μL) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 μL) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have hτLS : Siegel (τL : Matrix (Fin g) (Fin g) ℂ) :=
    siegel_of_tendsto_reduced hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (hτ'S _).1)
      (fun n => hred _) hτlim
  obtain ⟨ε₁, hε₁, -, hθc⟩ := hθ g M τL hτLS
  obtain ⟨ε₂, hε₂, -, hWc⟩ := hW g M τL hτLS
  have hσψ : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (hφP (φ₂ n)).1).1
  have hζψ : ∀ n, ζ (φ (φ₂ n)) = ζ₀ := fun n => (Prod.ext_iff.1 (hφP (φ₂ n)).1).2
  have hu_sub : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := hu_lim.comp hψ.tendsto_atTop
  have hxθ : ∀ c, x (Sum.inl c) = μL * ζ₀ c * thetaConstant M τL (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp hu_sub
    have hθl := tendsto_of_chart (F := fun τ => thetaConstant M τ (σ₀ c)) hτLS.1 hε₁
      (hθc (σ₀ c)).continuousOn (fun n => (hτ'S _).1) hτlim
    have h2 := (hμlim.mul_const (ζ₀ c)).mul hθl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, hrelθ, hσψ, hζψ]
  have hxW : ∀ f, x (Sum.inr f) = μL ^ frameDegree g * (∏ s, ζ₀ (f s)) *
      frameJacobian M τL (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp hu_sub
    have hWl := tendsto_of_chart (F := fun τ => frameJacobian M τ (fun s => σ₀ (f s))) hτLS.1
      hε₂ (hWc (fun s => σ₀ (f s))).continuousOn (fun n => (hτ'S _).1) hτlim
    have h2 := ((hμlim.pow (frameDegree g)).mul_const (∏ s, ζ₀ (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, hrelW, hσψ, hζψ]
  obtain ⟨h₀, hh₀2, hh₀θ, hh₀W⟩ := hmod (φ (φ₂ 0)) τL hτLS
  rw [hσψ, hζψ] at hh₀θ hh₀W
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) τL hτLS
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hh₀2
    exact hact.1.ne_zero hh₀2.symm
  refine ⟨symplecticAction (β (φ (φ₂ 0))) τL, hact.2.1, μL / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, hxθ c, hh₀θ c]
    field_simp
  · rw [Sum.elim_inr, hxW f, hh₀W f, div_pow]
    field_simp

theorem jacobianConeClosedOffOf_holds : JacobianConeClosedOffOf := by
  intro hA hR hJ hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM hdiv x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM hdiv
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact mem_jacobianCone_of_limit hA hJ hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ hdiv) hM hc0 hc hδ hCD hx
    hT hχ

end AbcNumberFields.ThetaHeights
