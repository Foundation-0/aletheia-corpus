module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPoint

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem siegelChart_zero (τ : Matrix (Fin g) (Fin g) ℂ) : siegelChart τ 0 = τ := by
  simp [siegelChart]

private theorem clm_apply_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem fderiv_single {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : Characteristic g M}
    {L : (SiegelIndex g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c) L 0) (p : SiegelIndex g) :
    L (Pi.single p 1) = 2 * Real.pi * I * thetaConstantDeriv M τ c p := by
  have hline : (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) c) =
      (fun t => thetaConstant M (siegelChart τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ) := by
    funext t
    simp [siegelChart, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : SiegelIndex g → ℂ)
  have h2 : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : SiegelIndex g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← hline] at hd
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [thetaConstantDeriv, hd.deriv, mul_div_cancel₀ _ h2pi]

private theorem biconeChart_inl (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) :
    (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => biconeChart M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * thetaConstant M (siegelChart τ w.1) c := by
  funext w
  simp only [biconeChart, biconeScaled, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaVector]

private theorem biconeChart_inr (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) :
    (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => biconeChart M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * thetaFunction M (siegelChart τ w.1) w.2.1 c := by
  funext w
  simp only [biconeChart, biconeScaled, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem contDiffOn_biconeChart {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : Characteristic g M, ContDiffOn ℂ 1
      (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) => thetaFunction M (siegelChart τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (biconeChart M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [biconeChart_inl]
    have hmaps : Set.MapsTo
        (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaConstant M (siegelChart τ w.1) c)
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, thetaConstant] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [biconeChart_inr]
    have hmaps : Set.MapsTo
        (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaFunction M (siegelChart τ w.1) w.2.1 c)
        (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem injective_fderiv_biconeChart {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : Characteristic g M, ContDiffOn ℂ 1
      (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) => thetaFunction M (siegelChart τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : frameJacobian M τ f ≠ 0)
    {J : Option (Fin g) → Characteristic g M} (hJ : zJacobian M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (biconeChart M τ) (0, z₀, 1, 1)) := by
  set w₀ : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : Characteristic g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) => thetaFunction M (siegelChart τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hopen' : IsOpen (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (biconeChart M τ) w₀ :=
    ((contDiffOn_biconeChart hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen'.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : Characteristic g M,
      DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0 := fun c => by
    have hpair : DifferentiableAt ℂ (fun t : SiegelIndex g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : SiegelIndex g → ℂ) hpair
    simpa only [Function.comp_def, id_eq, thetaConstant] using h
  set L := fderiv ℂ (biconeChart M τ) w₀
  have hs : HasFDerivAt (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have htz : HasFDerivAt (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have hL1 : ∀ (u : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : Characteristic g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0 u.1 +
        thetaConstant M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [biconeChart_inl] at h1
    have hψ0 : HasFDerivAt (fun t => thetaConstant M (siegelChart τ t) c)
        (fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have hd0 := hψ0.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaConstant M (siegelChart τ w.1) c)
        ((fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using hd0
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, siegelChart_zero, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : Characteristic g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
        thetaFunction M (siegelChart τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        thetaFunction M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [biconeChart_inr] at h1
    have hd0 := (hφ c z₀).hasFDerivAt.comp w₀ htz
    have hd : HasFDerivAt (fun w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaFunction M (siegelChart τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
          thetaFunction M (siegelChart τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (SiegelIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using hd0
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      siegelChart_zero, one_mul] at h3
    rw [h3]
  have hz : ∀ c : Characteristic g M, fderiv ℂ (fun z => thetaFunction M τ z c) z₀ =
      (fderiv ℂ (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
        thetaFunction M (siegelChart τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (SiegelIndex g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (SiegelIndex g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => thetaFunction M τ z c) =
        (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
          thetaFunction M (siegelChart τ p.1) p.2 c) ∘ Prod.mk (0 : SiegelIndex g → ℂ) := by
      funext z
      simp [siegelChart_zero]
    rw [he]
    exact h.fderiv
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (SiegelIndex g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have hAw : (Matrix.of fun a t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => thetaConstantDeriv M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hL1 u (f a)
    rw [hu, clm_apply_eq_sum] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, thetaConstantDeriv M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [fderiv_single (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf hAw
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have ht0 : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left h2pi
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have hBv : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (thetaFunction M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => thetaFunction M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, ht0] at h
    have hlin : fderiv ℂ (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
        thetaFunction M (siegelChart τ p.1) p.2 (J a)) (0, z₀) ((0 : SiegelIndex g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => thetaFunction M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
          thetaFunction M (siegelChart τ p.1) p.2 (J a)) (0, z₀) ((0 : SiegelIndex g → ℂ), u.2.1) =
          fderiv ℂ (fun w => thetaFunction M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, clm_apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hlin
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hJ hBv
  have hr0 : u.2.2.2 = 0 := congrFun hv none
  have hz0 : u.2.1 = 0 := funext fun j => congrFun hv (some j)
  exact Prod.ext ht0 (Prod.ext hz0 (Prod.ext hs0 hr0))

theorem biconeChartImmersionOf_holds : BiconeChartImmersionOf := by
  intro hFJN hZJN hFS g
  obtain ⟨M₁, hM₁, hF⟩ := hFJN g
  obtain ⟨M₂, hM₂, hZ⟩ := hZJN g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := hFS g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, hJ⟩ := hZ M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, contDiffOn_biconeChart hC, injective_fderiv_biconeChart hε hC hf hJ⟩

end AbcNumberFields.ThetaHeights
