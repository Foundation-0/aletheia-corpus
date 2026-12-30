import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.TowerInduction

noncomputable section

open Filter Topology

theorem tendsto_within_of {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (hZ : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, hZ⟩

theorem subS_trans {N ℓ : ℕ} {S₁ S₂ S₃ : Seq N ℓ} (h₁ : IsSubsequenceOfSets S₁ S₂) (h₂ : IsSubsequenceOfSets S₂ S₃) :
    IsSubsequenceOfSets S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem base_sub {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : Seq N ℓ} (h : Base T S) (hs : IsSubsequenceOfSets S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, on_sub h hs⟩

theorem isTower_sub {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : Seq N ℓ} {π : Par ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : IsTower T S s π A P)
    (hs : IsSubsequenceOfSets S' S) : IsTower T S' s π A P :=
  ⟨h.1, fun C => on_sub (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, on_sub (h.2.2 j).2.2.2 hs⟩⟩

theorem big_point {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) {S : Seq N ℓ}
    (h : Big T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def emptyParameters (ℓ : ℕ) : Par ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  c_ne := fun _ j => j.elim0
  lam_tendsto := tendsto_const_nhds

theorem tower_zero {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ) :
    Tower T S 0 := by
  refine ⟨emptyParameters ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (emptyParameters ℓ).nu m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem inF_zero {N ℓ : ℕ} (hF1c : F1c) (hF1e : F1e) (T : ℕ → ℝ) (hT : Tendsto T Hy atTop)
    (S : Seq N ℓ) : InF T S (fun _ _ => (0 : ℂ)) := by
  have h := hF1c N ℓ T hT S (fun _ => 0) _ (hF1e N ℓ T hT S).1
  simpa using h

theorem inF_sum {N ℓ : ℕ} (hF1a : F1a) (hF1c : F1c) (hF1e : F1e) (T : ℕ → ℝ)
    (hT : Tendsto T Hy atTop) (S : Seq N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, InF T S (g i)) :
    InF T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inF_zero hF1c hF1e T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := hF1a N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem inF_prod {N ℓ : ℕ} (hF1b : F1b) (hF1e : F1e) (T : ℕ → ℝ)
    (hT : Tendsto T Hy atTop) (S : Seq N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, InF T S (g i)) :
    InF T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hF1e N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := hF1b N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem inF_det {N ℓ : ℕ} (hF1a : F1a) (hF1b : F1b) (hF1c : F1c) (hF1e : F1e) (T : ℕ → ℝ)
    (hT : Tendsto T Hy atTop) (S : Seq N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (Mx : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, InF T S (Mx a b)) :
    InF T S (fun m x => (Matrix.of fun a b => Mx a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => Mx a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, Mx (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine inF_sum hF1a hF1c hF1e T hT S _ _ fun σ _ => ?_
  exact hF1c N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (inF_prod hF1b hF1e T hT S Finset.univ (fun i => Mx (σ i) i) fun i _ => hM _ _)

theorem analyticAt_lin {ℓ : ℕ} (κ : Fin ℓ → ℂ) (E0 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) E0 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt E0
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem analyticAt_mul_expTwoPiI_sum {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (E0 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * ee (∑ i, κ i * E i)) E0 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) E0 :=
    (analyticAt_const.mul (analyticAt_lin κ E0)).cexp'
  exact analyticAt_const.mul he

theorem analyticAt_nu {ℓ : ℕ} (π : Par ℓ) (m : ℕ) (E0 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.nu m) E0 :=
  analyticAt_pi_iff.2 fun j => analyticAt_mul_expTwoPiI_sum (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) E0

theorem analyticAt_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.nu m z.2) y :=
    (analyticAt_nu π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.nu m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem jac_continuousAt {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (Jac π A P m) x := by
  have hPX : ∀ j, AnalyticAt ℂ (RelationAtPoint π P m j) x := fun j => (hP j).comp (analyticAt_arg π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (RelationAtPoint π P m j) z (coordinateDirection A k)) x :=
    fun j k => (hPX j).fderiv.continuousAt.clm_apply continuousAt_const
  have hdet : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (RelationAtPoint π P m j) z (coordinateDirection A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact hdet.continuousAt.comp hM


def ComposedLinearForms {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem point_cases {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hCR : CRf) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (hΨ0 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (hZ : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (Jc : E → ℂ) (hJc : ContinuousAt Jc x) (hJx : Jc x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * Jc (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have hGan : AnalyticAt ℂ (ComposedLinearForms L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have hΨev : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (ComposedLinearForms L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (ComposedLinearForms L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hGx : ∀ c, ComposedLinearForms L Ψ 0 c = L c x := fun c => by rw [← hΨ0]; rfl
  have hmat : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        Jc (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (ComposedLinearForms L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * Jc (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, hΨev] with y hy hyd
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        Jc (Ψ y) • (Matrix.of fun a b => fderiv ℂ (ComposedLinearForms L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y hyd,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_within_of hΨ.continuousAt hΨ0 hZ
  have hJne : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), Jc (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => Jc (Ψ y)) 0 :=
      ContinuousAt.comp (g := Jc) (by rw [hΨ0]; exact hJc) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [hΨ0]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap) < M
  · by_cases hmin : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (ComposedLinearForms L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (ComposedLinearForms L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨γ0, hγa, hγ0, hγd, hγev⟩ := hCR M r (ComposedLinearForms L Ψ) hGan hmin hrank
      have hΨγ : AnalyticAt ℂ Ψ (γ0 0) := by rw [hγ0]; exact hΨ
      refine ⟨fun u => Ψ (γ0 u), hΨγ.comp hγa, by simp only [hγ0, hΨ0], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ γ0) (fderiv ℂ Ψ (γ0 0) (deriv γ0 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) hΨγ.differentiableAt.hasFDerivAt
            hγa.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ γ0) 0 ≠ 0
        rw [hd.deriv, hγ0]
        intro h0
        exact hγd (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto γ0 (𝓝 0) (𝓝 0) := by
          have := hγa.continuousAt.tendsto
          rwa [hγ0] at this
        filter_upwards [hγt.eventually hZ, hγev] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [hGx c] at h3
        exact h3
    · left
      push Not at hmin
      obtain ⟨q, I, J, h0, hnot⟩ := hmin
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq hne ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (hmat q I J).self_of_nhds
        rw [hΨ0] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun hev => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually hev, hmat q I J, hJne] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have hker : LinearMap.ker (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have hinjG : Function.Injective (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 hker
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective hinjG
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinjG
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (ComposedLinearForms L Ψ) 0).toLinearMap
        ⟨hinjG, hsurj⟩).toContinuousLinearEquiv
    have hf'eq : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (ComposedLinearForms L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (ComposedLinearForms L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [hf'eq]; exact hGan.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (ComposedLinearForms L Ψ) 0 := hGan.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (ComposedLinearForms L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, hφan, hφ0, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (ComposedLinearForms L Ψ 0) ∧ φ (ComposedLinearForms L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (ComposedLinearForms L Ψ 0), ComposedLinearForms L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (ComposedLinearForms L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => ComposedLinearForms L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (ComposedLinearForms L Ψ 0 + 0) := by rw [add_zero]; exact hφan
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (ComposedLinearForms L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (ComposedLinearForms L Ψ 0 + 0))
        rw [add_zero, hφ0]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (ComposedLinearForms L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (ComposedLinearForms L Ψ 0 + 0)) = x
      rw [add_zero, hφ0, hΨ0]
    · have ht1 : Tendsto (fun w : Fin r → ℂ => ComposedLinearForms L Ψ 0 + w) (𝓝 0) (𝓝 (ComposedLinearForms L Ψ 0)) := by
        simpa using (continuous_const_add (ComposedLinearForms L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have ht2 : Tendsto φ (𝓝 (ComposedLinearForms L Ψ 0)) (𝓝 0) := by
        have := hφan.continuousAt.tendsto
        rwa [hφ0] at this
      filter_upwards [ht1.eventually hright, (ht2.comp ht1).eventually hZ] with w hw1 hw2
      refine ⟨hw2, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, hGx c] at h4
      exact h4


def RowLinearForms {N ℓ ℓ₁ k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N) :
    Fin (ℓ₁ + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin ℓ₁ → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem Lrow_castAdd {N ℓ ℓ₁ k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N)
    (i : Fin ℓ₁) (z : X N ℓ) : RowLinearForms h J (Fin.castAdd k i) z = h z i := by
  simp [RowLinearForms]

theorem Lrow_natAdd {N ℓ ℓ₁ k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : RowLinearForms h J (Fin.natAdd ℓ₁ i) z = z.1 (J i) := by
  simp [RowLinearForms]

def BaseCoordinateReindex (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (BaseCoordinateIndex N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem Elin_apply_finSumFinEquiv {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : BaseCoordinateIndex N s ℓ) :
    BaseCoordinateReindex N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem Elin_pi_single_one {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    BaseCoordinateReindex N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [Elin_apply_finSumFinEquiv]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem injective_Elin {N s ℓ : ℕ} : Function.Injective (BaseCoordinateReindex N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [Elin_apply_finSumFinEquiv] using h1

def RightBlockInclusion (ℓ₁ k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (ℓ₁ + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem rightBlockInclusion_castAdd {ℓ₁ k : ℕ} (v : Fin k → ℂ) (i : Fin ℓ₁) : RightBlockInclusion ℓ₁ k v (Fin.castAdd k i) = 0 := by
  simp [RightBlockInclusion]

theorem rightBlockInclusion_natAdd {ℓ₁ k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    RightBlockInclusion ℓ₁ k v (Fin.natAdd ℓ₁ i) = v i := by
  simp [RightBlockInclusion]

abbrev Sig (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def DerivativeMatrixMinor {N ℓ s ℓ₁ k : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N)
    (σ : Sig (ℓ₁ + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    JacobianDeterminantOperator π A P (RowLinearForms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem step_point (hCR : CRf) {N ℓ s a ℓ₁ k : ℕ} (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : ℓ₁ ≤ ℓ) (hnL2 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (hnL3 : ¬ (s = N ∧ k = 0 ∧ ℓ = ℓ₁)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : Jac π A P m x ≠ 0 ∧
      ∃ Ψ : (BaseCoordinateIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ TowerCommonZeros π P m ∧ baseCoordinates A s (Ψ y) = baseCoordinates A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : BaseCoordinateIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * Jac π A P m (Ψ y) =
            JacobianDeterminantOperator π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, f i m y ≠ 0) ∨
    (∃ σ : Sig (ℓ₁ + k) (N - s + ℓ), DerivativeMatrixMinor π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, DerivativeMatrixMinor π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[TowerCommonZeros π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, hΨa, hΨ0, hΨinj, hΨev, hid⟩ := hG
  have hEt : Tendsto (BaseCoordinateReindex N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (BaseCoordinateReindex N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have hΨa0 : AnalyticAt ℂ Ψ (BaseCoordinateReindex N s ℓ 0) := by rw [map_zero]; exact hΨa
  have hΨ'a : AnalyticAt ℂ (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) 0 :=
    AnalyticAt.comp (f := BaseCoordinateReindex N s ℓ) hΨa0 ((BaseCoordinateReindex N s ℓ).analyticAt 0)
  have hΨ'0 : (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) 0 = x := by
    show Ψ (BaseCoordinateReindex N s ℓ 0) = x
    rw [map_zero, hΨ0]
  have hΨd : ∀ᶠ y in 𝓝 (0 : BaseCoordinateIndex N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨa.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (BaseCoordinateReindex N s ℓ y) →
      fderiv ℂ (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) y = (fderiv ℂ Ψ (BaseCoordinateReindex N s ℓ y)).comp (BaseCoordinateReindex N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (BaseCoordinateReindex N s ℓ).hasFDerivAt).fderiv
  have hΨ'inj : Function.Injective (fderiv ℂ (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact hΨa.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact hΨinj.comp injective_Elin
  have hΨ'Z : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (BaseCoordinateReindex N s ℓ y) ∈ TowerCommonZeros π P m :=
    hEt.eventually (hΨev.mono fun y hy => hy.1)
  have hJc := jac_continuousAt π A P m x hPa
  have hD : ∀ (c : Fin (ℓ₁ + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (RowLinearForms (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) y (Pi.single j 1)) *
          Jac π A P m (Ψ (BaseCoordinateReindex N s ℓ y)) =
        JacobianDeterminantOperator π A P (RowLinearForms (h m) J c) m (finSumFinEquiv.symm j) (Ψ (BaseCoordinateReindex N s ℓ y)) := by
    intro c j
    filter_upwards [hEt.eventually (hid (RowLinearForms (h m) J c) (finSumFinEquiv.symm j)),
      hEt.eventually hΨd] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, Elin_pi_single_one, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (RowLinearForms (h m) J c) (Ψ y'))
        ((RowLinearForms (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (BaseCoordinateReindex N s ℓ y)))
        (BaseCoordinateReindex N s ℓ y) :=
      (RowLinearForms (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases point_cases hCR (TowerCommonZeros π P m) x (fun y => Ψ (BaseCoordinateReindex N s ℓ y)) hΨ'a hΨ'0 hΨ'inj hΨ'Z
      (Jac π A P m) hJc hJx (fun c => (RowLinearForms (h m) J c).toContinuousLinearMap)
      (fun c j => JacobianDeterminantOperator π A P (RowLinearForms (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, hγa, hγ0, hγd, hγev⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have hγT : Tendsto γ (𝓝 0) (𝓝[TowerCommonZeros π P m] x) :=
      tendsto_within_of hγa.continuousAt hγ0 (hγev.mono fun u hu => hu.1)
    refine ⟨γ, hγa, hγ0, hγd, ?_⟩
    filter_upwards [hγev, Filter.eventually_all.2 fun i => hγT.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [Lrow_castAdd] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd ℓ₁ i)
      simpa [Lrow_natAdd] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra hk0
      exact hnL3 ⟨by omega, by omega, by omega⟩
    have hrM : ℓ₁ + k ≤ N - s + ℓ := by
      by_contra hc
      exact hnL2 ⟨hk, by omega⟩
    obtain ⟨Θ, hΘa, hΘ0, hΘev⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have hIt : Tendsto (RightBlockInclusion ℓ₁ k) (𝓝 0) (𝓝 0) := by
      have h1 := (RightBlockInclusion ℓ₁ k).continuous.tendsto 0
      rwa [map_zero] at h1
    have hΘa0 : AnalyticAt ℂ Θ (RightBlockInclusion ℓ₁ k 0) := by rw [map_zero]; exact hΘa
    have hΘ'a : AnalyticAt ℂ (fun v => Θ (RightBlockInclusion ℓ₁ k v)) 0 :=
      AnalyticAt.comp (f := RightBlockInclusion ℓ₁ k) hΘa0 ((RightBlockInclusion ℓ₁ k).analyticAt 0)
    have hΘ'0 : Θ (RightBlockInclusion ℓ₁ k 0) = x := by rw [map_zero, hΘ0]
    have hev := hIt.eventually hΘev
    have hTT : Tendsto (fun v => Θ (RightBlockInclusion ℓ₁ k v)) (𝓝 0) (𝓝[TowerCommonZeros π P m] x) :=
      tendsto_within_of hΘ'a.continuousAt hΘ'0 (hev.mono fun v hv => hv.1)
    refine ⟨fun v => Θ (RightBlockInclusion ℓ₁ k v), hΘ'a, hΘ'0, ?_⟩
    filter_upwards [hev, Filter.eventually_all.2 fun i => hTT.eventually (hfz i)] with v hv hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hv.2 (Fin.castAdd k i)
      simpa [Lrow_castAdd, rightBlockInclusion_castAdd] using h1
    · funext i
      have h1 := hv.2 (Fin.natAdd ℓ₁ i)
      simpa [Lrow_natAdd, rightBlockInclusion_natAdd] using h1


def Out {N ℓ a ℓ₁ k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ)) (J : Fin k → Fin N) (S' : Seq N ℓ) : Prop :=
  Wall T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = ℓ₁ ∧ ∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  EventuallyForAllInSeq S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
                        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ EventuallyForAllInSeq S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def TowerPointKind {N ℓ s a ℓ₁ k : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (Sig (ℓ₁ + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => DerivativeMatrixMinor π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, DerivativeMatrixMinor π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem tower_ind (hS : ConvergentSeriesInputs) (hPf : PigeonholeFinite) (hF0a : F0a) (hF1a : F1a) (hF1b : F1b)
    (hF1c : F1c) (hF1e : F1e) (hF1f : F1f) (hADV : TowerExtensionStep) (hGa : TowerZeroSetContainsGraph) (hGb : DerivationOfLinearMem)
    (hL2 : L2) (hL3a : L3a) (hL3b : L3b) {N ℓ a ℓ₁ k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T Hy atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (hℓ₁ : ℓ₁ ≤ ℓ) (J : Fin k → Fin N) (hJ : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : Seq N ℓ), N - s = d → Big T S1 → Base T S1 →
      (∀ i, InF T S1 (f i)) → (∀ i, EventuallyForAllInSeq S1 (fun m x => f i m x = 0)) → EventuallyForAllInSeq S1 (ScaledCoordinatesIntegral T J) →
      Tower T S1 s → ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S1 ∧ Big T S' ∧ Out T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd hBig hBase hfF hf0 hInt hTow
  classical
  obtain ⟨π, A, P, htow⟩ := hTow
  have hsN : s ≤ N := htow.1
  have recur : ∀ S2 : Seq N ℓ, IsSubsequenceOfSets S2 S1 →
      (∃ S3 : Seq N ℓ, IsSubsequenceOfSets S3 S2 ∧ Big T S3 ∧ (Wall T S3 ∨ Tower T S3 (s + 1))) →
      ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S1 ∧ Big T S' ∧ Out T f h J S' := by
    rintro S2 h21 ⟨S3, h32, hB3, hW | hT3⟩
    · exact ⟨S3, subS_trans h32 h21, hB3, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := hT3
        exact ht.1
      have h31 := subS_trans h32 h21
      obtain ⟨S4, h43, hB4, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) S3 rfl hB3
        (base_sub hBase h31) (fun i => hF1f N ℓ T S1 S3 (f i) h31 (hfF i))
        (fun i => on_sub (hf0 i) h31) (on_sub hInt h31) hT3
      exact ⟨S4, subS_trans h43 h31, hB4, hO⟩
  by_cases hL2c : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P hBase htow hL2c.1 hL2c.2 J hJ hInt
    exact ⟨S1, subS_refl S1, hBig, Or.inr (Or.inl ⟨hL2c.1, D, hD⟩)⟩
  by_cases hL3c : s = N ∧ k = 0 ∧ ℓ = ℓ₁
  · obtain ⟨hsN', hk0, hℓ⟩ := hL3c
    subst hsN'
    by_cases hℓ0 : ℓ = 0
    · exact (hL3a hS _ ℓ T hT S1 π A P hℓ0 hBig hBase htow).elim
    · obtain ⟨S', hsub, hB', hcl⟩ := hL3b hS _ ℓ T hT S1 π A P hBig hBase htow
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hℓ0, hℓ, hcl⟩))⟩
  have hGA := hGa N ℓ s T hT S1 π A P hBase htow
  have hF0 := hF0a N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) hBase htow.2.1
    (Filter.eventually_all.2 fun j => (htow.2.2 j).1.eventually_analyticAt)
  have hf0all : EventuallyForAllInSeq S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 hf0).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (Sig (ℓ₁ + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => TowerPointKind π A P f h J c m x) := by
    filter_upwards [hGA, hF0, hf0all] with m h1 h2 h3 x hx
    rcases step_point hS.2.2.2 π A P f h J hsN hℓ₁ hL2c hL3c m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, S2, h21, hB2, h2F⟩ := pigeonholeFinite_points hPf N ℓ T hT S1
    (Fin a ⊕ (Sig (ℓ₁ + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => TowerPointKind π A P f h J c m x)) hBig hcov
  have hcat : ∀ m, ∀ x ∈ S2 m, TowerPointKind π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (h2F m hx)).2
  have hBase2 := base_sub hBase h21
  have htow2 := isTower_sub htow h21
  rcases c with i | σ | u | u
  · exact recur S2 h21 (hADV hS N ℓ s T hT S2 π A P (f i) hB2 hBase2 htow2
      (hF1f N ℓ T S1 S2 (f i) h21 (hfF i)) (Filter.Eventually.of_forall fun m x hx => hcat m x hx))
  · have hInD : InF T S2 (DerivativeMatrixMinor π A P h J σ) :=
      inF_det hF1a hF1b hF1c hF1e T hT S2
        (fun a b m => JacobianDeterminantOperator π A P (RowLinearForms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => hGb N ℓ s T hT S2 π A P hBase2 htow2 (fun m => RowLinearForms (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact recur S2 h21 (hADV hS N ℓ s T hT S2 π A P (DerivativeMatrixMinor π A P h J σ) hB2 hBase2 htow2 hInD
      (Filter.Eventually.of_forall fun m x hx => hcat m x hx))
  · exact ⟨S2, h21, hB2, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => hcat m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := big_point hT hB2
    have hk : 1 ≤ k := (hcat m0 x0 hx0).1
    exact ⟨S2, h21, hB2, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (hcat m x hx).2⟩)))⟩

theorem tower_assembly_holds : TowerConstructionOfLemmas := by
  intro hS hPf _hPc hF0a _hF0b _hF0c _hF0d _hF0e _hF0f _hF0g _hF0h hF1a hF1b hF1c _hF1d hF1e hF1f
    hADV hGa hGb hL2 hL3a hL3b N ℓ a ℓ₁ k T hT S hBig hBase f hfF hf0 h hℓ₁ J hJ hInt
  exact tower_ind hS hPf hF0a hF1a hF1b hF1c hF1e hF1f hADV hGa hGb hL2 hL3a hL3b T hT f h hℓ₁
    J hJ (N - 0) 0 S rfl hBig hBase hfF hf0 hInt (tower_zero T hT S)

end

end ZilberPinkModular.F.TowerInduction

namespace ZilberPinkModular.F

theorem main_implication_holds : TowerConstructionOfLemmas := TowerInduction.tower_assembly_holds

end ZilberPinkModular.F
