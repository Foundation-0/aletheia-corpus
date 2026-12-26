/- Reading edition
Shows modelled functions are closed under finite sums, products and determinants, builds
analytic curve or slice parametrizations at constant-rank points, and runs an induction on
codimension that yields a large subfamily with segment outputs.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.DimensionReduction

noncomputable section

open Filter Topology

theorem tendsto_nhdsWithin_of_eventually_mem {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (hDataZ : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, hDataZ⟩

theorem subfamily_trans2 {N ℓ : ℕ} {S₁ S₂ S₃ : SetSequence N ℓ} (h₁ : boundedSubdatumEmbedding S₁ S₂) (h₂ : boundedSubdatumEmbedding S₂ S₃) :
    boundedSubdatumEmbedding S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem base_of_subset {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : SetSequence N ℓ} (h : Base T S) (hs : boundedSubdatumEmbedding S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, eventuallyOn_of_subfamily h hs⟩

theorem isRecursivelyGenerated_mono {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : IsAdmissibleEquationSystem T S s π A P)
    (hs : boundedSubdatumEmbedding S' S) : IsAdmissibleEquationSystem T S' s π A P :=
  ⟨h.1, fun C => eventuallyOn_of_subfamily (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, eventuallyOn_of_subfamily (h.2.2 j).2.2.2 hs⟩⟩

theorem exists_mem_of_large {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ}
    (h : EventuallyPowerLowerBound T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def trivialValue4 (ℓ : ℕ) : PointFamilyParameters ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  neZero3 := fun _ j => j.elim0
  tendsto2 := tendsto_const_nhds

theorem towerConstants_zero {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) :
    HasAdmissibleEquations T S 0 := by
  refine ⟨trivialValue4 ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (trivialValue4 ℓ).nu2 m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem isModelled_zero {N ℓ : ℕ} (hReduction10 : scalarMulClosed) (hDescent : constCoordClosed) (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop)
    (S : SetSequence N ℓ) : isModelledFunction T S (fun _ _ => (0 : ℂ)) := by
  have h := hReduction10 N ℓ T hT S (fun _ => 0) _ (hDescent N ℓ T hT S).1
  simpa using h

theorem isModelled_finset_sum {N ℓ : ℕ} (hLocalSmall : ClosedUnderAdd) (hReduction10 : scalarMulClosed) (hDescent : constCoordClosed) (T : ℕ → ℝ)
    (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, isModelledFunction T S (g i)) :
    isModelledFunction T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isModelled_zero hReduction10 hDescent T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := hLocalSmall N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem isModelled_finset_prod {N ℓ : ℕ} (hAuxInput5 : ClosedUnderMul) (hDescent : constCoordClosed) (T : ℕ → ℝ)
    (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, isModelledFunction T S (g i)) :
    isModelledFunction T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hDescent N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := hAuxInput5 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem isModelled_det {N ℓ : ℕ} (hLocalSmall : ClosedUnderAdd) (hAuxInput5 : ClosedUnderMul) (hReduction10 : scalarMulClosed) (hDescent : constCoordClosed) (T : ℕ → ℝ)
    (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (entryFn : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, isModelledFunction T S (entryFn a b)) :
    isModelledFunction T S (fun m x => (Matrix.of fun a b => entryFn a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => entryFn a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, entryFn (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine isModelled_finset_sum hLocalSmall hReduction10 hDescent T hT S _ _ fun σ _ => ?_
  exact hReduction10 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (isModelled_finset_prod hAuxInput5 hDescent T hT S Finset.univ (fun i => entryFn (σ i) i) fun i _ => hM _ _)

theorem analyticAt_weighted_sum {ℓ : ℕ} (κ : Fin ℓ → ℂ) (basePoint18 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) basePoint18 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt basePoint18
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem analyticAt_const_mul_expTwoPiI {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (basePoint18 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * hIdem4 (∑ i, κ i * E i)) basePoint18 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) basePoint18 :=
    (analyticAt_const.mul (analyticAt_weighted_sum κ basePoint18)).cexp'
  exact analyticAt_const.mul he

theorem analyticAt_characterValues {ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (basePoint18 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.nu2 m) basePoint18 :=
  analyticAt_pi_iff.2 fun j => analyticAt_const_mul_expTwoPiI (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) basePoint18

theorem analyticAt_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.nu2 m z.2) y :=
    (analyticAt_characterValues π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.nu2 m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem continuousAt_jacobian {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (jacobianDet π A P m) x := by
  have hAnalytic : ∀ j, AnalyticAt ℂ (pulledComponent π P m j) x := fun j => (hP j).comp (analyticAt_arg π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (pulledComponent π P m j) z (eliminatedDirection A k)) x :=
    fun j k => (hAnalytic j).fderiv.continuousAt.clm_apply continuousAt_const
  have hDetCont : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (pulledComponent π P m j) z (eliminatedDirection A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact hDetCont.continuousAt.comp hM


def coordProjection {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem curve_or_parametrization_of_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hCurveSelection : constantRankCurveStmt) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (hPsiZero3 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (hDataZ : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (detFun : E → ℂ) (hContAt : ContinuousAt detFun x) (hJx : detFun x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * detFun (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have hAnalyticCtrl : AnalyticAt ℂ (coordProjection L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have hAevalEq5 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (coordProjection L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (coordProjection L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hCtrlAtZero : ∀ c, coordProjection L Ψ 0 c = L c x := fun c => by rw [← hPsiZero3]; rfl
  have hMinorsEventually : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        detFun (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (coordProjection L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * detFun (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, hAevalEq5] with y hy hyStep
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        detFun (Ψ y) • (Matrix.of fun a b => fderiv ℂ (coordProjection L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y hyStep,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_nhdsWithin_of_eventually_mem hΨ.continuousAt hPsiZero3 hDataZ
  have hDetEventually : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), detFun (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => detFun (Ψ y)) 0 :=
      ContinuousAt.comp (g := detFun) (by rw [hPsiZero3]; exact hContAt) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [hPsiZero3]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap) < M
  · by_cases hMinorsVanish : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (coordProjection L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (coordProjection L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨chartWitness, hGammaAnalytic, hGammaZero4, hDerivNe13, hGammaSpec4⟩ := hCurveSelection M r (coordProjection L Ψ) hAnalyticCtrl hMinorsVanish hrank
      have hPsiAtGamma : AnalyticAt ℂ Ψ (chartWitness 0) := by rw [hGammaZero4]; exact hΨ
      refine ⟨fun u => Ψ (chartWitness u), hPsiAtGamma.comp hGammaAnalytic, by simp only [hGammaZero4, hPsiZero3], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ chartWitness) (fderiv ℂ Ψ (chartWitness 0) (deriv chartWitness 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) hPsiAtGamma.differentiableAt.hasFDerivAt
            hGammaAnalytic.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ chartWitness) 0 ≠ 0
        rw [hd.deriv, hGammaZero4]
        intro h0
        exact hDerivNe13 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto chartWitness (𝓝 0) (𝓝 0) := by
          have := hGammaAnalytic.continuousAt.tendsto
          rwa [hGammaZero4] at this
        filter_upwards [hγt.eventually hDataZ, hGammaSpec4] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [hCtrlAtZero c] at h3
        exact h3
    · left
      push Not at hMinorsVanish
      obtain ⟨q, I, J, h0, hnot⟩ := hMinorsVanish
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', hNe, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq hNe ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (hMinorsEventually q I J).self_of_nhds
        rw [hPsiZero3] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun hEventually29 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually hEventually29, hMinorsEventually q I J, hDetEventually] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have hKerBot : LinearMap.ker (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have hInj : Function.Injective (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 hKerBot
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective hInj
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hInj
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (coordProjection L Ψ) 0).toLinearMap
        ⟨hInj, hsurj⟩).toContinuousLinearEquiv
    have hDerivEq2 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (coordProjection L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (coordProjection L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [hDerivEq2]; exact hAnalyticCtrl.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (coordProjection L Ψ) 0 := hAnalyticCtrl.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (coordProjection L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, hLeftInv, hPhiSpec, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (coordProjection L Ψ 0) ∧ φ (coordProjection L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (coordProjection L Ψ 0), coordProjection L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (coordProjection L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => coordProjection L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (coordProjection L Ψ 0 + 0) := by rw [add_zero]; exact hLeftInv
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (coordProjection L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (coordProjection L Ψ 0 + 0))
        rw [add_zero, hPhiSpec]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (coordProjection L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (coordProjection L Ψ 0 + 0)) = x
      rw [add_zero, hPhiSpec, hPsiZero3]
    · have hTendstoShift : Tendsto (fun w : Fin r → ℂ => coordProjection L Ψ 0 + w) (𝓝 0) (𝓝 (coordProjection L Ψ 0)) := by
        simpa using (continuous_const_add (coordProjection L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have hPhiTendsto : Tendsto φ (𝓝 (coordProjection L Ψ 0)) (𝓝 0) := by
        have := hLeftInv.continuousAt.tendsto
        rwa [hPhiSpec] at this
      filter_upwards [hTendstoShift.eventually hright, (hPhiTendsto.comp hTendstoShift).eventually hDataZ] with w hw1 hWeightAux4
      refine ⟨hWeightAux4, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, hCtrlAtZero c] at h4
      exact h4


def stackedLinearForms {N ℓ offset18 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N) :
    Fin (offset18 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin offset18 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem stackedLinearForms_castAdd {N ℓ offset18 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N)
    (i : Fin offset18) (z : X N ℓ) : stackedLinearForms h J (Fin.castAdd k i) z = h z i := by
  simp [stackedLinearForms]

theorem stackedLinearForms_natAdd {N ℓ offset18 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : stackedLinearForms h J (Fin.natAdd offset18 i) z = z.1 (J i) := by
  simp [stackedLinearForms]

def projSplit (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (SplitIndex N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem sumCoordsCLM_apply {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : SplitIndex N s ℓ) :
    projSplit N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem sumCoordsCLM_single {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    projSplit N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [sumCoordsCLM_apply]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem sumCoordsCLM_injective {N s ℓ : ℕ} : Function.Injective (projSplit N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [sumCoordsCLM_apply] using h1

def inclRight2 (offset18 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (offset18 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem tailInclusion_castAdd {offset18 k : ℕ} (v : Fin k → ℂ) (i : Fin offset18) : inclRight2 offset18 k v (Fin.castAdd k i) = 0 := by
  simp [inclRight2]

theorem tailInclusion_natAdd {offset18 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    inclRight2 offset18 k v (Fin.natAdd offset18 i) = v i := by
  simp [inclRight2]

abbrev SelectionIndex (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def Db {N ℓ s offset18 k : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N)
    (σ : SelectionIndex (offset18 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    borderedJacobian π A P (stackedLinearForms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem curve_or_slice_at_point (hCurveSelection : constantRankCurveStmt) {N ℓ s a offset18 k : ℕ} (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : offset18 ≤ ℓ) (hNAux9 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (hNotExceptional : ¬ (s = N ∧ k = 0 ∧ ℓ = offset18)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : jacobianDet π A P m x ≠ 0 ∧
      ∃ Ψ : (SplitIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ scaledOrbitSet π P m ∧ freeCoords A s (Ψ y) = freeCoords A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : SplitIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * jacobianDet π A P m (Ψ y) =
            borderedJacobian π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, f i m y ≠ 0) ∨
    (∃ σ : SelectionIndex (offset18 + k) (N - s + ℓ), Db π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, Db π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[scaledOrbitSet π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, hPsiAnalytic, hPsiZero3, hPsiProp, hAevalEq5, hPsiLast⟩ := hG
  have hTendstoZero : Tendsto (projSplit N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (projSplit N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have hPsiAtMapZero : AnalyticAt ℂ Ψ (projSplit N s ℓ 0) := by rw [map_zero]; exact hPsiAnalytic
  have hPsiCompAnalytic : AnalyticAt ℂ (fun y => Ψ (projSplit N s ℓ y)) 0 :=
    AnalyticAt.comp (f := projSplit N s ℓ) hPsiAtMapZero ((projSplit N s ℓ).analyticAt 0)
  have hPsiAtZero : (fun y => Ψ (projSplit N s ℓ y)) 0 = x := by
    show Ψ (projSplit N s ℓ 0) = x
    rw [map_zero, hPsiZero3]
  have hDiffEventually : ∀ᶠ y in 𝓝 (0 : SplitIndex N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    hPsiAnalytic.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (projSplit N s ℓ y) →
      fderiv ℂ (fun y => Ψ (projSplit N s ℓ y)) y = (fderiv ℂ Ψ (projSplit N s ℓ y)).comp (projSplit N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (projSplit N s ℓ).hasFDerivAt).fderiv
  have hCompDerivInj : Function.Injective (fderiv ℂ (fun y => Ψ (projSplit N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact hPsiAnalytic.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact hPsiProp.comp sumCoordsCLM_injective
  have hEventuallyMem5 : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (projSplit N s ℓ y) ∈ scaledOrbitSet π P m :=
    hTendstoZero.eventually (hAevalEq5.mono fun y hy => hy.1)
  have hContAt := continuousAt_jacobian π A P m x hPa
  have hD : ∀ (c : Fin (offset18 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (stackedLinearForms (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (projSplit N s ℓ y)) y (Pi.single j 1)) *
          jacobianDet π A P m (Ψ (projSplit N s ℓ y)) =
        borderedJacobian π A P (stackedLinearForms (h m) J c) m (finSumFinEquiv.symm j) (Ψ (projSplit N s ℓ y)) := by
    intro c j
    filter_upwards [hTendstoZero.eventually (hPsiLast (stackedLinearForms (h m) J c) (finSumFinEquiv.symm j)),
      hTendstoZero.eventually hDiffEventually] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, sumCoordsCLM_single, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (stackedLinearForms (h m) J c) (Ψ y'))
        ((stackedLinearForms (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (projSplit N s ℓ y)))
        (projSplit N s ℓ y) :=
      (stackedLinearForms (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases curve_or_parametrization_of_rank hCurveSelection (scaledOrbitSet π P m) x (fun y => Ψ (projSplit N s ℓ y)) hPsiCompAnalytic hPsiAtZero hCompDerivInj hEventuallyMem5
      (jacobianDet π A P m) hContAt hJx (fun c => (stackedLinearForms (h m) J c).toContinuousLinearMap)
      (fun c j => borderedJacobian π A P (stackedLinearForms (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, hGammaAnalytic, hGammaZero4, hDerivNe13, hGammaSpec4⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have hGammaTendsto : Tendsto γ (𝓝 0) (𝓝[scaledOrbitSet π P m] x) :=
      tendsto_nhdsWithin_of_eventually_mem hGammaAnalytic.continuousAt hGammaZero4 (hGammaSpec4.mono fun u hu => hu.1)
    refine ⟨γ, hGammaAnalytic, hGammaZero4, hDerivNe13, ?_⟩
    filter_upwards [hGammaSpec4, Filter.eventually_all.2 fun i => hGammaTendsto.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [stackedLinearForms_castAdd] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd offset18 i)
      simpa [stackedLinearForms_natAdd] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra hkReal
      exact hNotExceptional ⟨by omega, by omega, by omega⟩
    have hrM : offset18 + k ≤ N - s + ℓ := by
      by_contra hc
      exact hNAux9 ⟨hk, by omega⟩
    obtain ⟨Θ, hThetaSpec, hThetaZero, hThetaEventually⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have hScaledTendsto : Tendsto (inclRight2 offset18 k) (𝓝 0) (𝓝 0) := by
      have h1 := (inclRight2 offset18 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have hThetaAtMapZero : AnalyticAt ℂ Θ (inclRight2 offset18 k 0) := by rw [map_zero]; exact hThetaSpec
    have hThetaCompAnalytic : AnalyticAt ℂ (fun v => Θ (inclRight2 offset18 k v)) 0 :=
      AnalyticAt.comp (f := inclRight2 offset18 k) hThetaAtMapZero ((inclRight2 offset18 k).analyticAt 0)
    have hThetaAtZero : Θ (inclRight2 offset18 k 0) = x := by rw [map_zero, hThetaZero]
    have hEventually29 := hScaledTendsto.eventually hThetaEventually
    have hThetaTendsto : Tendsto (fun v => Θ (inclRight2 offset18 k v)) (𝓝 0) (𝓝[scaledOrbitSet π P m] x) :=
      tendsto_nhdsWithin_of_eventually_mem hThetaCompAnalytic.continuousAt hThetaAtZero (hEventually29.mono fun v hv => hv.1)
    refine ⟨fun v => Θ (inclRight2 offset18 k v), hThetaCompAnalytic, hThetaAtZero, ?_⟩
    filter_upwards [hEventually29, Filter.eventually_all.2 fun i => hThetaTendsto.eventually (hfz i)] with v hv hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hv.2 (Fin.castAdd k i)
      simpa [stackedLinearForms_castAdd, tailInclusion_castAdd] using h1
    · funext i
      have h1 := hv.2 (Fin.natAdd offset18 i)
      simpa [stackedLinearForms_natAdd, tailInclusion_natAdd] using h1


def SegmentOutputs {N ℓ a offset18 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ)) (J : Fin k → Fin N) (S' : SetSequence N ℓ) : Prop :=
  hasConcentratedCharacter T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = offset18 ∧ ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  On2 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ On2 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def exceptionalLocusPredicates {N ℓ s a offset18 k : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (SelectionIndex (offset18 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => Db π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, Db π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem exists_subfamily_segment_outputs (hS : analyticToolkit) (hPf : pigeonholeLargeSubfamily) (hVanishing16 : eventuallyNearOrigin) (hLocalSmall : ClosedUnderAdd) (hAuxInput5 : ClosedUnderMul)
    (hReduction10 : scalarMulClosed) (hDescent : constCoordClosed) (hFunctionBound2 : subfamilyClosed) (hFurtherReduction : vanishingFunctionStep) (hAuxBound28 : implicitParametrization) (hLocalStep2 : borderedJacobianModelled)
    (hL2 : GramDeterminantBounds) (hLevelInput2 : noFullTowerWithoutCharacters) (hSubsetExists : fullTowerLocalizes) {N ℓ a offset18 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T PointCountHypotheses atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ))
    (hℓ₁ : offset18 ≤ ℓ) (J : Fin k → Fin N) (hIndexJ : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : SetSequence N ℓ), N - s = d → EventuallyPowerLowerBound T S1 → Base T S1 →
      (∀ i, isModelledFunction T S1 (f i)) → (∀ i, On2 S1 (fun m x => f i m x = 0)) → On2 S1 (isScaledIntegral T J) →
      HasAdmissibleEquations T S1 s → ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S1 ∧ EventuallyPowerLowerBound T S' ∧ SegmentOutputs T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd hSpecialLinear2 hSupport35 hEach7 hFamily28 hInt hAssume
  classical
  obtain ⟨π, A, P, hSpec⟩ := hAssume
  have hsN : s ≤ N := hSpec.1
  have exists_pow_tendsto_one_of_compact : ∀ WeightedMaximum : SetSequence N ℓ, boundedSubdatumEmbedding WeightedMaximum S1 →
      (∃ ReducedBoundProperties : SetSequence N ℓ, boundedSubdatumEmbedding ReducedBoundProperties WeightedMaximum ∧ EventuallyPowerLowerBound T ReducedBoundProperties ∧ (hasConcentratedCharacter T ReducedBoundProperties ∨ HasAdmissibleEquations T ReducedBoundProperties (s + 1))) →
      ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S1 ∧ EventuallyPowerLowerBound T S' ∧ SegmentOutputs T f h J S' := by
    rintro WeightedMaximum h21 ⟨ReducedBoundProperties, h32, hWeightProp, hW | hAlt⟩
    · exact ⟨ReducedBoundProperties, subfamily_trans2 h32 h21, hWeightProp, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := hAlt
        exact ht.1
      have h31 := subfamily_trans2 h32 h21
      obtain ⟨ihWitness, hIhMono, hIhBound, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) ReducedBoundProperties rfl hWeightProp
        (base_of_subset hSupport35 h31) (fun i => hFunctionBound2 N ℓ T S1 ReducedBoundProperties (f i) h31 (hEach7 i))
        (fun i => eventuallyOn_of_subfamily (hFamily28 i) h31) (eventuallyOn_of_subfamily hInt h31) hAlt
      exact ⟨ihWitness, subfamily_trans2 hIhMono h31, hIhBound, hO⟩
  by_cases hIndexCond : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P hSupport35 hSpec hIndexCond.1 hIndexCond.2 J hIndexJ hInt
    exact ⟨S1, subfamily_refl S1, hSpecialLinear2, Or.inr (Or.inl ⟨hIndexCond.1, D, hD⟩)⟩
  by_cases hLinLePow : s = N ∧ k = 0 ∧ ℓ = offset18
  · obtain ⟨hEq, hkReal, hℓ⟩ := hLinLePow
    subst hEq
    by_cases hEllZero : ℓ = 0
    · exact (hLevelInput2 hS _ ℓ T hT S1 π A P hEllZero hSpecialLinear2 hSupport35 hSpec).elim
    · obtain ⟨S', hsub, hB', hSubSpec⟩ := hSubsetExists hS _ ℓ T hT S1 π A P hSpecialLinear2 hSupport35 hSpec
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hEllZero, hℓ, hSubSpec⟩))⟩
  have hStep := hAuxBound28 N ℓ s T hT S1 π A P hSupport35 hSpec
  have hF0 := hVanishing16 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) hSupport35 hSpec.2.1
    (Filter.eventually_all.2 fun j => (hSpec.2.2 j).1.eventually_analyticAt)
  have hCommonZeros : On2 S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 hFamily28).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (SelectionIndex (offset18 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => exceptionalLocusPredicates π A P f h J c m x) := by
    filter_upwards [hStep, hF0, hCommonZeros] with m h1 h2 h3 x hx
    rcases curve_or_slice_at_point hS.2.2.2 π A P f h J hsN hℓ₁ hIndexCond hLinLePow m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, WeightedMaximum, h21, hCProp, hCRest⟩ := pigeonhole_large_subfamily hPf N ℓ T hT S1
    (Fin a ⊕ (SelectionIndex (offset18 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => exceptionalLocusPredicates π A P f h J c m x)) hSpecialLinear2 hcov
  have hMemProp : ∀ m, ∀ x ∈ WeightedMaximum m, exceptionalLocusPredicates π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (hCRest m hx)).2
  have hBaseRestrict := base_of_subset hSupport35 h21
  have hFinrankRestrict := isRecursivelyGenerated_mono hSpec h21
  rcases c with i | σ | u | u
  · exact exists_pow_tendsto_one_of_compact WeightedMaximum h21 (hFurtherReduction hS N ℓ s T hT WeightedMaximum π A P (f i) hCProp hBaseRestrict hFinrankRestrict
      (hFunctionBound2 N ℓ T S1 WeightedMaximum (f i) h21 (hEach7 i)) (Filter.Eventually.of_forall fun m x hx => hMemProp m x hx))
  · have hSigmaBound2 : isModelledFunction T WeightedMaximum (Db π A P h J σ) :=
      isModelled_det hLocalSmall hAuxInput5 hReduction10 hDescent T hT WeightedMaximum
        (fun a b m => borderedJacobian π A P (stackedLinearForms (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => hLocalStep2 N ℓ s T hT WeightedMaximum π A P hBaseRestrict hFinrankRestrict (fun m => stackedLinearForms (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact exists_pow_tendsto_one_of_compact WeightedMaximum h21 (hFurtherReduction hS N ℓ s T hT WeightedMaximum π A P (Db π A P h J σ) hCProp hBaseRestrict hFinrankRestrict hSigmaBound2
      (Filter.Eventually.of_forall fun m x hx => hMemProp m x hx))
  · exact ⟨WeightedMaximum, h21, hCProp, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => hMemProp m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := exists_mem_of_large hT hCProp
    have hk : 1 ≤ k := (hMemProp m0 x0 hx0).1
    exact ⟨WeightedMaximum, h21, hCProp, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (hMemProp m x hx).2⟩)))⟩

theorem main_implication : MainReduction := by
  intro hS hPf hInitialInput2 hVanishing16 hAuxExistence hAuxConstruction2 hAuxProperty hAuxControl hAuxEstimate11 hAuxComparison hAuxReduction hLocalSmall hAuxInput5 hReduction10 hDescentInput2 hDescent hFunctionBound2
    hFurtherReduction hAuxBound28 hLocalStep2 hL2 hLevelInput2 hSubsetExists N ℓ a offset18 k T hT S hSpecialLinear2 hSupport35 f hEach7 hFamily28 h hℓ₁ J hIndexJ hInt
  exact exists_subfamily_segment_outputs hS hPf hVanishing16 hLocalSmall hAuxInput5 hReduction10 hDescent hFunctionBound2 hFurtherReduction hAuxBound28 hLocalStep2 hL2 hLevelInput2 hSubsetExists T hT f h hℓ₁
    J hIndexJ (N - 0) 0 S rfl hSpecialLinear2 hSupport35 hEach7 hFamily28 hInt (towerConstants_zero T hT S)

end

end ModularFiniteness.F.DimensionReduction

namespace ModularFiniteness.F

theorem analytic_toolkit_assembly : MainReduction := DimensionReduction.main_implication

end ModularFiniteness.F
