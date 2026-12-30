import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

section Deriv

variable {r p N : ℕ}

def directionalDeriv₂ (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem analyticAt_directionalDeriv₂ {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (directionalDeriv₂ v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem analyticAt_iter {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((directionalDeriv₂ v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_directionalDeriv₂ ih v

def putZeroLinear (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := zeroInitialCoords j
  map_add' := by
    intro a b; funext i; simp only [zeroInitialCoords, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [zeroInitialCoords, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def GLp (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ putZeroLinear j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem GLp_apply_eq_zeroInitialCoords (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    GLp A j w = (w.1, w.2.1, A.symm (zeroInitialCoords j (A w.2.2))) := rfl

theorem dep_directionalDeriv {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : Dep A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hv : GLp A j v = v) : Dep A j (directionalDeriv₂ v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ GLp A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (GLp (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (GLp (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (GLp A j y) := hc.eventually hh.eventually_analyticAt
  unfold Dep
  filter_upwards [e', ha] with y hy hay
  simp only [directionalDeriv₂]
  rw [hy, fderiv_comp y hay.differentiableAt (GLp A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, hv]
  rfl

theorem dep_iter {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : Dep A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hv : GLp A j v = v) (i : ℕ) :
    Dep A j ((directionalDeriv₂ v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact dep_directionalDeriv (analyticAt_iter hh v i) ih v hv

theorem deriv_line {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = directionalDeriv₂ v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def gl (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (directionalDeriv₂ v)^[i] h (u • v)

theorem gl_succ {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (gl v h i) =ᶠ[𝓝 0] gl v h (i + 1) := by
  filter_upwards [deriv_line (analyticAt_iter hh v i) v] with u hu
  show deriv (fun u => (directionalDeriv₂ v)^[i] h (u • v)) u = (directionalDeriv₂ v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem gl_eq_iter {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    gl v h i =ᶠ[𝓝 0] iteratedDeriv i (gl v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (gl_succ hh v i).symm.trans ih.deriv

theorem gl_zero_prop {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : gl v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    gl v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (gl_succ hh v (i + k)).symm.trans this

theorem exists_gl_ne {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hne : ¬ gl v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, gl v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply hne
  have hg : AnalyticAt ℂ (gl v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, hRa⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (gl v h 0) 0 = 0 := fun n =>
    ((gl_eq_iter hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hRa.differentiableOn]
  simp [hd]

end Deriv

section Shear

variable {N : ℕ}

theorem ej_apply_eq_ite (j : ℕ) (i : Fin N) : ej N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem shear (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (ej N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (ej N j) = A.symm (ej N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (zeroInitialCoords j (A' t)) = A.symm (zeroInitialCoords j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - ej N s with hv
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [hv, ej_apply_eq_ite, hc0]
  have hvlt : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [hv, ej_apply_eq_ite, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hMi : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hMi, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hMi, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let Me : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have hMe : ∀ u, Me u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, Me (zeroInitialCoords j u) = zeroInitialCoords j (Me u) := by
    intro j hj u; funext i
    simp only [hMe, zeroInitialCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [hvlt i (by omega)]; ring
    · rfl
  refine ⟨A.trans Me.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hMe]
    have : ej N s ⟨s, hs⟩ = 1 := by simp [ej_apply_eq_ite]
    rw [this, one_smul, hv, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hMe]
    have : ej N j ⟨s, hs⟩ = 0 := by simp [ej_apply_eq_ite]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end Shear

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem finish (hF0a : F0a) (hPIG : PigeonholeFinite) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop)
    {S : Seq N ℓ} {π : Par ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : Big T S) (hBase : Base T S) (hTow : IsTower T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : Dep A s Φ) (hz : EventuallyForAllInSeq S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (hne : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ Tower T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with hv0
  have hline : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [hv0, Prod.smul_mk]
  have hgl : ∀ k : ℕ, gl v0 Φ k = fun u => (directionalDeriv₂ v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [gl, hline]
  have hne' : ¬ gl v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using hne
  have hput : zeroInitialCoords s (A w) = A w := by
    funext i; simp only [zeroInitialCoords]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have hGv : GLp (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [GLp_apply_eq_zeroInitialCoords]; simp [hv0, hput]
  obtain ⟨d, hd⟩ := exists_gl_ne hΦ v0 hne'
  have hd0 : (directionalDeriv₂ v0)^[d] Φ 0 ≠ 0 := by simpa [gl] using hd
  have hev : ∀ᶠ y in 𝓝 (0 : π.W N), (directionalDeriv₂ v0)^[d] Φ y ≠ 0 :=
    (analyticAt_iter hΦ v0 d).continuousAt.eventually_ne hd0
  have hOn := hF0a N ℓ T hT S π _ hBase hTow.2.1 hev
  let F : Fin d → Seq N ℓ := fun i m => (S m).filter (fun x =>
    (directionalDeriv₂ v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (directionalDeriv₂ v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, hOn] with m hm1 hm2 x hx
    have h1 := hm1 x hx
    have h2 := (hm2 x hx).self_of_nhds
    have hex : ∃ k, (directionalDeriv₂ v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have hkd : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, hBig', hsubF⟩ := hPIG (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', hA's, hA'j, hA'put⟩ := shear A s hs w hw0 hw1
  have hOnF : EventuallyForAllInSeq S' (fun m x => (directionalDeriv₂ v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (directionalDeriv₂ v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hsubF m hx)).2
  have hdepEq : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, Dep A' j f ↔ Dep A j f := by
    intro j hj f; unfold Dep; simp only [hA'put j hj]
  refine ⟨S', hsub, hBig', π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (directionalDeriv₂ v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => on_sub (hTow.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := hTow.2.2 ⟨j, hj⟩
    refine ⟨h1, (hdepEq j hj.le _).2 h2, ?_, ?_⟩
    · rw [hA'j j hj]; exact h3
    · rw [hA'j j hj]; exact on_sub h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨analyticAt_iter hΦ v0 i, ?_, ?_, ?_⟩
    · rw [hjs, hdepEq s le_rfl]
      exact dep_iter hΦ hD v0 hGv i
    · rw [hjs, hA's]
      intro h0
      have h0' : gl v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (gl_zero_prop hΦ v0 i h0' (d - i)).self_of_nhds
      have hid : (i : ℕ) + (d - i) = d := by omega
      rw [hid] at this
      exact hd this
    · rw [hjs, hA's]
      refine hOnF.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem expTwoPiI_add₆ (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; ring_nf

theorem expTwoPiI_ne_zero₃ (a : ℂ) : ee a ≠ 0 := Complex.exp_ne_zero _

theorem qParamOne_sub (a b : ℂ) : ee (a - b) = ee a / ee b := by
  rw [eq_div_iff (expTwoPiI_ne_zero₃ b), ← expTwoPiI_add₆, sub_add_cancel]

theorem norm_expTwoPiI₅ (a : ℂ) : ‖ee a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem expTwoPiI_nat_mul₃ (n : ℕ) (a : ℂ) : ee ((n : ℂ) * a) = ee a ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; ring_nf

theorem expTwoPiI_sum₃ {ι : Type} (s : Finset ι) (f : ι → ℂ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee; rw [Finset.mul_sum, Complex.exp_sum]

theorem mono_eq {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem mono_add {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_ne {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [mono_eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hv i)

theorem norm_mono {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [mono_eq, norm_prod]; simp [norm_pow]

theorem mono_mul {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [mono_eq, mono_eq, mono_eq, ← Finset.prod_mul_distrib]; simp [mul_pow]

def deg {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem deg_eq {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : deg α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem mono_smul {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ deg α * mono v α := by
  rw [mono_eq, mono_eq, deg_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem mono_nu {ℓ : ℕ} (π : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.nu m E) β = mono (π.c m) β * ee (∑ i, ((kap π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.nu m E = fun j => π.c m j * ee (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, mono_mul]
  congr 1
  rw [mono_eq]
  simp only [← expTwoPiI_nat_mul₃, ← expTwoPiI_sum₃]
  congr 1
  unfold kap
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem abs_tendsto_split {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) Hy atTop) :
    Tendsto f Hy atTop ∨ Tendsto (fun m => -f m) Hy atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem big_nonempty {α : Type} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) {S : SeqOf α}
    (hB : Big T S) : ∀ᶠ m in Hy, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem zero_contra (hF0a : F0a) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) {S : Seq N ℓ}
    {π : Par ℓ} (hB : Big T S) (hBase : Base T S) (hA : Adm T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : EventuallyForAllInSeq S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have hev : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have hOn := hF0a N ℓ T hT S π _ hBase hA hev
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((hOn.and hz).and (big_nonempty hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendsto_append {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f Hy (𝓝 0)) (hg : Tendsto g Hy (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) Hy (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def addLam {ℓ : ℕ} (π : Par ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ Hy (𝓝 0)) : Par ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  c_ne := π.c_ne
  lam_tendsto := tendsto_append _ _ π.lam_tendsto hμ

theorem addLam_nu {ℓ : ℕ} (π : Par ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ Hy (𝓝 0)) :
    (addLam π k μ hμ).nu = π.nu := rfl

theorem adm_addLam {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ} {π : Par ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ Hy (𝓝 0)) (h : Adm T π S) : Adm T (addLam π k μ hμ) S := h

def addNu {ℓ : ℕ} (π : Par ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : Par ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  c_ne := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.c_ne m i
    · simp only [Fin.append_right]; exact hc m i
  lam_tendsto := π.lam_tendsto

theorem addNu_nu {ℓ : ℕ} (π : Par ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (addNu π k c' κ' hc).nu m E =
      Fin.append (π.nu m E) (fun i => c' m i * ee (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Par.nu, addNu, Fin.append_left]
  · simp [Par.nu, addNu, Fin.append_right]

theorem adm_addNu {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ} {π : Par ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : Adm T π S)
    (hn : ∀ C : ℝ, EventuallyForAllInSeq S (fun m x => ∀ i,
      ‖c' m i * ee (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    Adm T (addNu π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [addNu_nu]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def tl (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def pad (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem tail_pad (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : tl s (pad s c) = c := by
  funext k; simp [tl, pad]

theorem pad_tail_eq_zeroInitialCoords (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : pad s (tl s u) = zeroInitialCoords s u := by
  funext i; simp only [pad, tl, zeroInitialCoords]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem tail_zeroInitialCoords (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : tl s (zeroInitialCoords s u) = tl s u := by
  funext k; simp [tl, zeroInitialCoords]

theorem tailCoords_smul (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : tl s (a • u) = a • tl s u := rfl

theorem tailCoords_zero (s : ℕ) {N : ℕ} : tl s (0 : Fin N → ℂ) = 0 := rfl

def tlL (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := tl s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def padLinear (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := pad s
  map_add' := by intro a b; funext i; simp only [pad, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [pad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem analyticAt_linearMap_of_finiteDimensional {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem analyticAt_monomial_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [mono_eq]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem analyticAt_pi_of_forall {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def exponentValue {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def valDiffTendsToAtTop {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => exponentValue u m β' - exponentValue u m β) Hy atTop

theorem exponentValue_add {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    exponentValue u m (a + b) = exponentValue u m a + exponentValue u m b := by
  simp [exponentValue, add_mul, Finset.sum_add_distrib]

theorem exponentValue_zero {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : exponentValue u m 0 = 0 := by simp [exponentValue]

theorem isStrictTotalOrder_valDiffTendsToAtTop {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) Hy atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (valDiffTendsToAtTop u) where
  trichotomous a b hab hba := by
    by_contra hne
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply hne; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => exponentValue u m b - exponentValue u m a := by
      funext m; simp [γ, exponentValue, sub_mul, Finset.sum_sub_distrib]
    rcases abs_tendsto_split (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold valDiffTendsToAtTop
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold valDiffTendsToAtTop at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) Hy h
  trans a b c h1 h2 := by
    unfold valDiffTendsToAtTop at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 hm2
    linarith

theorem valDiffTendsToAtTop_add_right {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : valDiffTendsToAtTop u a b) : valDiffTendsToAtTop u (a + c) (b + c) := by
  unfold valDiffTendsToAtTop at *
  refine h.congr fun m => ?_
  rw [exponentValue_add, exponentValue_add]; ring

theorem valDiffTendsToAtTop_zero_of_ne_zero {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop)
    (hlog : ∀ᶠ m in Hy, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    valDiffTendsToAtTop u 0 b := by
  unfold valDiffTendsToAtTop
  obtain ⟨j0, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' Hy ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [hlog, hT.eventually_ge_atTop 1] with m hm hT1
  have hl0 : 0 ≤ Real.log (T m) := Real.log_nonneg hT1
  rw [exponentValue_zero, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (hl0.trans (hm j))
  have h1 : (b j0 : ℝ) * u m j0 ≤ exponentValue u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ j0)
  have h2 : (1 : ℝ) ≤ b j0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m j0 ≤ (b j0 : ℝ) * u m j0 := by nlinarith [hm j0]
  linarith [hm j0]

theorem nu_ne {ℓ : ℕ} (ρ : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.nu m E j ≠ 0 :=
  mul_ne_zero (ρ.c_ne m j) (expTwoPiI_ne_zero₃ _)

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem norm_divideParameters_nu {ℓ : ℕ} (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.divideParameters b hb hlam).nu m E j‖ = ‖π.nu m E j‖ / ‖b m j‖ := by
  simp only [Par.nu, Par.divideParameters, norm_mul, norm_div]; ring

theorem divideParameters_lam_mul_nu {ℓ : ℕ} (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.divideParameters b hb hlam).lam m (Fin.natAdd π.r j) * (π.divideParameters b hb hlam).nu m E j = π.nu m E j := by
  simp only [Par.nu, Par.divideParameters, Fin.append_right]
  field_simp [hb m j]

theorem divideParameters_lam_castAdd {ℓ : ℕ} (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.divideParameters b hb hlam).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [Par.divideParameters, Fin.append_left]

theorem rescale (hF2 : F2) (hDivideParametersRefinement : DivideParametersRefinement) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T Hy atTop) {S : Seq N ℓ} {π : Par ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : Big T S) (hA : Adm T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : Dep A s Φ) :
    ∃ (ρ : Par ℓ) (Φ1 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), Ref ρ π ∧ Adm T ρ S ∧
      AnalyticAt ℂ Φ1 0 ∧ Dep A s Φ1 ∧ (∀ m y, Φ1 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in Hy, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu m (x0 m).2 j‖|) Hy atTop := by
  classical
  have hne := big_nonempty hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in Hy, x0 m ∈ S m := hne.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.nu m (x0 m).2 j‖
  obtain ⟨sh, hsh1, hsh2, hsh3⟩ := hF2 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b Hy (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hsh1 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have hbinv : ∀ᶠ m in Hy, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [hsh2, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨hlam, hRef1, hTPowMemSpanInvariants⟩ := hDivideParametersRefinement N ℓ T hT S π b hb hbt hbinv
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.divideParameters b hb hlam).nu m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [norm_divideParameters_nu, hnb, Real.log_div (norm_ne_zero_iff.mpr (nu_ne π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h00 : ((fun i => (0 : (π.divideParameters b hb hlam).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.divideParameters b hb hlam).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.divideParameters b hb hlam).W N).2.1 j, (0 : (π.divideParameters b hb hlam).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.divideParameters b hb hlam, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, hRef1, hTPowMemSpanInvariants hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.divideParameters b hb hlam).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (analyticAt_pi_of_forall fun i => ?_) (AnalyticAt.prod (analyticAt_pi_of_forall fun j => ?_) ?_)
      · exact analyticAt_linearMap_of_finiteDimensional (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (analyticAt_linearMap_of_finiteDimensional (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (analyticAt_linearMap_of_finiteDimensional (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact analyticAt_linearMap_of_finiteDimensional (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h00
  ·
    have hc : Tendsto (fun w : (π.divideParameters b hb hlam).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.divideParameters b hb hlam).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h00] at this
    have := hc.eventually hD
    unfold Dep
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [Par.arg]
    congr 1
    refine Prod.ext (funext fun i => divideParameters_lam_castAdd π b hb hlam m i) (Prod.ext (funext fun j => ?_) rfl)
    exact divideParameters_lam_mul_nu π b hb hlam m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.divideParameters b hb hlam).nu m (x0 m).2 j‖|) Hy atTop
    simp only [hu]
    exact hsh3 γ hγ

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem core (hF0a : F0a) (hPREP : MonomialPreparation) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop)
    {S : Seq N ℓ} {ρ : Par ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {Φ1 : ρ.W N → ℂ}
    (hBase : Base T S) (hA : Adm T ρ S) (hΦ : AnalyticAt ℂ Φ1 0) (hD : Dep A s Φ1)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in Hy, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu m (x0 m).2 j‖|) Hy atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp Hy (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (kap ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x, Φ1 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tl s (A y.1)) q.1 * mono (ρ.nu m y.2) q.2 *
            U q (ρ.lam m, lp m, tl s (A y.1), ρ.nu m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.nu m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (valDiffTendsToAtTop u) := isStrictTotalOrder_valDiffTendsToAtTop (u := u) hγ
  have hlogu : ∀ᶠ m in Hy, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.nu m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.nu m (x0 m).2 j‖ := norm_pos_iff.mpr (nu_ne ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have hzero : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → valDiffTendsToAtTop u 0 β := fun β hβ => valDiffTendsToAtTop_zero_of_ne_zero hT hlogu hβ
  have hadd : ∀ a b c : Fin ρ.p →₀ ℕ, valDiffTendsToAtTop u a b → valDiffTendsToAtTop u (a + c) (b + c) :=
    fun a b c h => valDiffTendsToAtTop_add_right c h
  obtain ⟨r', β, β', hββ, hrep⟩ :=
    hPREP (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (valDiffTendsToAtTop u) hlt hadd hzero ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.nu m (x0 m).2) (β i) / mono (ρ.nu m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.nu m (x0 m).2) γ‖ = Real.exp (-exponentValue u m γ) := by
    intro m γ
    rw [norm_mono, exponentValue, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.nu m (x0 m).2 j‖ := norm_pos_iff.mpr (nu_ne ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.nu m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have hlp : Tendsto lp Hy (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(exponentValue u m (β i) - exponentValue u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hββ i).1
  have hrel : ∀ m E i, mono (ρ.nu m E) (β i) = lp m i * mono (ρ.nu m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [mono_nu]
    rw [(hββ i).2]
    have h1 := mono_ne (ρ.c_ne m) (β' i)
    have h2 := expTwoPiI_ne_zero₃ (∑ l, ((kap ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => Φ1 (z.1, z.2.2, A.symm (pad s z.2.1))
  have hp0 : pad s (0 : Fin (N - s) → ℂ) = 0 := (padLinear s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (analyticAt_linearMap_of_finiteDimensional (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ padLinear s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (pad s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, hev⟩ := hrep Ψ hΨ
  let π2 := addLam ρ r' lp hlp
  have hA2 : Adm T π2 S := hA
  let Z2 := π2.W N
  let Lz : Z2 → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      tl s (A w.2.2), w.2.1)
  have hLz : Tendsto Lz (𝓝 0) (𝓝 0) := by
    have hcont : Continuous Lz := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : Lz 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show tl s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have hQ1 := hF0a N ℓ T hT S ρ _ hBase hA hD
  have hQ2 := hF0a N ℓ T hT S π2 _ hBase hA2 (hLz.eventually hev)
  refine ⟨r', lp, hlp, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [hQ1, hQ2] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : Lz (π2.arg m y) = (ρ.lam m, lp m, tl s (A y.1), ρ.nu m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have hy3 := hy2 (hrel m y.2)
  rw [hy1]
  change Φ1 (ρ.lam m, ρ.nu m y.2, A.symm (zeroInitialCoords s (A y.1))) = _
  rw [← pad_tail_eq_zeroInitialCoords]
  exact hy3

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem ultra_lim (f : ℕ → ℂ) (h : ∀ᶠ m in Hy, ‖f m‖ ≤ 1) : ∃ c, Tendsto f Hy (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem exp_le_rpow {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) (C : ℝ) :
    ∀ᶠ m in Hy, Real.exp (-LogSquaredSeq T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, LogSquaredSeq]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem sum_equivFin {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem sum_sub_kap {ℓ : ℕ} (κ1 κ2 : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((κ1 - κ2) l : ℚ) : ℂ) * E l = ∑ l, ((κ1 l : ℚ) : ℂ) * E l - ∑ l, ((κ2 l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem exponential_term_eq_monomial_quotient {ℓ : ℕ} (ρ : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β β0 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) β0) *
        ee (∑ l, (((kap ρ.κ β - kap ρ.κ β0) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.nu m E) β / (a0 * mono (ρ.nu m E) β0) := by
  rw [sum_sub_kap, qParamOne_sub, mono_nu, mono_nu]
  have h1 := mono_ne (ρ.c_ne m) β0
  have h2 := expTwoPiI_ne_zero₃ (∑ i, ((kap ρ.κ β0 i : ℚ) : ℂ) * E i)
  field_simp

theorem wall_of {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ} (ρ : Par ℓ) (α α0 : ℕ → ℂ)
    (β β0 : Fin ρ.p →₀ ℕ) (hk : kap ρ.κ β ≠ kap ρ.κ β0) (hα : ∀ᶠ m in Hy, α m ≠ 0)
    (hα0 : ∀ᶠ m in Hy, α0 m ≠ 0)
    (h1 : EventuallyForAllInSeq S (fun m x => ‖α m‖ * ‖mono (ρ.nu m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.nu m x.2) β0‖))
    (h2 : EventuallyForAllInSeq S (fun m x => Real.exp (-LogSquaredSeq T m) * (‖α0 m‖ * ‖mono (ρ.nu m x.2) β0‖) ≤
      ‖α m‖ * ‖mono (ρ.nu m x.2) β‖)) : Wall T S := by
  refine ⟨kap ρ.κ β - kap ρ.κ β0, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 hm2
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) β0‖ with hK0
  have hK1p : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (mono_ne (ρ.c_ne m) β))
  have hK0p : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne (ρ.c_ne m) β0))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.nu m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((kap ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_nu, norm_mul, norm_expTwoPiI₅, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.nu m x.2) β0‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((kap ρ.κ β0 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_nu, norm_mul, norm_expTwoPiI₅, hK0]; ring
  have hm1x := hm1 x hx
  have hm2x := hm2 x hx
  rw [e1, e0] at hm1x hm2x
  set D1 := (∑ i, ((kap ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set D0 := (∑ i, ((kap ρ.κ β0 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((kap ρ.κ β - kap ρ.κ β0) i : ℚ) : ℂ) * x.2 i).im = D1 - D0 := by
    rw [sum_sub_kap, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos hK1p (Real.exp_pos _)) hm1x
  have l2 := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hK0p (Real.exp_pos _))) hm2x
  rw [Real.log_mul hK1p.ne' (Real.exp_pos _).ne', Real.log_mul hK0p.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hK0p (Real.exp_pos _)).ne',
    Real.log_mul hK0p.ne' (Real.exp_pos _).ne', Real.log_mul hK1p.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at l2
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi0 : 0 < 2 * Real.pi := by linarith
  have hLg : 0 ≤ LogSquaredSeq T m := by unfold LogSquaredSeq; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ hpi0.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - D0 - c := by nlinarith
  have h4 : (D1 - D0 - c) * (2 * Real.pi) ≤ LogSquaredSeq T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem line_step (hF0a : F0a) (hPIG : PigeonholeFinite) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop)
    {S : Seq N ℓ} {π : Par ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : Big T S) (hBase : Base T S) (hTow : IsTower T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : Dep A s Φ) (hz : EventuallyForAllInSeq S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (F0 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ F0, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (F0 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ F0, st q ≠ 0)
    (hline : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (pad s c)) = ∑ q ∈ F0, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ Tower T S' (s + 1) := by
  classical
  let Ast := F0.filter (fun q => st q ≠ 0)
  have hAst : Ast.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := Ast.inf' hAst (fun q => deg q.1)
  have hdle : ∀ q ∈ F0, st q ≠ 0 → d ≤ deg q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, hqsA, hqsd⟩ := Finset.exists_mem_eq_inf' hAst (fun q => deg q.1)
  have hqsF : qs ∈ F0 := (Finset.mem_filter.mp hqsA).1
  have hqs0 : st qs ≠ 0 := (Finset.mem_filter.mp hqsA).2
  let Fd := F0.filter (fun q => deg q.1 = d)
  have hqsFd : qs ∈ Fd := Finset.mem_filter.mpr ⟨hqsF, hqsd.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ Fd, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs hqsFd] at h1
    · rw [if_pos rfl] at h1; exact hqs0 h1
    · intro q hq hne
      rw [if_neg]
      intro he
      exact hne (hinj (Finset.mem_filter.mp hq).1 hqsF he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ Fd, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ F0, st q * u ^ (deg q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (pad s c)) = u ^ d * h c u := by
    intro c u
    rw [hline, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mono_smul]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := hdle q hq hs0
      have : u ^ deg q.1 = u ^ d * u ^ (deg q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have hh0 : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases hq1 : deg q.1 = d
    · rw [if_pos hq1, hq1, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg hq1]
      by_cases hlt : deg q.1 < d
      · have : st q = 0 := by
          by_contra hne; exact absurd (hdle q hq hne) (by omega)
        simp [this]
      · have : deg q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ F0, ContinuousAt (fun u : ℂ => st q * u ^ (deg q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have hsm : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 hsm (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum F0 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (pad s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc hev
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [hh0]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (pad s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((hev.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have hexc : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exfalso
    obtain ⟨c, hc⟩ := hexc H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (pad s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, hh0, hd0, pow_zero, one_mul]; exact hc
    exact zero_contra hF0a hT hB hBase hTow.2.1 hΦ.continuousAt h0 hz
  · have hq1 : qs.1 ≠ 0 := by
      intro he
      have : deg qs.1 = 0 := by rw [he]; simp [deg]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp hq1
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have hXH : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := hexc _ hXH
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have hcH : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (pad s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [pad, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (pad s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [pad]
      rw [dif_neg (by omega)]
    exact finish hF0a hPIG hT hB hBase hTow hΦ hD hz hs _ hw0 hw1 (hnz c hcH)

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F.NormP

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem build (hF0a : F0a) (hPIG : PigeonholeFinite) (hF0e : F0e) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T Hy atTop) {S : Seq N ℓ} {π : Par ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : Big T S) (hBase : Base T S)
    (hTow : IsTower T S s π A P) (hz : EventuallyForAllInSeq S (fun m x => Φ (π.arg m x) = 0))
    {ρ : Par ℓ} (hRef : Ref ρ π) (hA : Adm T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (hlp : Tendsto lp Hy (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tl s (A y.1)) q.1 * mono (ρ.nu m y.2) q.2 *
        U q (ρ.lam m, lp m, tl s (A y.1), ρ.nu m y.2)))
    (Ap : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (hApsub : Ap ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (hq0 : q0 ∈ Ap)
    (hAp : ∀ᶠ m in Hy, ∀ q ∈ Ap, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in Hy, ∀ q ∈ Af, q ∉ Ap → a q (ρ.lam m, lp m) = 0)
    (hmax : EventuallyForAllInSeq S (fun m x => ∀ q ∈ Ap, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu m x.2) q0.2‖))
    (hsmall : EventuallyForAllInSeq S (fun m x => ∀ q ∈ Ap, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu m x.2) q.2‖ <
        Real.exp (-LogSquaredSeq T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu m x.2) q0.2‖))) :
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ Tower T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let Aeq := Ap.filter (fun q => q.2 = q0.2)
  let Ane := Ap.filter (fun q => q.2 ≠ q0.2)
  have hne := big_nonempty hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ Aeq then α q m / α q0 m else 0
  have hbd : ∀ q, ∀ᶠ m in Hy, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ Aeq
    · filter_upwards [hmax, hne, hAp] with m hm hm2 hm3
      obtain ⟨x, hx⟩ := hm2
      have hqA := (Finset.mem_filter.mp hq).1
      have hq2 := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q hqA
      rw [hq2] at h1
      have hM : 0 < ‖mono (ρ.nu m x.2) q0.2‖ := norm_pos_iff.mpr (mono_ne (nu_ne ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (ultra_lim (μ q) (hbd q)).choose
  have hst : ∀ q, Tendsto (μ q) Hy (𝓝 (st q)) := fun q => (ultra_lim (μ q) (hbd q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have hqq : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let ll : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto ll Hy (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let Cf : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ Ane then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-LogSquaredSeq T m) : ℝ) : ℂ)
  let Kf : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ Ane then kap ρ.κ q.2 - kap ρ.κ q0.2 else 0
  have hCf : ∀ m q, Cf m q ≠ 0 := by
    intro m q
    simp only [Cf]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (mono_ne (ρ.c_ne m) _) (mono_ne (ρ.c_ne m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let ρ2 := addLam ρ r' lp hlp
  let ρ3 := addLam ρ2 K ll hll
  let πF := addNu ρ3 K (fun m i => Cf m (qq i)) (fun i => Kf (qq i)) (fun m i => hCf m (qq i))
  have hsm : ∀ C : ℝ, EventuallyForAllInSeq S (fun m x => ∀ i : Fin K,
      ‖Cf m (qq i) * ee (∑ l, ((Kf (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [hsmall, hAp, exp_le_rpow hT C] with m hm hm2 hm3 x hx i
    by_cases hi : qq i ∈ Ane
    · have hqA := (Finset.mem_filter.mp hi).1
      have hq2 := (Finset.mem_filter.mp hi).2
      have ha := hm2 _ hqA
      have ha0 := hm2 _ hq0
      have e : Cf m (qq i) * ee (∑ l, ((Kf (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.nu m x.2) (qq i).2 / (α q0 m * mono (ρ.nu m x.2) q0.2) := by
        simp only [Cf, Kf, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact exponential_term_eq_monomial_quotient ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.nu m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne (nu_ne ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ hqA hq2).le.trans (mul_le_mul_of_nonneg_right hm3 hden.le)
    · simp only [Cf, Kf, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖ee 0‖ = 1 := by simp [ee]
      rw [this, mul_one]; exact hm3
  have hAF : Adm T πF S := adm_addNu K _ _ _ (adm_addLam K ll hll (adm_addLam r' lp hlp hA)) hsm
  have cR : ∀ m (y : X N ℓ) (k : Fin ρ.r), (πF.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (ll m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have cL : ∀ m (y : X N ℓ) (k : Fin r'), (πF.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (ll m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have cM : ∀ m (y : X N ℓ) (i : Fin K), (πF.arg m y).1 (Fin.natAdd (ρ.r + r') i) = ll m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (ll m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (πF.arg m y).2.1 (Fin.castAdd K j) = ρ.nu m y.2 j := by
    intro m y j
    show (addNu ρ3 K _ _ _).nu m y.2 (Fin.castAdd K j) = _
    rw [addNu_nu]; exact Fin.append_left (ρ3.nu m y.2) _ j
  have cE : ∀ m (y : X N ℓ) (i : Fin K), (πF.arg m y).2.1 (Fin.natAdd ρ.p i) =
      Cf m (qq i) * ee (∑ l, ((Kf (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (addNu ρ3 K _ _ _).nu m y.2 (Fin.natAdd ρ.p i) = _
    rw [addNu_nu]; exact Fin.append_right (ρ3.nu m y.2) _ i
  have hRefF : Ref πF ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (analyticAt_pi_of_forall fun k => ?_) (analyticAt_pi_of_forall fun j => ?_)
      · exact analyticAt_linearMap_of_finiteDimensional (E := (Fin πF.r → ℂ) × (Fin πF.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact analyticAt_linearMap_of_finiteDimensional (E := (Fin πF.r → ℂ) × (Fin πF.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (cR m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', hTowF, -⟩ := hF0e N ℓ T hT S s πF π A P hTow (f0b_holds ℓ πF ρ π hRefF hRef) hAF
  let coefF : Fin K → πF.W N → ℂ := fun i w =>
    if qq i ∈ Aeq then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ Ane then w.2.1 (Fin.natAdd ρ.p i) else 0
  let Ua : πF.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), tl s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : πF.W N → ℂ := fun w =>
    ∑ i : Fin K, coefF i w * mono (tl s (A w.2.2)) (qq i).1 * U (qq i) (Ua w)
  have hsumq : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => sum_equivFin Af f
  have hlin : AnalyticAt ℂ Ua 0 := by
    refine AnalyticAt.prod (analyticAt_pi_of_forall fun k => ?_) (AnalyticAt.prod (analyticAt_pi_of_forall fun k => ?_)
      (AnalyticAt.prod ?_ (analyticAt_pi_of_forall fun j => ?_)))
    · exact analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
        (tlL s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have hUa0 : Ua 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show tl s (A 0) = 0
    rw [map_zero]; rfl
  have hUa : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (Ua w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (hqq i)).1 hlin hUa0
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : πF.W N => mono (tl s (A w.2.2)) α') 0 := fun α' =>
    analyticAt_monomial_comp (fun k => analyticAt_linearMap_of_finiteDimensional (E := πF.W N) (LinearMap.proj k ∘ₗ tlL s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have hcoef : ∀ i, AnalyticAt ℂ (coefF i) 0 := by
    intro i
    by_cases h1 : qq i ∈ Aeq
    · have : coefF i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [coefF, if_pos h1]
      rw [this]
      exact analyticAt_const.add (analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ Ane
      · have : coefF i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [coefF, if_neg h1, if_pos h2]
        rw [this]
        exact analyticAt_linearMap_of_finiteDimensional (E := πF.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : coefF i = fun _ => 0 := by
          funext w; simp only [coefF, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have hΦ'an : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((hcoef i).mul (hmono _)).mul (hUa i)
  have hΦ'dep : Dep A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (zeroInitialCoords s (A w.2.2)))
    simp only [Φ', Ua, coefF, LinearEquiv.apply_symm_apply, tail_zeroInitialCoords]
  have hKID : EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.nu m y.2) q0.2 * Φ' (πF.arg m y)) := by
    filter_upwards [hID, hAp, hAn] with m hm hm1 hm2 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have hUa_eq : Ua (πF.arg m y) = (ρ.lam m, lp m, tl s (A y.1), ρ.nu m y.2) :=
      Prod.ext (funext fun k => cR m y k) (Prod.ext (funext fun k => cL m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have homologyCoefficientChange_eq : ∀ i, coefF i (πF.arg m y) = (if qq i ∈ Aeq then μ (qq i) m else
        if qq i ∈ Ane then Cf m (qq i) * ee (∑ l, ((Kf (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [coefF, cM, cE, ll]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, coefF i (πF.arg m y) * mono (tl s (A y.1)) (qq i).1 *
      U (qq i) (Ua (πF.arg m y))
    simp only [homologyCoefficientChange_eq, hUa_eq]
    rw [← hsumq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 hq0
    have hM0 : mono (ρ.nu m y.2) q0.2 ≠ 0 := mono_ne (nu_ne ρ m _) _
    by_cases h1 : qq i ∈ Aeq
    · have hq2 := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [hq2]
      field_simp
    · by_cases h2 : qq i ∈ Ane
      · have hqA := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ hqA
        simp only [if_neg h1, if_pos h2]
        have e : Cf m (qq i) * ee (∑ l, ((Kf (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.nu m y.2) (qq i).2 / (α q0 m * mono (ρ.nu m y.2) q0.2) := by
          simp only [Cf, Kf, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact exponential_term_eq_monomial_quotient ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ Ap := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := hm2 _ (hqq i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : EventuallyForAllInSeq S (fun m x => Φ' (πF.arg m x) = 0) := by
    filter_upwards [hKID, hz, hAp] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have hne0 : α q0 m * mono (ρ.nu m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 hq0) (mono_ne (nu_ne ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left hne0
  have hAeqAf : Af.filter (fun q => q ∈ Aeq) = Aeq := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans hApsub)]
  have hline : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (pad s c)) =
      ∑ q ∈ Aeq, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have htl : tl s (A (u • A.symm (pad s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, tailCoords_smul, tail_pad]
    have hUa' : Ua (0, 0, u • A.symm (pad s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin πF.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin πF.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        tl s (A (u • A.symm (pad s c))), fun j => (0 : Fin πF.p → ℂ) (Fin.castAdd K j))) = _
      rw [htl]; rfl
    have hz1 : ∀ j, ((0, 0, u • A.symm (pad s c)) : πF.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (pad s c)) : πF.W N).2.1 j = 0 := fun j => rfl
    rw [← hAeqAf, Finset.sum_filter, ← hsumq]
    show ∑ i : Fin K, coefF i (0, 0, u • A.symm (pad s c)) *
      mono (tl s (A (u • A.symm (pad s c)))) (qq i).1 * U (qq i) (Ua (0, 0, u • A.symm (pad s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htl, hUa']
    by_cases h1 : qq i ∈ Aeq
    · simp only [coefF, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ Ane
      · simp only [coefF, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [coefF, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ Aeq, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have hqAf : q ∈ Af := hApsub (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q hqAf).1.continuousAt hc.continuousAt rfl, (hU q hqAf).2⟩
  have hinj : Set.InjOn Prod.fst (Aeq : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have hq0eq : q0 ∈ Aeq := Finset.mem_filter.mpr ⟨hq0, rfl⟩
  have hst0 : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[Hy] fun _ => (1 : ℂ) := by
      filter_upwards [hAp] with m hm
      simp only [μ, if_pos hq0eq]
      exact div_self (hm q0 hq0)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact line_step hF0a hPIG hT hB hBase hTowF hΦ'an hΦ'dep hzero' Aeq st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, hq0eq, by rw [hst0]; exact one_ne_zero⟩ hline

end

end ZilberPinkModular.F.NormP

namespace ZilberPinkModular.F

noncomputable section

open Filter Topology ZilberPinkModular.F.NormP

theorem towerNormStatement_of (hF2 : F2) (hF0a : F0a) (hF0e : F0e) (hDivideParametersRefinement : DivideParametersRefinement) (hPIG : PigeonholeFinite) : TowerNormStatement := by
  intro hSeams N ℓ s T hT S π A P Φ hB hBase hTow hΦ hD hOn
  classical
  obtain ⟨-, hPREP, -, -⟩ := hSeams
  obtain ⟨ρ, Φ1, x0, hRef, hA, hΦ1, hD1, hΦ1eq, hx0, hγ⟩ :=
    rescale hF2 hDivideParametersRefinement hT hB hTow.2.1 hΦ hD
  obtain ⟨r', lp, hlp, Af, a, U, hinj, hU, hID1⟩ := core hF0a hPREP hT hBase hA hΦ1 hD1 x0 hx0 hγ
  have hID : EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tl s (A y.1)) q.1 * mono (ρ.nu m y.2) q.2 *
        U q (ρ.lam m, lp m, tl s (A y.1), ρ.nu m y.2)) := by
    filter_upwards [hID1] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← hΦ1eq]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let Ap := Af.filter (fun q => ∀ᶠ m in Hy, α q m ≠ 0)
  have hAp : ∀ᶠ m in Hy, ∀ q ∈ Ap, α q m ≠ 0 :=
    (Filter.eventually_all_finset Ap).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in Hy, ∀ q ∈ Af, q ∉ Ap → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ Ap
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in Hy, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have hApne : Ap.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hall : ∀ᶠ m in Hy, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hOn.and hID).and hall).and (big_nonempty hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.nu m x.2) q.2‖
  let F1 : {q // q ∈ Ap} → Seq N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ Ap, σ m x q ≤ σ m x i.1)
  have hcov1 : ∀ᶠ m in Hy, ∀ x ∈ S m, ∃ i, x ∈ F1 i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, hq0, hmax⟩ := Finset.exists_max_image Ap (σ m x) hApne
    exact ⟨⟨q0, hq0⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, hq0⟩, S1, hS1, hB1, hS1F⟩ := hPIG (X N ℓ) T hT S {q // q ∈ Ap} F1 hB hcov1
  have hmax1 : EventuallyForAllInSeq S1 (fun m x => ∀ q ∈ Ap, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hS1F m hx)).2
  let F2' : Option {q // q ∈ Ap} → Seq N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ Ap, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-LogSquaredSeq T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-LogSquaredSeq T m) * σ m x q0 ≤ σ m x i.1)
  have hcov2 : ∀ᶠ m in Hy, ∀ x ∈ S1 m, ∃ o, x ∈ F2' o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ Ap, q.2 ≠ q0.2 ∧ Real.exp (-LogSquaredSeq T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, S2, hS2, hB2, hS2F⟩ := hPIG (X N ℓ) T hT S1 (Option {q // q ∈ Ap}) F2' hB1 hcov2
  have hsub : IsSubsequenceOfSets S2 S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨S2, hsub, hB2, Or.inl ?_⟩
    have hi : EventuallyForAllInSeq S2 (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-LogSquaredSeq T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hS2F m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (big_nonempty hT hB2).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (hS2F m hx)).2.1
    have hk : kap ρ.κ i.1.2 ≠ kap ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) hq0, rfl⟩ heq)
    exact wall_of ρ (α i.1) (α q0) i.1.2 q0.2 hk (hAp.mono fun m hm => hm _ i.2)
      (hAp.mono fun m hm => hm _ hq0)
      (on_mono (on_sub hmax1 hS2) fun m x h => h _ i.2)
      (on_mono hi fun m x h => h.2)
  | none =>
    have hsmall : EventuallyForAllInSeq S2 (fun m x => ∀ q ∈ Ap, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-LogSquaredSeq T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hS2F m hx)).2
    obtain ⟨η, hη, hBη⟩ := hBase
    have hTow2 : IsTower T S2 s π A P := ⟨hTow.1, fun C => on_sub (hTow.2.1 C) hsub,
      fun j => ⟨(hTow.2.2 j).1, (hTow.2.2 j).2.1, (hTow.2.2 j).2.2.1,
        on_sub (hTow.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨S3, h3, hB3, hT3⟩ := build hF0a hPIG hF0e hT hB2 ⟨η, hη, on_sub hBη hsub⟩ hTow2
      (on_mono (on_sub hOn hsub) fun m x h => h.1) hRef (fun C => on_sub (hA C) hsub) hlp hU
      (on_sub hID hsub) Ap (Finset.filter_subset _ _) q0 hq0 hAp hAn (on_sub hmax1 hS2) hsmall
    exact ⟨S3, fun m => (h3 m).trans (hsub m), hB3, Or.inr hT3⟩

end

end ZilberPinkModular.F
