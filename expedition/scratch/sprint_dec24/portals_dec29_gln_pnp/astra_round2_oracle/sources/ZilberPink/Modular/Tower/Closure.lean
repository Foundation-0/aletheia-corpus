import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.F1Closure

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem exists_lim (ρ : ℕ → ℂ) (h : ∀ᶠ m in Hy, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ Hy (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def p0 (ℓ : ℕ) : Par ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  c_ne := fun _ j => j.elim0
  lam_tendsto := tendsto_const_nhds

theorem adm_p0 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ) :
    Adm T (p0 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def coordT {ℓ : ℕ} (π : Par ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def jn {ℓ : ℕ} (π₁ π₂ : Par ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ Hy (𝓝 0)) : Par ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  c_ne m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.c_ne m i
    | right i => simpa [Fin.append_right] using π₂.c_ne m i
  lam_tendsto := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.lam_tendsto i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.lam_tendsto i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : Par ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ Hy (𝓝 0))

theorem jn_nu_castAdd (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (jn π₁ π₂ μ hμ).nu m E (Fin.castAdd π₂.p j) = π₁.nu m E j := by
  simp [Par.nu, jn, Fin.append_left]

theorem jn_nu_natAdd (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (jn π₁ π₂ μ hμ).nu m E (Fin.natAdd π₁.p j) = π₂.nu m E j := by
  simp [Par.nu, jn, Fin.append_right]

theorem admissible_join (T : ℕ → ℝ) (S : Seq N ℓ) (h₁ : Adm T π₁ S) (h₂ : Adm T π₂ S) :
    Adm T (jn π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [jn_nu_castAdd]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [jn_nu_natAdd]; exact (norm_le_pi_norm _ j).trans b

def pr₁ : (jn π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pr₂ : (jn π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pr₀ : (jn π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem pr₁_arg (m : ℕ) (y : X N ℓ) :
    pr₁ π₁ π₂ μ hμ ((jn π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [pr₁, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Par.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [jn, Fin.append_left]
  · funext j
    exact jn_nu_castAdd π₁ π₂ μ hμ m y.2 j

theorem pr₂_arg (m : ℕ) (y : X N ℓ) :
    pr₂ π₁ π₂ μ hμ ((jn π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [pr₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Par.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [jn, Fin.append_left, Fin.append_right]
  · funext j
    exact jn_nu_natAdd π₁ π₂ μ hμ m y.2 j

theorem pr₀_arg (m : ℕ) (y : X N ℓ) :
    pr₀ π₁ π₂ μ hμ ((jn π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [pr₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Par.arg]
  simp [jn, Fin.append_right]

theorem analyticAt_comp_join_left {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (jn π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem analyticAt_comp_join_right {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (jn π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem F1e_holds : ZilberPinkModular.F.F1e := by
  intro N ℓ T hT S
  refine ⟨⟨p0 ℓ, fun _ => 1, adm_p0 T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨p0 ℓ, coordT (p0 ℓ) N i, adm_p0 T hT S, (coordT (p0 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [coordT, Par.arg]

theorem F1c_holds : ZilberPinkModular.F.F1c := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, hOn⟩
  by_cases h0 : ∀ᶠ m in Hy, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have hne : ∀ᶠ m in Hy, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [hne, hOn] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem F1b_holds : ZilberPinkModular.F.F1b := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hγ₁, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hγ₂, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) Hy (𝓝 0) := tendsto_const_nhds
  refine ⟨jn π₁ π₂ _ hμ, fun w => Φ₁ (pr₁ π₁ π₂ _ hμ w) * Φ₂ (pr₂ π₁ π₂ _ hμ w),
    admissible_join π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAt_comp_join_left π₁ π₂ _ hμ hΦ₁ _).mul (analyticAt_comp_join_right π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (hγ₁ m) (hγ₂ m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [pr₁_arg, pr₂_arg] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem inF_add_of_norm_div_le_one {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : Par ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : Par ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : Adm T π₁ S) (hA₂ : Adm T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (hγ₁ : ∀ m, γ₁ m ≠ 0)
    (hf : EventuallyForAllInSeq S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : EventuallyForAllInSeq S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in Hy, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    InF T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := exists_lim _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) Hy (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨jn π₁ π₂ _ hμ, fun w => Φ₁ (pr₁ π₁ π₂ _ hμ w) +
      (st + pr₀ π₁ π₂ _ hμ w) * Φ₂ (pr₂ π₁ π₂ _ hμ w),
    admissible_join π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAt_comp_join_left π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((pr₀ π₁ π₂ _ hμ).analyticAt 0)).mul
      (analyticAt_comp_join_right π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, hγ₁, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [pr₁_arg, pr₂_arg, pr₀_arg] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [hγ₁ m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem F1a_holds : ZilberPinkModular.F.F1a := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hγ₁, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hγ₂, hg⟩
  by_cases hle : ∀ᶠ m in Hy, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact inF_add_of_norm_div_le_one T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ hγ₁ hf hg hle
  · have hgt : ∀ᶠ m in Hy, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in Hy, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact inF_add_of_norm_div_le_one T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ hγ₂ hg hf hle'

def dd {ℓ : ℕ} (π : Par ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def nuScalingLinearMap {ℓ : ℕ} (π : Par ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * dd π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem hasFDerivAt_nu_j {ℓ : ℕ} (π : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem hasFDerivAt_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.nu m y.2 j * dd π v.2 j, v.1) := by
  have hnu := hasFDerivAt_pi.2 (hasFDerivAt_nu_j π m y.2)
  have hnu' : HasFDerivAt (π.nu m) _ y.2 :=
    hnu.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((hnu'.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [Par.nu, ee, dd]
  ring

theorem continuous_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_arg π m y 0
    exact hL.continuousAt

theorem arg_small {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ) (π : Par ℓ)
    (hB : Base T S) (hA : Adm T π S) (ε : ℝ) (hε : 0 < ε) :
    EventuallyForAllInSeq S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in Hy, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in Hy, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in Hy, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.lam_tendsto) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [Par.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem vec_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + nuScalingLinearMap π N v.2 (π.arg m y) =
      (0, fun j => π.nu m y.2 j * dd π v.2 j, v.1) := by
  ext <;> simp [nuScalingLinearMap, Par.arg]

theorem analyticAt_fderiv_nuScalingLinearMap {N ℓ : ℕ} (π : Par ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + nuScalingLinearMap π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((nuScalingLinearMap π N v.2).analyticAt 0)))

theorem F1d_holds : ZilberPinkModular.F.F1d := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, hOn⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + nuScalingLinearMap π N v.2 w), hA,
    analyticAt_fderiv_nuScalingLinearMap π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [hOn, arg_small T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuous_arg π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_arg π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, vec_arg, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    hLv, smul_eq_mul]

end

end ZilberPinkModular.F.F1Closure
