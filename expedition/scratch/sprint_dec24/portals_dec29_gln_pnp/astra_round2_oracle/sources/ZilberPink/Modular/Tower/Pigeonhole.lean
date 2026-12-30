import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.PigeonholeHelpers

noncomputable section

open Filter Topology

theorem analyticAt_lin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := hadd, map_smul' := fun c y => hsmul c y } : E →ₗ[ℂ] F)).analyticAt x

theorem fderiv_eq_deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem tendsto_rpow_small {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in Hy, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem lam_small {ℓ : ℕ} (π : Par ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in Hy, ‖π.lam m‖ < ε := by
  have := π.lam_tendsto.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem nu_small {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T Hy atTop) {S : Seq N ℓ} {π : Par ℓ}
    (hA : Adm T π S) {ε : ℝ} (hε : 0 < ε) : EventuallyForAllInSeq S (fun m x => ‖π.nu m x.2‖ < ε) := by
  filter_upwards [hA 1, tendsto_rpow_small hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuous_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold Par.arg Par.nu ee
  fun_prop

def liftParameterMap {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem analyticAt_liftParameterMap {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (liftParameterMap R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem liftParameterMap_zero_params {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hR0 : R 0 = 0)
    (v : Fin N → ℂ) : liftParameterMap R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h00 : R (0, 0) = 0 := hR0
  simp [liftParameterMap, h00]

theorem liftParameterMap_zero {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hR0 : R 0 = 0) :
    liftParameterMap (N := N) R 0 = 0 := by
  exact liftParameterMap_zero_params (N := N) hR0 0

theorem liftParameterMap_add_smul {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    liftParameterMap R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      liftParameterMap R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [liftParameterMap]

theorem liftParameterMap_arg {N ℓ : ℕ} {π' π : Par ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.nu m E) = R (π'.lam m, π'.nu m E)) (y : X N ℓ) :
    liftParameterMap R (π'.arg m y) = π.arg m y := by
  simp only [liftParameterMap, Par.arg]
  rw [← hm y.2]

def app {ℓ : ℕ} (π₁ π₂ : Par ℓ) : Par ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  c_ne m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.c_ne m i
    · rw [Fin.append_right]; exact π₂.c_ne m i
  lam_tendsto := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) Hy (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.lam_tendsto i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.lam_tendsto i

variable {ℓ : ℕ}

theorem app_lam_left (π₁ π₂ : Par ℓ) (m : ℕ) (i : Fin π₁.r) :
    (app π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem app_lam_right (π₁ π₂ : Par ℓ) (m : ℕ) (i : Fin π₂.r) :
    (app π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem app_c_right (π₁ π₂ : Par ℓ) (m : ℕ) (i : Fin π₂.p) :
    (app π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem app_κ_right (π₁ π₂ : Par ℓ) (i : Fin π₂.p) :
    (app π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem app_nu_left (π₁ π₂ : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (app π₁ π₂).nu m E (Fin.castAdd π₂.p j) = π₁.nu m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      ee (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem app_nu_right (π₁ π₂ : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (app π₁ π₂).nu m E (Fin.natAdd π₁.p j) = π₂.nu m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      ee (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem refines_append_left (π₁ π₂ : Par ℓ) : Ref (app π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    analyticAt_lin _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (app_lam_left π₁ π₂ m i).symm)
    (funext fun j => (app_nu_left π₁ π₂ m E j).symm)

theorem refines_append_right (π₁ π₂ : Par ℓ) : Ref (app π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    analyticAt_lin _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (app_lam_right π₁ π₂ m i).symm)
    (funext fun j => (app_nu_right π₁ π₂ m E j).symm)

theorem adm_app {N : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ} {π₁ π₂ : Par ℓ} (h₁ : Adm T π₁ S)
    (h₂ : ∀ C : ℝ, EventuallyForAllInSeq S (fun m x => ∀ j, ‖π₂.nu m x.2 j‖ ≤ T m ^ (-C))) :
    Adm T (app π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(app π₁ π₂).nu m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [app_nu_left]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [app_nu_right]; exact hm₂ x hx i

theorem F0a_holds : ZilberPinkModular.F.F0a := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, hQε⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hBη⟩ := hB
  filter_upwards [lam_small π hε, nu_small hT hA hε, tendsto_rpow_small hT hη hε, hBη]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.nu m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuous_arg π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => hQε _ hy

theorem F0b_holds : ZilberPinkModular.F.F0b := ZilberPinkModular.F.f0b_holds

theorem F0c_holds : ZilberPinkModular.F.F0c := by
  intro N ℓ T S π₁ π₂
  refine ⟨app π₁ π₂, refines_append_left π₁ π₂, refines_append_right π₁ π₂, fun h₁ h₂ => adm_app h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem F0d_holds : ZilberPinkModular.F.F0d := by
  intro N ℓ S π' π Φ f ⟨R, hR, hR0, hRm⟩ ⟨hΦ, γ, hγ, hOn⟩
  refine ⟨fun w => Φ (liftParameterMap R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (analyticAt_liftParameterMap hR) (liftParameterMap_zero hR0)
  · filter_upwards [hOn, hRm] with m hm hmR x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, liftParameterMap_arg hmR y]

theorem F0e_holds : ZilberPinkModular.F.F0e := by
  intro N ℓ T hT S s π' π A P ⟨hsN, hAdm, hP⟩ ⟨R, hR, hR0, hRm⟩ hA'
  have hRan : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, hRε⟩ := Metric.eventually_nhds_iff_ball.1 hRan
  have hsmall : EventuallyForAllInSeq S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.nu m x.2)) := by
    filter_upwards [lam_small π' hε, nu_small hT hA' hε] with m h1 h2 x hx
    apply hRε
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (liftParameterMap (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (analyticAt_liftParameterMap (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [liftParameterMap_zero hR0] at this
  refine ⟨fun j w => P j (liftParameterMap R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, hDep, hnd, hOnj⟩ := hP j
    refine ⟨hPa.comp_of_eq (analyticAt_liftParameterMap hR) (liftParameterMap_zero hR0),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually hDep).mono fun w hw => hw
    · have hfun : (fun u : ℂ => P j (liftParameterMap R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (ej N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (ej N j)) :=
        funext fun u => by rw [liftParameterMap_zero_params hR0]
      show ¬ ((fun u : ℂ => P j (liftParameterMap R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (ej N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [hfun]; exact hnd
    · filter_upwards [hOnj, hRm, hsmall] with m hm hmR hmA x hx
      obtain ⟨hz, hne⟩ := hm x hx
      have harg := liftParameterMap_arg (N := N) hmR x
      refine ⟨by show P j (liftParameterMap R (π'.arg m x)) = 0; rw [harg]; exact hz, ?_⟩
      have hPd : DifferentiableAt ℂ (P j) (liftParameterMap R (π'.arg m x)) := by
        rw [harg]
        by_contra hd
        exact hne (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (liftParameterMap (N := N) R) (π'.arg m x) :=
        (analyticAt_liftParameterMap (hmA x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (liftParameterMap R w)) (π'.arg m x) := hPd.comp _ hgd
      rw [fderiv_eq_deriv_line hd]
      have hl : (fun u : ℂ => P j (liftParameterMap R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (ej N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (ej N j))) :=
        funext fun u => by rw [liftParameterMap_add_smul, harg]
      rw [hl, ← fderiv_eq_deriv_line (by rw [← harg]; exact hPd)]
      exact hne
  · filter_upwards [hRm] with m hmR
    ext y
    simp only [TowerCommonZeros, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [liftParameterMap_arg hmR y]

theorem F0f_holds : ZilberPinkModular.F.F0f := by
  intro N ℓ T S π k μ hμ
  let π₂ : Par ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨app π π₂, refines_append_left π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => app_lam_right π π₂ m i⟩,
    fun h => adm_app h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem F0g_holds : ZilberPinkModular.F.F0g := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : Par ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨app π π₂, refines_append_left π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨app_κ_right π π₂ i, fun m => app_c_right π π₂ m i⟩⟩,
    fun h hnew => adm_app h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem F0h_holds : ZilberPinkModular.F.F0h := by
  intro ℓ π j b hb hbt
  let π₂ : Par ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.c_ne m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨app π π₂, refines_append_left π π₂, ⟨Fin.natAdd π.r 0, fun m => app_lam_right π π₂ m 0⟩,
    Fin.natAdd π.p 0, app_κ_right π π₂ 0, fun m => app_c_right π π₂ m 0⟩


theorem divideParameters_lam (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) (m : ℕ) :
    (π.divideParameters b hb hlam).lam m = Fin.append (π.lam m) (b m) := rfl

theorem divideParameters_nu (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.divideParameters b hb hlam).nu m E j = π.nu m E j / b m j := by
  show π.c m j / b m j * ee (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * ee (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_append_lam (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b Hy (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) Hy (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.lam_tendsto i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def refinementMulMap (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem analyticAt_refinementMulMap (r p : ℕ) : AnalyticAt ℂ (refinementMulMap r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    analyticAt_lin _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      analyticAt_lin _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      analyticAt_lin _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem refinementMulMap_zero (r p : ℕ) : refinementMulMap r p 0 = 0 := by
  ext i <;> simp [refinementMulMap]

theorem divideParametersRefinement_holds : ZilberPinkModular.F.DivideParametersRefinement := by
  intro N ℓ T hT S π b hb hbt hbT
  have hlam := tendsto_append_lam π b hbt
  refine ⟨hlam, ⟨refinementMulMap π.r π.p, analyticAt_refinementMulMap π.r π.p, refinementMulMap_zero π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.divideParameters b hb hlam).lam m (Fin.castAdd π.p i)
      rw [divideParameters_lam, Fin.append_left]
    · show π.nu m E j = (π.divideParameters b hb hlam).lam m (Fin.natAdd π.r j) * (π.divideParameters b hb hlam).nu m E j
      rw [divideParameters_lam, Fin.append_right, divideParameters_nu, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), hbT, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.divideParameters b hb hlam).nu m x.2 j = π.nu m x.2 j / b m j from divideParameters_nu π b hb hlam m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace PartitionBounds

theorem exists_part {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨B0, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨B0, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', hyB'⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, hyB'⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem half_bound {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem nonempty_of_rpow {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end PartitionBounds

theorem pigeonholeFinite_holds : ZilberPinkModular.F.PigeonholeFinite := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, hSη⟩ := hS
  have hpow : Tendsto (fun m => T m ^ (η / 2)) Hy atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have hev : ∀ᶠ m in Hy, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hpow.eventually_ge_atTop (Fintype.card ι : ℝ),
      hSη, hcov] with m hm hn hSm hcm
    have hne : (S m).Nonempty := PartitionBounds.nonempty_of_rpow hm hSm
    obtain ⟨B, hB, hc⟩ := PartitionBounds.exists_part (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := hcm x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, PartitionBounds.half_bound hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := hSm
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset hev ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem pigeonholeCover_holds : ZilberPinkModular.F.PigeonholeCover := by
  classical
  intro α T hT S η hη hS cov hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ cov m, x ∈ B') → (S m).Nonempty →
      B ∈ cov m ∧ (S m).card ≤ (cov m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ cov m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := PartitionBounds.exists_part (S m) (cov m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose Bf hBf using hex
  have key : ∀ᶠ m in Hy, Bf m ∈ cov m ∧ T m ^ (η / 2) ≤ ((S m ∩ Bf m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm hSm hcm
    obtain ⟨hB, hc⟩ := hBf m hcm.2 (PartitionBounds.nonempty_of_rpow hm hSm)
    refine ⟨hB, PartitionBounds.half_bound hm (Nat.cast_nonneg _) hcm.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := hSm
      _ ≤ (((cov m).card * (S m ∩ Bf m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((cov m).card : ℝ) * ((S m ∩ Bf m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ Bf m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨Bf m, hm.1, Finset.inter_subset_right⟩⟩

end ZilberPinkModular.F.PigeonholeHelpers
