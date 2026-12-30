module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.DoublingStep

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.AbcNumberFields.LiftsT.atSize_mono {s : Sc} {𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.LiftsT.transport
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) x (y : A.M.F) (L : NameSampleSpace → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ ShiftLe (x p) (FZ (𝒮 p).W)) → s.Del n C₀ ≤ z → HasSize s.J z L → IsRat d y ((AbcNumberFields.LiftsT.tt s) + 1) D →
    AbcNumberFields.LiftsT.IsLift 𝒮 ς e y x L → ς ≤ ε → e + s.ti 1 ≤ ε → AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε D := by
  filter_upwards [AbcNumberFields.LiftsT.lift_near (A := A) (n := n) h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega)]
    with s near fit 𝒮 x y L z ς e ε D hx hz hL hy hl hς he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (near 𝒮 ς e _ x _ L' hx (fit z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.loc g)).mono hς he⟩
theorem _root_.AbcNumberFields.LiftsT.remove_Y (C₁ : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 30 * C₁ + 79 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : NameSampleSpace → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.Del n C₀ ≤ z → HasSize s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (Most ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).inc (u p)) ≤ e) →
    (∀ p E, Hat s E L → dist (prZ L (u p)) ((𝒮 p).T.TowerInterpolant j α E) ≤ s.ti 1) →
    ς + s.ti 1 ≤ ε → e + 4 * s.ti 1 ≤ ε → ε ≤ 1 / 2 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', eqn1, hproj⟩ := AbcNumberFields.LiftsT.op_proj (n := n) hA h₀ (C₁ + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj,
    AbcNumberFields.LiftsT.eventually_exists_isRat_isLift_clip_atScale (n := n) hA h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.transport (n := n) hA h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale n 0 1 (AbcNumberFields.LiftsT.T_self (n : ℝ)),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s hproj hclip htr fit ⟨_, er, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL hrat hD near hu hς he hε
  clear hbe0 eqn1
  have ti : s.ti (C₁ + 1) ≤ s.ti 1 := anti (by omega)
  have hw₀ : 0 ≤ wd (AbcNumberFields.LiftsT.eta s) := by linarith [hw.wd_ge, hw.pos]
  obtain ⟨w', hrat', -, hred⟩ := hproj 𝒮 L w _ D u hL.loc hrat (pow_le_pow_right₀ hl (by omega)) hD
  have lift : AbcNumberFields.LiftsT.IsLift 𝒮 (ς + s.ti 1) (e + 2 * s.ti 1) w' (fun p => (𝒮 p).T.TowerInterpolant j α) L :=
    (near.and hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).inc_dist] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).inc (prZ L (u p))) ((𝒮 p).inc ((𝒮 p).T.TowerInterpolant j α E))]
  have unit : √(n * wd (AbcNumberFields.LiftsT.eta s)) ≤ 1 := by
    have h₁ : (AbcNumberFields.LiftsT.er s) 1 ≤ 1 := by simpa [AbcNumberFields.LiftsT.er] using er (Nat.zero_le 1)
    have h₂ : n * wd (AbcNumberFields.LiftsT.eta s) ≤ n * (AbcNumberFields.LiftsT.er s) 2 := by gcongr; exact hw.wd_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hclip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.mix_nrm j hj α hα E hE).1,
    (norm_interpolation_le _ hj hα hw₀ hE).trans unit, ((isNormalPoint_Ga _ hj hα).inN E hE).mean⟩) (fit z L hz hL) (by linarith)
    (by linarith [pos 1]) hrat' lift
  exact htr 𝒮 _ y L z _ _ ε _ (fun p => ⟨(isNormalPoint_Ga _ hj hα).eqv, Ga_le_FZ _ hj hα⟩) hz hL hy hlift hς (by linarith)
theorem _root_.AbcNumberFields.LiftsT.double (C₁ : ℝ) (κ : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : κ + 6 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (AbcNumberFields.LiftsT.tt s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) (z / 2 + s.Del n C₀) ε₁ D₁ →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floorExpHalf z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(wd (AbcNumberFields.LiftsT.eta s)) / (16 * √n * √(AbcNumberFields.LiftsT.tt s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k + (AbcNumberFields.LiftsT.er s) (κ + 5))
      (D₁ + D₂ + (AbcNumberFields.LiftsT.slope s) * Real.log (floorExpHalf z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, eqn1, exists_place_above₆⟩ := AbcNumberFields.LiftsT.exists_fibre (n := n) hA h₀ C₁ κ (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨c₂, eqn2, hrem⟩ := AbcNumberFields.LiftsT.remove_Y (n := n) hA h₀ 4 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [exists_place_above₆,
    hrem,
    AbcNumberFields.LiftsT.dbl_vars n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.dbl_loc n h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.budget_eventually_total_error_bounds_atScale (n := n) hn κ (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_sqrt_wd,
    AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.ev_slope,
    AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 16 (κ + 5) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_lam 2 κ (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J 2 c₁ (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J (2 * C₁) 1 (AbcNumberFields.LiftsT.T_2 C₁) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_t 8 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_primeCount_pos_atScale h₀]
    with s exists_place_above₆ hrem hvars hloc fit ⟨hΔ, _⟩ ⟨budget, _⟩ ⟨_, hsw⟩ hw ⟨_, slope⟩ hti ⟨_, er, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htl, hlJ⟩ ht hnP 𝒮 j k hj hk hkt α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hD₁ hD₂
  clear hal0 eqn1 eqn2
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJ : 8 ≤ s.J := ht.trans (htl.trans hlJ)
  obtain ⟨hQ, -, hlog⟩ := log_floor_exp_half_bounds (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have sX := hasSize_sized (J := s.J) (z := z / 2 + s.Del n C₀) (by linarith) (by linarith) 0
  have sY := hasSize_sized (J := s.J) (z := z - Real.log (floorExpHalf z)) (by linarith) (by linarith) 1
  obtain ⟨sL, hg, hE'⟩ := hvars z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (node k v) (by
    simpa [node] using (Nat.cast_le.2 v.2.le).trans (hkt.trans hκ))
  choose E' hE' using hE'
  choose E₁ E₂ unif near hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.TowerInterpolant j (α - 1 / k)) ((𝒮 p).T.TowerInterpolant j (1 / k)) _ _
    (floorExpHalf z) (E' p) (isNormalPoint_Ga _ hj m₁) (isNormalPoint_Ga _ hj m₂) (Ga_le_FZ _ hj m₁) (Ga_le_FZ _ hj m₂) sX.loc sY.loc
    (fit z _ (by linarith) sL) (hE' p).1 (hE' p).2.1 (hE' p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ sX
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, hrat, hred⟩ := exists_place_above₆ 𝒮 j k (floorExpHalf z) α ε₁ ε₂ D₁ D₂ ⟨_, _, sX.loc, sY.loc, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    unif, fun p v => hat_shift (by linarith) (unif p) (near p) (hg v)⟩ hj hk hkt hQ (by linarith) hα hα' hε hD₁ hD₂
  have hw₁ : 0 ≤ 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k := by have := hw.pos; positivity
  refine AbcNumberFields.LiftsT.atSize_mono (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) sL hrat ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [pow_add_pow_le (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (AbcNumberFields.LiftsT.slope s) * Real.log (floorExpHalf z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (AbcNumberFields.LiftsT.tt s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (AbcNumberFields.LiftsT.er s) (κ + 5) ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ := by simpa [AbcNumberFields.LiftsT.er] using er (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (share_nonneg l₁ hnP) (share_nonneg l₂ hnP))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hsw.trans inv, by linarith]
    linarith
end AbcFoundations.JetTheory.Double
