import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem norm_ofReal_mul_lt {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem ofReal_mul_mem_ball {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_ofReal_mul_lt hr ht).trans_le hr1

private theorem hol_rescale {κ : Type} {f : ℂ → κ → ℂ} (hf : Hol f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Hol fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => ofReal_mul_mem_ball hr hr1 ht)

private theorem rkLe_rescale {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : RkLe n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : RkLe n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (ofReal_mul_mem_ball hr hr1 ht)⟩

private theorem arc_rescale {τ : ℂ → Pt g} (hτ : Arc τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Arc fun t => τ ((r : ℂ) * t) := by
  obtain ⟨hhol, hs, t₁, ht₁, hne⟩ := hτ
  refine ⟨hol_rescale (f := ent τ) hhol hr hr1, fun t ht => hs _ (ofReal_mul_mem_ball hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply hne
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (hhol (a, b)).analyticOnNhd Metric.isOpen_ball
  have hev : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) hev ht₁

private theorem differentiableOn_thetaNull_comp {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → Pt g} (hτ : Hol (ent τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegel g) (i : LevelCharacteristic g M) :
    DifferentiableOn ℂ (fun t => thetaNull₂ M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.hol i).comp h1 (fun t ht => hs t ht)

private theorem differentiableOn_form_comp {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → Pt g} (hτ : Hol (ent τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegel g) {f : Pt g → ℂ} (hf : f ∈ F.fm (thetaNull₂ M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := differentiableOn_thetaNull_comp hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem eqOn_zero_or_of_mul_eq_zero {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have hev : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ hev ht₂)

private theorem countable_orb_singleton (Γ : Subgroup (Sp g)) (p : Pt g) : (orb Γ {p}).Countable := by
  have : Countable (Mat g ℤ) := inferInstanceAs (Countable (SymplecticIndex g → SymplecticIndex g → ℤ))
  refine (Set.countable_range fun γ : Sp g => act γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem not_countable_image_arc {τ : ℂ → Pt g} (hτ : Arc τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨hhol, -, t₁, ht₁, hne⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  intro hcount
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((hhol (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : Pt g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact hcount.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hIcc : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null hIcc (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem hull_subset {M : ℕ} {Y Z : Set (Pt g)} (hZ : F.Closed (siegel g) (F.fm (thetaNull₂ M)) Z)
    (hYZ : Y ⊆ Z) :
    {x ∈ siegel g | ∀ f ∈ F.fm (thetaNull₂ M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := hZ
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (hYZ hy).2 f hf⟩

end SiegelZilberPink

theorem SiegelZilberPink.WeaklySpecialDomains.T2_of : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.A2 → SiegelZilberPink.MOD → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.N1 → SiegelZilberPink.T0s → SiegelZilberPink.T1 → SiegelZilberPink.T2 := by
  intro hL2 _ specialDomainsAdmissible₃ hA2 hMOD hALG hK1 hK2 hKR hN1 hT0s hT1 g M 𝒯 hlvl hAS V 𝔥 N v τ w hV harc hw hw1 hw0
    hproj hadm hmd hτ
  have hball0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ SiegelZilberPink.siegel g := harc.2.1 0 hball0
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := hlvl.2.2
  have hA := hA2 g M 𝒯 hlvl
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => SiegelZilberPink.thetaNull₂ M (τ t) c₀) 0 :=
    ((SiegelZilberPink.differentiableOn_thetaNull_comp hbase harc.1 harc.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball0)).continuousAt
  obtain ⟨ε, hε, hεne⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with hr_def
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → SiegelZilberPink.Pt g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → SiegelZilberPink.MatrixTensorSquare₂ g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => SiegelZilberPink.ofReal_mul_mem_ball hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have harc₁ : SiegelZilberPink.Arc τ₁ := SiegelZilberPink.arc_rescale harc hr hr1
  have hne₁ : ∀ t ∈ Metric.ball (0 : ℂ) 1, SiegelZilberPink.thetaNull₂ M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine hεne ?_
    rw [dist_zero_right]
    exact (SiegelZilberPink.norm_ofReal_mul_lt hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, hnor, hws, hAS'⟩ := hAS τ₁ c₀ harc₁ hne₁
  rw [h0] at hnor hws hAS'
  have hrk₁ := hT1 g 𝔥 𝔩 N v τ₁ w₁ harc₁.1 (SiegelZilberPink.hol_rescale hw hr hr1) (SiegelZilberPink.rkLe_rescale hw1 hr hr1)
    (by simpa [hw₁] using hw0) hproj (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at hrk₁
  set Y : Set (SiegelZilberPink.Pt g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (SiegelZilberPink.Pt g) :=
    {x ∈ SiegelZilberPink.siegel g | ∀ f ∈ SiegelZilberPink.F.fm (SiegelZilberPink.thetaNull₂ M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have hmod := hMOD g M 𝒯 hlvl
  have hYX : Y ⊆ SiegelZilberPink.siegel g := by
    rintro _ ⟨t, ht, rfl⟩
    exact harc₁.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have hτ₀Y : τ 0 ∈ Y := ⟨0, hball0, h0⟩
  have hpW : τ 0 ∈ W := hYW hτ₀Y
  have hWsub : SiegelZilberPink.F.Subvariety (SiegelZilberPink.siegel g) (SiegelZilberPink.F.fm (SiegelZilberPink.thetaNull₂ M)) W := by
    refine (hK2 _ _ _ _ _ hmod).1 Y hYX ⟨_, hτ₀Y⟩ ?_
    intro f hf f' hf' hff'
    have hd := SiegelZilberPink.differentiableOn_form_comp hbase harc₁.1 harc₁.2.1 hf
    have hd' := SiegelZilberPink.differentiableOn_form_comp hbase harc₁.1 harc₁.2.1 hf'
    rcases SiegelZilberPink.eqOn_zero_or_of_mul_eq_zero hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := SiegelZilberPink.hull_subset hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨hnoeth, hdimW⟩ := hKR _ _ _ _ _ hmod
  have hprime := ((hK2 _ _ _ _ _ hmod).2 c₀).1 W hWsub ⟨_, hpW, hc₀⟩
  have hdimeq := hdimW W c₀ hWsub ⟨_, hpW, hc₀⟩
  set a := SiegelZilberPink.F.dim (SiegelZilberPink.siegel g) (SiegelZilberPink.F.fm (SiegelZilberPink.thetaNull₂ M)) W with ha
  have hrat : SiegelZilberPink.RkLe a fun t => SiegelZilberPink.ratio M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ SiegelZilberPink.F.AlgebraicIndependentModIdeal (SiegelZilberPink.F.aff (SiegelZilberPink.thetaNull₂ M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [SiegelZilberPink.F.AlgebraicIndependentModIdeal, not_forall] at hnot
    obtain ⟨R, hRmem, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : SiegelZilberPink.F.rat (SiegelZilberPink.thetaNull₂ M) c₀ (τ₁ t) ∈
        SiegelZilberPink.F.rat (SiegelZilberPink.thetaNull₂ M) c₀ '' {x ∈ W | SiegelZilberPink.thetaNull₂ M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, hne₁ t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 hRmem) _ hx
    simpa [MvPolynomial.aeval_rename, SiegelZilberPink.F.rat, SiegelZilberPink.ratio, Function.comp_def] using this
  have hmdl := hAS' _ a hrk₁ hrat
  obtain ⟨𝔥₂, hadm₂, hsub₂, -, hmd₂⟩ := (specialDomainsAdmissible₃ g (τ 0)).2.2.1 𝔩 hnor
  have hslice := ((specialDomainsAdmissible₃ g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 hmd.le
  rw [← hslice] at hmd₂
  have hle : SiegelZilberPink.md 𝔥₂ (τ 0) ≤ SiegelZilberPink.sd (τ 0) + a := by omega
  obtain ⟨hnor₂, hdom₂, -⟩ := (specialDomainsAdmissible₃ g (τ 0)).2.1 𝔥₂ hadm₂
  obtain ⟨hS₂, hdimS₂⟩ := (hALG g M 𝒯 hlvl).1 𝔥₂ (τ 0) hnor₂
  have hact1 : ∀ x : SiegelZilberPink.Pt g, SiegelZilberPink.act (1 : SiegelZilberPink.Sp g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [SiegelZilberPink.toQ] using ((hL2 g).2.2.1 x).1
  have hWS₂ : W ⊆ SiegelZilberPink.orb (SiegelZilberPink.stab g M) (SiegelZilberPink.ws 𝔥₂ (τ 0)) := SiegelZilberPink.hull_subset hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (SiegelZilberPink.stab g M).one_mem, τ₁ t, ?_, (hact1 _).symm⟩
    rw [← hdom₂]
    exact hsub₂ (hws t ht))
  have hspec₂ : SiegelZilberPink.Special (SiegelZilberPink.stab g M) (SiegelZilberPink.orb (SiegelZilberPink.stab g M) (SiegelZilberPink.ws 𝔥₂ (τ 0))) :=
    ((hT0s g M 𝒯 hlvl).1 _).2 ⟨𝔥₂, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ hnoeth).2.2.2.1
  obtain ⟨hnor₀, hws₀, -⟩ := (specialDomainsAdmissible₃ g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (hALG g M 𝒯 hlvl).1 ⊥ (τ 0) hnor₀
  rw [hws₀] at hO
  have hOW : SiegelZilberPink.orb (SiegelZilberPink.stab g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W hWsub.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have hOne : SiegelZilberPink.orb (SiegelZilberPink.stab g M) {τ 0} ≠ W := by
    intro hOW'
    exact SiegelZilberPink.not_countable_image_arc harc₁
      (((SiegelZilberPink.countable_orb_singleton _ _).mono (hOW' ▸ hYW)))
  have hdim1 : 1 ≤ a := by
    have := ((hN1 _ _ _ hnoeth).2.2.2.2 _ hO).2 W hWsub (ssubset_of_subset_of_ne hOW hOne)
    omega
  refine ⟨W, hWsub, hpW, hWV, hdim1, fun x hx => ?_⟩
  obtain ⟨hleast, -, -⟩ := (hT0s g M 𝒯 hlvl).2.2 x hx.1
  obtain ⟨-, hdimp, -⟩ := (hT0s g M 𝒯 hlvl).2.2 (τ 0) hps
  have h1 := hmono _ _ (hleast.2 ⟨hspec₂, hWS₂ hx⟩)
  have h2 : SiegelZilberPink.F.dim (SiegelZilberPink.siegel g) (SiegelZilberPink.F.fm (SiegelZilberPink.thetaNull₂ M)) (SiegelZilberPink.spA M (τ 0)) = SiegelZilberPink.sd (τ 0) := hdimp
  have h3 : SiegelZilberPink.F.dim (SiegelZilberPink.siegel g) (SiegelZilberPink.F.fm (SiegelZilberPink.thetaNull₂ M)) (SiegelZilberPink.orb (SiegelZilberPink.stab g M) (SiegelZilberPink.ws 𝔥₂ (τ 0))) =
      SiegelZilberPink.md 𝔥₂ (τ 0) := hdimS₂
  omega
