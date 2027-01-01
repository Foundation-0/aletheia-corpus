import Ising.PaperII.Results.Definitions.CriticalPoint
import Ising.PaperII.Results.CriticalPhenomena.OneSidedDerivatives
import Ising.Shared.Analyticity.Pressure.Main

/-!
# Paper II, revision 6a8987da: section 8, part D

Theorems: heat_three_terms.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-! ### Smoothness and continuity of `p = heatP` -/

/-- Ott's theorem in point form: the isotropic pressure is real-analytic at every coupling
`β₀ ∈ (0, β_c)`. -/
theorem chR6aD_aux_isoPressure_analyticAt (β₀ : ℝ) (h0 : 0 < β₀)
    (hc : β₀ < Ising3D.criticalCoupling) : AnalyticAt ℝ Ising3D.isoPressure β₀ := by
  obtain ⟨ε, s, hε, hs, hz⟩ := Ising3D.ottMain_zeroFree h0 hc
  refine Ising3D.ottLimit_analyticAt_isoPressure
    (Ising3D.ottLimitData_of_zeroFree hε (Ising3D.ottLimit_tendsto_cube hs) ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN z hzb
  exact hz N hN z (mem_ball_zero_iff.1 hzb)

/-- For `τ ≤ 1`, `p(τ) = ψ(K_c (1 - τ))`, the isotropic zero-field pressure. -/
theorem chR6aD_aux_heatP_eq_iso (τ : ℝ) (hτ : τ ≤ 1) :
    heatP τ = Ising3D.isoPressure (critCoupling * (1 - τ)) := by
  have hc := chR84B_aux_critCoupling_pos
  have hy0 : 0 < Real.exp (-4 * (critCoupling * (1 - τ))) := Real.exp_pos _
  have hy1 : Real.exp (-4 * (critCoupling * (1 - τ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  rw [chR84B_aux_heatP_eq, ch_pressure3D_eq _ hy0 hy1, Ising3D.p2F_psi3D, ← ch_couplingOf_eq,
    chCr_aux_couplingOf_exp]
  rfl

/-- `p` is real-analytic on `(0, 1)` (Ott's theorem). -/
theorem chR6aD_aux_heatP_analyticOnNhd : AnalyticOnNhd ℝ heatP (Set.Ioo 0 1) := by
  intro τ hτ
  have hc := chR84B_aux_critCoupling_pos
  have hK : AnalyticAt ℝ Ising3D.isoPressure (critCoupling * (1 - τ)) :=
    chR6aD_aux_isoPressure_analyticAt _ (by nlinarith [hτ.2])
      (by rw [← chCr_aux_critCoupling_eq]; nlinarith [hτ.1])
  have hlin : AnalyticAt ℝ (fun t : ℝ ↦ critCoupling * (1 - t)) τ :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
  refine (AnalyticAt.comp (g := Ising3D.isoPressure) (f := fun t : ℝ ↦ critCoupling * (1 - t))
    hK hlin).congr ?_
  filter_upwards [Iio_mem_nhds hτ.2] with t ht
  exact (chR6aD_aux_heatP_eq_iso t (le_of_lt ht)).symm

/-- `p` and `p'` are differentiable on `(0, 1)`. -/
theorem chR6aD_aux_heatP_hasDerivAt (τ : ℝ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt heatP (deriv heatP τ) τ ∧
      HasDerivAt (deriv heatP) (deriv (deriv heatP) τ) τ := by
  have h := chR6aD_aux_heatP_analyticOnNhd τ hτ
  exact ⟨h.differentiableAt.hasDerivAt, h.deriv.differentiableAt.hasDerivAt⟩

/-- `p` is `3 K_c`-Lipschitz on `(-∞, 1]`. -/
theorem chR6aD_aux_heatP_lip (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    |heatP a - heatP b| ≤ 3 * critCoupling * |a - b| := by
  have hc := chR84B_aux_critCoupling_pos
  have hmem : ∀ τ : ℝ, τ ≤ 1 →
      Real.exp (-4 * (critCoupling * (1 - τ))) ∈ Set.Ioc (0 : ℝ) 1 :=
    fun τ hτ ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith)⟩
  have h := chCr_aux_pressure3D_abs _ _ (hmem a ha) (hmem b hb)
  rw [chCr_aux_couplingOf_exp, chCr_aux_couplingOf_exp] at h
  rw [chR84B_aux_heatP_eq, chR84B_aux_heatP_eq]
  have e : critCoupling * (1 - a) - critCoupling * (1 - b) = critCoupling * (b - a) := by ring
  rw [e, abs_mul, abs_of_pos hc, abs_sub_comm b a] at h
  linarith

/-- `p(τ) → p(0)` as `τ ↓ 0`. -/
theorem chR6aD_aux_heatP_tendsto_zero :
    Tendsto heatP (𝓝[>] 0) (𝓝 (heatP 0)) := by
  have hc := chR84B_aux_critCoupling_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun τ : ℝ ↦ 3 * critCoupling * |τ - 0|) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun τ : ℝ ↦ 3 * critCoupling * |τ - 0|) (𝓝 0)
        (𝓝 (3 * critCoupling * |0 - 0|)) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ 3 * critCoupling * |τ - 0|).tendsto 0
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun τ ↦ norm_nonneg _) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with τ hτ
  rw [Real.norm_eq_abs]
  exact chR6aD_aux_heatP_lip τ 0 hτ.2.le (by norm_num)

/-- `τ ↦ k τ` maps `𝓝[>] 0` to itself for `k > 0`. -/
theorem chR6aD_aux_tendsto_mul_nhdsGT (k : ℝ) (hk : 0 < k) :
    Tendsto (fun d : ℝ ↦ k * d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (eventually_nhdsWithin_of_forall fun d hd ↦ mul_pos hk hd)
  have : Tendsto (fun d : ℝ ↦ k * d) (𝓝 0) (𝓝 (k * 0)) :=
    (continuous_const_mul k).tendsto 0
  rw [mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-! ### The derivatives of `D` and their asymptotics -/

/-- `D'(d) = p'(d) - 4 p'(2d) + 3 p'(3d)`. -/
def chR6aD_aux_D1 (d : ℝ) : ℝ :=
  deriv heatP d - 4 * deriv heatP (2 * d) + 3 * deriv heatP (3 * d)

/-- `D''(d) = p''(d) - 8 p''(2d) + 9 p''(3d)`. -/
def chR6aD_aux_D2 (d : ℝ) : ℝ :=
  deriv (deriv heatP) d - 8 * deriv (deriv heatP) (2 * d) + 9 * deriv (deriv heatP) (3 * d)

/-- `D' = chR6aD_aux_D1` and `D'' = chR6aD_aux_D2` on `(0, 1/3)`. -/
theorem chR6aD_aux_heatD_hasDerivAt (d : ℝ) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt heatD (chR6aD_aux_D1 d) d ∧
      HasDerivAt chR6aD_aux_D1 (chR6aD_aux_D2 d) d := by
  obtain ⟨hd0, hd3⟩ := hd
  have h1 := chR6aD_aux_heatP_hasDerivAt d ⟨hd0, by linarith⟩
  have h2 := chR6aD_aux_heatP_hasDerivAt (2 * d) ⟨by linarith, by linarith⟩
  have h3 := chR6aD_aux_heatP_hasDerivAt (3 * d) ⟨by linarith, by linarith⟩
  have l2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 d := by
    simpa using (hasDerivAt_id d).const_mul (2 : ℝ)
  have l3 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 d := by
    simpa using (hasDerivAt_id d).const_mul (3 : ℝ)
  refine ⟨((h1.1.sub ((h2.1.comp d l2).const_mul 2)).add (h3.1.comp d l3)).congr_deriv ?_,
    ((h1.2.sub ((h2.2.comp d l2).const_mul 4)).add
      ((h3.2.comp d l3).const_mul 3)).congr_deriv ?_⟩
  · simp only [chR6aD_aux_D1]
    ring
  · simp only [chR6aD_aux_D2]
    ring

/-- Under the power law, `α < 1` (C83, with the smoothness hypothesis discharged by Ott's
theorem). -/
theorem chR6aD_aux_alpha_lt_one (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    α < 1 :=
  heat_exponent_lt_one 1 A α one_pos hA hα
    (chR6aD_aux_heatP_analyticOnNhd.contDiffOn (uniqueDiffOn_Ioo 0 1)) hsing

/-- `C/A = 1 - 2^{3-α} + 3^{2-α} > 0` for `α < 1`, by strict convexity of `x^{2-α}`. -/
theorem chR6aD_aux_const_pos (α : ℝ) (hα1 : α < 1) :
    0 < 1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α) := by
  have hsc : StrictConvexOn ℝ (Set.Ici 0) fun x : ℝ ↦ x ^ (2 - α) :=
    strictConvexOn_rpow (by linarith)
  have h := hsc.2 (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h
  norm_num at h
  have e : (2 : ℝ) ^ (3 - α) = 2 * 2 ^ (2 - α) := by
    rw [show 3 - α = 1 + (2 - α) by ring, Real.rpow_add two_pos, Real.rpow_one]
  linarith

/-- `p'(0+)` exists: `p'` is increasing near `0` (`p'' > 0`) and bounded below. -/
theorem chR6aD_aux_deriv_tendsto (A α : ℝ) (hA : 0 < A)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ L : ℝ, Tendsto (deriv heatP) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨τ₀, hτ₀, hτ1, hloc⟩ := chCr_aux_heat_local 1 A α (1 / 2) one_pos hA (by norm_num)
    (chCr_aux_heat_equiv A α hsing)
  have hd : ∀ τ ∈ Set.Ioo 0 τ₀, HasDerivAt (deriv heatP) (deriv (deriv heatP) τ) τ :=
    fun τ hτ ↦ (chR6aD_aux_heatP_hasDerivAt τ ⟨hτ.1, hτ.2.trans_le hτ1⟩).2
  have hmono : MonotoneOn (deriv heatP) (Set.Ioo 0 τ₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv (deriv heatP)) (convex_Ioo 0 τ₀)
      (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
    · exact fun τ hτ ↦ (hd τ hτ).hasDerivWithinAt
    · intro τ hτ
      have h1 := (hloc τ hτ).1
      have h2 : 0 < A * τ ^ (-α) := mul_pos hA (Real.rpow_pos_of_pos hτ.1 _)
      nlinarith
  refine ⟨_, hmono.tendsto_nhdsWithin_Ioo_right ⟨τ₀ / 2, by linarith, by linarith⟩
    ⟨-(3 * critCoupling), ?_⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact chR84B_aux_heatP_deriv_ge τ ⟨hτ.1, hτ.2.trans_le hτ1⟩

/-- `d^q → 0` as `d ↓ 0`, for `q > 0`. -/
theorem chR6aD_aux_rpow_tendsto_zero (q : ℝ) (hq : 0 < q) :
    Tendsto (fun d : ℝ ↦ d ^ q) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
  rw [Real.zero_rpow hq.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `D''(d) / d^{-α} → C = A (1 - 2^{3-α} + 3^{2-α})` as `d ↓ 0`. -/
theorem chR6aD_aux_D2_tendsto (A α : ℝ) (hA : 0 < A)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun d : ℝ ↦ chR6aD_aux_D2 d / d ^ (-α)) (𝓝[>] 0)
      (𝓝 (A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)))) := by
  set Q : ℝ → ℝ := fun τ ↦ deriv (deriv heatP) τ / τ ^ (-α) with hQdef
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 A) := by
    have h1 := ((isEquivalent_iff_tendsto_one (eventually_nhdsWithin_of_forall fun τ hτ ↦
      (mul_pos hA (Real.rpow_pos_of_pos (Set.mem_Ioi.1 hτ) (-α))).ne')).1
        (chCr_aux_heat_equiv A α hsing)).const_mul A
    rw [mul_one] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
    have := (Real.rpow_pos_of_pos (Set.mem_Ioi.1 hτ) (-α)).ne'
    simp only [hQdef, Pi.div_apply]
    field_simp
  have hk : ∀ k : ℝ, 0 < k → Tendsto (fun d ↦ Q (k * d)) (𝓝[>] 0) (𝓝 A) :=
    fun k hk ↦ hQ.comp (chR6aD_aux_tendsto_mul_nhdsGT k hk)
  have hlim := (hQ.sub ((hk 2 two_pos).const_mul (8 * 2 ^ (-α)))).add
    ((hk 3 three_pos).const_mul (9 * 3 ^ (-α)))
  have e2 : (2 : ℝ) ^ (3 - α) = 8 * 2 ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos]
    norm_num
  have e3 : (3 : ℝ) ^ (2 - α) = 9 * 3 ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add three_pos]
    norm_num
  rw [e2, e3, show A * (1 - 8 * 2 ^ (-α) + 9 * 3 ^ (-α)) =
    A - 8 * 2 ^ (-α) * A + 9 * 3 ^ (-α) * A by ring]
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun d hd ↦ ?_)
  have hd0 : 0 < d := hd
  have p1 : 0 < d ^ (-α) := Real.rpow_pos_of_pos hd0 _
  have p2 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos two_pos _
  have p3 : 0 < (3 : ℝ) ^ (-α) := Real.rpow_pos_of_pos three_pos _
  simp only [hQdef, chR6aD_aux_D2]
  rw [Real.mul_rpow (by norm_num) hd0.le, Real.mul_rpow (by norm_num) hd0.le]
  field_simp

/-- `D'(d) / d^{1-α} → C/(1 - α)` as `d ↓ 0` (l'Hôpital; `D'(0+) = 0`). -/
theorem chR6aD_aux_D1_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun d : ℝ ↦ chR6aD_aux_D1 d / d ^ (1 - α)) (𝓝[>] 0)
      (𝓝 (A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / (1 - α))) := by
  obtain ⟨L, hL⟩ := chR6aD_aux_deriv_tendsto A α hA hsing
  have hfa : Tendsto chR6aD_aux_D1 (𝓝[>] 0) (𝓝 0) := by
    have h := (hL.sub ((hL.comp (chR6aD_aux_tendsto_mul_nhdsGT 2 two_pos)).const_mul 4)).add
      ((hL.comp (chR6aD_aux_tendsto_mul_nhdsGT 3 three_pos)).const_mul 3)
    rw [show L - 4 * L + 3 * L = 0 by ring] at h
    exact h
  have hgg' : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 3),
      HasDerivAt (fun d : ℝ ↦ d ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
    intro x hx
    have h := Real.hasDerivAt_rpow_const (x := x) (p := 1 - α) (Or.inl hx.1.ne')
    rwa [show 1 - α - 1 = -α by ring] at h
  refine HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1 / 3)
    (fun x hx ↦ (chR6aD_aux_heatD_hasDerivAt x hx).2) hgg'
    (fun x hx ↦ mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hx.1 _).ne') hfa
    (chR6aD_aux_rpow_tendsto_zero _ (by linarith)) ?_
  refine ((chR6aD_aux_D2_tendsto A α hA hsing).div_const (1 - α)).congr fun x ↦ ?_
  rw [div_mul_eq_div_div_swap]

/-- `D(d) / d^{2-α} → C/((1 - α)(2 - α))` as `d ↓ 0` (l'Hôpital; `D(0+) = 0`). -/
theorem chR6aD_aux_heatD_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun d : ℝ ↦ heatD d / d ^ (2 - α)) (𝓝[>] 0)
      (𝓝 (A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / (1 - α) / (2 - α))) := by
  have hL := chR6aD_aux_heatP_tendsto_zero
  have hfa : Tendsto heatD (𝓝[>] 0) (𝓝 0) := by
    have h := (hL.sub ((hL.comp (chR6aD_aux_tendsto_mul_nhdsGT 2 two_pos)).const_mul 2)).add
      (hL.comp (chR6aD_aux_tendsto_mul_nhdsGT 3 three_pos))
    rw [show heatP 0 - 2 * heatP 0 + heatP 0 = 0 by ring] at h
    exact h
  have hgg' : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 3),
      HasDerivAt (fun d : ℝ ↦ d ^ (2 - α)) ((2 - α) * x ^ (1 - α)) x := by
    intro x hx
    have h := Real.hasDerivAt_rpow_const (x := x) (p := 2 - α) (Or.inl hx.1.ne')
    rwa [show 2 - α - 1 = 1 - α by ring] at h
  refine HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1 / 3)
    (fun x hx ↦ (chR6aD_aux_heatD_hasDerivAt x hx).1) hgg'
    (fun x hx ↦ mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hx.1 _).ne') hfa
    (chR6aD_aux_rpow_tendsto_zero _ (by linarith)) ?_
  refine ((chR6aD_aux_D1_tendsto A α hA hα1 hsing).div_const (2 - α)).congr fun x ↦ ?_
  rw [div_mul_eq_div_div_swap]

/-! ### `b(x) = x D(1/x)` and the second derivative of `log b` -/

/-- `b(x) = x D(1/x)`, so that `b_j = b(j)`. -/
def chR6aD_aux_bF (x : ℝ) : ℝ := x * heatD x⁻¹

/-- `b'(x) = D(1/x) - x⁻¹ D'(1/x)`. -/
def chR6aD_aux_b1 (x : ℝ) : ℝ := heatD x⁻¹ - x⁻¹ * chR6aD_aux_D1 x⁻¹

/-- `b''(x) = D''(1/x) / x³`. -/
def chR6aD_aux_b2 (x : ℝ) : ℝ := chR6aD_aux_D2 x⁻¹ / x ^ 3

/-- `(log b)''(x) = (b'' b - b'²) / b²`. -/
def chR6aD_aux_Phi (x : ℝ) : ℝ :=
  (chR6aD_aux_b2 x * chR6aD_aux_bF x - chR6aD_aux_b1 x * chR6aD_aux_b1 x) / chR6aD_aux_bF x ^ 2

/-- `b_n = b(n)`. -/
theorem chR6aD_aux_heatB_eq (n : ℕ) : heatB n = chR6aD_aux_bF n := by
  rw [heatB, chR6aD_aux_bF, one_div]

/-- For `x > 3`: `b' = chR6aD_aux_b1` and `b'' = chR6aD_aux_b2`. -/
theorem chR6aD_aux_bF_hasDerivAt (x : ℝ) (hx : 3 < x) :
    HasDerivAt chR6aD_aux_bF (chR6aD_aux_b1 x) x ∧
      HasDerivAt chR6aD_aux_b1 (chR6aD_aux_b2 x) x := by
  have hx0 : 0 < x := by linarith
  have hxi : x⁻¹ ∈ Set.Ioo (0 : ℝ) (1 / 3) := by
    refine ⟨inv_pos.2 hx0, ?_⟩
    rw [one_div]
    exact (inv_lt_inv₀ hx0 (by norm_num)).2 hx
  have hD := chR6aD_aux_heatD_hasDerivAt x⁻¹ hxi
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0.ne'
  refine ⟨((hasDerivAt_id x).mul (hD.1.comp x hinv)).congr_deriv ?_,
    ((hD.1.comp x hinv).sub (hinv.mul (hD.2.comp x hinv))).congr_deriv ?_⟩
  · simp only [chR6aD_aux_b1, id, Function.comp_apply]
    field_simp
    ring
  · simp only [chR6aD_aux_b2, Function.comp_apply]
    field_simp
    ring

/-- The centred second difference is a value of the second derivative:
`φ(j+1) + φ(j-1) - 2φ(j) = φ''(η)` for some `η ∈ (j-1, j+1)` (Cauchy's mean value theorem). -/
theorem chR6aD_aux_second_diff_mvt (φ ψ Φ : ℝ → ℝ) (j : ℝ)
    (hφ : ∀ x ∈ Set.Icc (j - 1) (j + 1), HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Set.Icc (j - 1) (j + 1), HasDerivAt ψ (Φ x) x) :
    ∃ η ∈ Set.Ioo (j - 1) (j + 1), φ (j + 1) + φ (j - 1) - 2 * φ j = Φ η := by
  have hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ φ (j + t) + φ (j - t) - 2 * φ j)
      (ψ (j + t) - ψ (j - t)) t := by
    intro t ht
    have a := (hφ (j + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add j t
    have b := (hφ (j - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp_const_sub j t
    exact ((a.add b).sub_const (2 * φ j)).congr_deriv (by ring)
  have hk : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨s, hs, hcs⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ φ (j + t) + φ (j - t) - 2 * φ j) (fun t ↦ ψ (j + t) - ψ (j - t)) zero_lt_one
    (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hh t (Set.Ioo_subset_Icc_self ht)) (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t)
    (fun t _ ↦ (hk t).continuousAt.continuousWithinAt) (fun t _ ↦ hk t)
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope ψ Φ (by linarith [hs.1] : j - s < j + s)
    (fun x hx ↦ (hψ x ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.2]⟩).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ hψ x ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.2]⟩)
  refine ⟨η, ⟨by linarith [hη.1, hs.2], by linarith [hη.2, hs.2]⟩, ?_⟩
  simp only [add_zero, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, one_mul] at hcs
  rw [hηe, show j + s - (j - s) = 2 * s by ring, eq_div_iff (by linarith [hs.1])]
  linarith

/-- `D(d) > 0` for small `d > 0`. -/
theorem chR6aD_aux_heatD_eventually_pos (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∀ᶠ d in 𝓝[>] 0, 0 < heatD d := by
  have hK := chR6aD_aux_const_pos α hα1
  have hpos : 0 < A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / (1 - α) / (2 - α) := by
    have : 0 < 1 - α := by linarith
    have : 0 < 2 - α := by linarith
    positivity
  filter_upwards [(chR6aD_aux_heatD_tendsto A α hA hα1 hsing).eventually (lt_mem_nhds hpos),
    self_mem_nhdsWithin] with d hd hd0
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hd0 _)).1 hd

/-- `x² (log b)''(x)` at `x = 1/d` in terms of the normalized `D, D', D''`. -/
theorem chR6aD_aux_Phi_eq (α d : ℝ) (hd : 0 < d) (hD : heatD d ≠ 0) :
    d⁻¹ ^ 2 * chR6aD_aux_Phi d⁻¹ =
      chR6aD_aux_D2 d / d ^ (-α) / (heatD d / d ^ (2 - α)) -
        (1 - chR6aD_aux_D1 d / d ^ (1 - α) / (heatD d / d ^ (2 - α))) ^ 2 := by
  have e1 : d ^ (2 - α) = d ^ 2 * d ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hd, Real.rpow_two]
  have e2 : d ^ (1 - α) = d * d ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hd, Real.rpow_one]
  have hp : d ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
  simp only [chR6aD_aux_Phi, chR6aD_aux_bF, chR6aD_aux_b1, chR6aD_aux_b2, inv_inv]
  rw [e1, e2]
  field_simp

/-- `x² (log b)''(x) → 1 - α` as `x → ∞`. -/
theorem chR6aD_aux_Phi_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * chR6aD_aux_Phi x) atTop (𝓝 (1 - α)) := by
  set K := A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) with hKdef
  have hK : 0 < K := mul_pos hA (chR6aD_aux_const_pos α hα1)
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 2 - α := by linarith
  have h0 := chR6aD_aux_heatD_tendsto A α hA hα1 hsing
  have hne : K / (1 - α) / (2 - α) ≠ 0 := by positivity
  have hG := ((chR6aD_aux_D2_tendsto A α hA hsing).div h0 hne).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((chR6aD_aux_D1_tendsto A α hA hα1 hsing).div h0 hne)).pow 2)
  have hc : K / (K / (1 - α) / (2 - α)) - (1 - K / (1 - α) / (K / (1 - α) / (2 - α))) ^ 2 =
      1 - α := by
    field_simp
    ring
  rw [hc] at hG
  refine (hG.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually
    (chR6aD_aux_heatD_eventually_pos A α hA hα1 hsing), eventually_gt_atTop 0] with x hx hx0
  have e := chR6aD_aux_Phi_eq α x⁻¹ (inv_pos.2 hx0) hx.ne'
  rw [inv_inv] at e
  rw [Function.comp_apply, e]
  rfl

/-! ### The sequence `b_j` -/

/-- For large `x`: `x > 3` and `b(x) > 0`. -/
theorem chR6aD_aux_bF_eventually_pos (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∀ᶠ x : ℝ in atTop, 3 < x ∧ 0 < chR6aD_aux_bF x := by
  filter_upwards [eventually_gt_atTop 3, tendsto_inv_atTop_nhdsGT_zero.eventually
    (chR6aD_aux_heatD_eventually_pos A α hA hα1 hsing)] with x hx hD
  exact ⟨hx, mul_pos (by linarith) hD⟩

/-- `b_j > 0` for large `j`. -/
theorem chR6aD_aux_heatB_eventually_pos (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∀ᶠ j : ℕ in atTop, 0 < heatB j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (chR6aD_aux_bF_eventually_pos A α hA hα1 hsing)] with j hj
  rw [chR6aD_aux_heatB_eq]
  exact hj.2

/-- `j² (log b_{j+1} + log b_{j-1} - 2 log b_j) → 1 - α`. -/
theorem chR6aD_aux_logDiff_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 * (Real.log (heatB (j + 1)) + Real.log (heatB (j - 1)) -
      2 * Real.log (heatB j))) atTop (𝓝 (1 - α)) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 (chR6aD_aux_bF_eventually_pos A α hA hα1 hsing)
  have hX3 : 3 < X0 := (hX0 X0 le_rfl).1
  have hder : ∀ x ≥ X0,
      HasDerivAt (fun y ↦ Real.log (chR6aD_aux_bF y)) (chR6aD_aux_b1 x / chR6aD_aux_bF x) x ∧
      HasDerivAt (fun y ↦ chR6aD_aux_b1 y / chR6aD_aux_bF y) (chR6aD_aux_Phi x) x := by
    intro x hx
    have h := chR6aD_aux_bF_hasDerivAt x (hX0 x hx).1
    have hne := (hX0 x hx).2.ne'
    exact ⟨h.1.log hne, h.2.div h.1 hne⟩
  set Δ : ℕ → ℝ := fun j ↦ Real.log (heatB (j + 1)) + Real.log (heatB (j - 1)) -
    2 * Real.log (heatB j) with hΔ
  have hex : ∀ j : ℕ, ∃ η : ℝ, X0 + 1 ≤ (j : ℝ) →
      η ∈ Set.Ioo ((j : ℝ) - 1) (j + 1) ∧ Δ j = chR6aD_aux_Phi η := by
    intro j
    by_cases hj : X0 + 1 ≤ (j : ℝ)
    · have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by linarith)
      obtain ⟨η, hη, he⟩ := chR6aD_aux_second_diff_mvt _ _ _ (j : ℝ)
        (fun x hx ↦ (hder x (by linarith [hx.1])).1) (fun x hx ↦ (hder x (by linarith [hx.1])).2)
      refine ⟨η, fun _ ↦ ⟨hη, ?_⟩⟩
      rw [← he]
      simp only [hΔ, chR6aD_aux_heatB_eq]
      push_cast [Nat.cast_sub hj1]
      rfl
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose η hη using hex
  have hJ : ∀ᶠ j : ℕ in atTop, X0 + 1 ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hηtop : Tendsto η atTop atTop := by
    refine tendsto_atTop_mono' _ (hJ.mono fun j hj ↦ ?_)
      (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop)
    linarith [(hη j hj).1.1]
  have hratio : Tendsto (fun j : ℕ ↦ (j : ℝ) / η j) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ))
      (tendsto_natCast_div_add_atTop (-1 : ℝ)) ?_ ?_
    · filter_upwards [hJ] with j hj
      have h := (hη j hj).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [h.1]) h.2.le
    · filter_upwards [hJ] with j hj
      have h := (hη j hj).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith [h.1])
  have hlim := (hratio.pow 2).mul ((chR6aD_aux_Phi_tendsto A α hA hα1 hsing).comp hηtop)
  rw [one_pow, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hJ] with j hj
  have h := hη j hj
  have hη0 : η j ≠ 0 := by linarith [h.1.1]
  have h2 : Real.log (heatB (j + 1)) + Real.log (heatB (j - 1)) - 2 * Real.log (heatB j) =
      chR6aD_aux_Phi (η j) := h.2
  simp only [Function.comp_apply]
  rw [h2]
  field_simp

/-- `j² (b_{j-1} b_{j+1} / b_j² - 1) → 1 - α`. -/
theorem chR6aD_aux_ratio_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 * (heatB (j - 1) * heatB (j + 1) / heatB j ^ 2 - 1))
      atTop (𝓝 (1 - α)) := by
  set Δ : ℕ → ℝ := fun j ↦ Real.log (heatB (j + 1)) + Real.log (heatB (j - 1)) -
    2 * Real.log (heatB j) with hΔ
  have hL : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 * Δ j) atTop (𝓝 (1 - α)) :=
    chR6aD_aux_logDiff_tendsto A α hA hα1 hsing
  have hsq : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hΔ0 : Tendsto Δ atTop (𝓝 0) := by
    refine (hL.div_atTop hsq).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    show (j : ℝ) ^ 2 * Δ j / (j : ℝ) ^ 2 = Δ j
    field_simp
  have hpos := chR6aD_aux_heatB_eventually_pos A α hA hα1 hsing
  have herr : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 * (Real.exp (Δ j) - 1 - Δ j)) atTop (𝓝 0) := by
    have hb := hL.abs.mul hΔ0.abs
    rw [abs_zero, mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hΔ0.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))] with j hj
    have h := Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨hj.1, hj.2⟩)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2),
      mul_assoc]
    have e : Δ j ^ 2 = |Δ j| * |Δ j| := by rw [← sq, sq_abs]
    exact mul_le_mul_of_nonneg_left (h.trans e.le) (by positivity)
  have hsum := hL.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hpos, (tendsto_sub_atTop_nat 1).eventually hpos,
    (tendsto_add_atTop_nat 1).eventually hpos] with j h0 h1 h2
  have he : Real.exp (Δ j) = heatB (j - 1) * heatB (j + 1) / heatB j ^ 2 := by
    simp only [hΔ]
    rw [show 2 * Real.log (heatB j) = Real.log (heatB j ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_sub, Real.exp_add, Real.exp_log h1, Real.exp_log h2, Real.exp_log (by positivity),
      mul_comm (heatB (j + 1))]
  rw [he]
  ring

/-- `A_j → α`. -/
theorem chR6aD_aux_heatThree_tendsto (A α : ℝ) (hA : 0 < A) (hα1 : α < 1)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Tendsto (heatThree heatB) atTop (𝓝 α) := by
  have hc := chR6aD_aux_ratio_tendsto A α hA hα1 hsing
  set c : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 * (heatB (j - 1) * heatB (j + 1) / heatB j ^ 2 - 1)
    with hcdef
  have hu : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub hc).add (hc.mul (hu.pow 2))
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (hc.mul (hu.add (hu.pow 2)))
  have h := hnum.div hden (by norm_num)
  rw [show (1 - (1 - α) + (1 - α) * 0 ^ 2) / (1 + (1 - α) * (0 + 0 ^ 2)) = α by norm_num] at h
  refine h.congr' ?_
  filter_upwards [chR6aD_aux_heatB_eventually_pos A α hA hα1 hsing, eventually_ge_atTop 1]
    with j hb hj
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hb2 : heatB j ^ 2 ≠ 0 := by positivity
  have e1 : 1 - c j + c j * ((j : ℝ)⁻¹) ^ 2 = ((j : ℝ) ^ 2 * heatB j ^ 2 -
      ((j : ℝ) ^ 2 - 1) * (heatB (j - 1) * heatB (j + 1))) / heatB j ^ 2 := by
    simp only [hcdef]
    field_simp
    ring
  have e2 : 1 + c j * ((j : ℝ)⁻¹ + ((j : ℝ)⁻¹) ^ 2) = (((j : ℝ) + 1) *
      (heatB (j - 1) * heatB (j + 1)) - (j : ℝ) * heatB j ^ 2) / heatB j ^ 2 := by
    simp only [hcdef]
    field_simp
    ring
  rw [Pi.div_apply, e1, e2, div_div_div_cancel_right₀ hb2, heatThree]

/-- **C106 (eq:heat-three-terms, boxed; 08:226-246; conditional on eq:heat-singularity).** Suppose
`(1 - τ)² p''(τ) ~ A₊ τ^{-α}` as `τ ↓ 0` with `A₊ > 0`, `α > 0` (no smoothness hypothesis: the
revision drops "twice continuously differentiable"). Then for `j ≥ 4`,
`j⁻¹ H_N(1/j) → b_j = j D(1/j)` as `N → ∞`; `b_j > 0` for large `j`; and `A_j → α`. -/
theorem heat_three_terms (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    (∀ j : ℕ, 4 ≤ j →
      Tendsto (fun N : ℕ ↦ secondDiff (heatPN N) (1 / (j : ℝ)) / j) atTop (𝓝 (heatB j))) ∧
    (∀ᶠ j : ℕ in atTop, 0 < heatB j) ∧
    Tendsto (heatThree heatB) atTop (𝓝 α) := by
  have hα1 := chR6aD_aux_alpha_lt_one A α hA hα hsing
  refine ⟨fun j hj ↦ ?_, chR6aD_aux_heatB_eventually_pos A α hA hα1 hsing,
    chR6aD_aux_heatThree_tendsto A α hA hα1 hsing⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hd : 1 / (j : ℝ) < 1 / 3 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (show 3 < j by omega))
  have h := (chCr_aux_heatPN_tendsto (1 / (j : ℝ)) (by positivity) hd).div_const (j : ℝ)
  have e : secondDiff heatP (1 / (j : ℝ)) / j = heatB j := by
    rw [secondDiff, heatB, heatD]
    field_simp
  rwa [e] at h

/-- **The asymptotics of the proof of C106 (C106s, 08:210-218 and 08:236-246).** Under the
hypotheses of C106: `C = A₊(1 - 2^{3-α} + 3^{2-α}) > 0`,
`D(d) ~ C d^{2-α}/((1 - α)(2 - α))` as `d ↓ 0`, and
`b_{j-1} b_{j+1}/b_j² = 1 + (1 - α)/j² + o(j^{-2})`. -/
theorem chR6aD_aux_heat_three_terms_steps (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    0 < 1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) heatD
      (fun d : ℝ ↦ A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / ((1 - α) * (2 - α)) *
        d ^ (2 - α)) ∧
    (fun j : ℕ ↦ heatB (j - 1) * heatB (j + 1) / heatB j ^ 2 - 1 - (1 - α) / (j : ℝ) ^ 2)
      =o[atTop] (fun j : ℕ ↦ 1 / (j : ℝ) ^ 2) := by
  have hα1 := chR6aD_aux_alpha_lt_one A α hA hα hsing
  have hK := chR6aD_aux_const_pos α hα1
  refine ⟨hK, isEquivalent_of_tendsto_one ?_, ?_⟩
  · have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 2 - α := by linarith
    have hne : A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / (1 - α) / (2 - α) ≠ 0 := by
      positivity
    have h := (chR6aD_aux_heatD_tendsto A α hA hα1 hsing).div_const
      (A * (1 - (2 : ℝ) ^ (3 - α) + 3 ^ (2 - α)) / (1 - α) / (2 - α))
    rw [div_self hne] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun d hd ↦ ?_)
    have : d ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos (Set.mem_Ioi.1 hd) _).ne'
    simp only [Pi.div_apply]
    field_simp
  · rw [isLittleO_iff_tendsto' ((eventually_ge_atTop 1).mono fun j hj h ↦ ?_)]
    · have h := (chR6aD_aux_ratio_tendsto A α hA hα1 hsing).sub_const (1 - α)
      rw [sub_self] at h
      refine h.congr' ((eventually_ge_atTop 1).mono fun j hj ↦ ?_)
      have : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      field_simp
    · have : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      exact absurd h (by positivity)

end IsingGalois
