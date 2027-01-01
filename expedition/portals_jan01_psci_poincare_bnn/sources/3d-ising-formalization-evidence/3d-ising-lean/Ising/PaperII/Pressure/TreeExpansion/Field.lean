import Ising.PaperII.Pressure.TreeExpansion.Finite
import Ising.PaperII.MagneticField.Correlations.Global

/-!
# Paper II, stage P2K: the pressure in a complex neighbourhood of `K = h = 0`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C.1
(`appendices/C-series-expansions.tex`, l.11-13 and l.22-32, audit C.01 and C.06).

Variables: `y = e^{-4K}` (`p2K_y`), `ξ = (1 - y)/(4 cosh² h)` (`p2K_xi`), for complex `K`, `h`. The
complex neighbourhood is the open set

`p2K_dom = {(K, h) : |h| < 1, |y| < 3/2, 227 |ξ| < 1}`,

which contains the polydisc `|K| < 1/400`, `|h| < 1/400`. On it:

* `p2K_psiC`: the right side of (eq:field), `log(2 cosh h) - (3/4) log y - 𝓕(ξ, y)` with
  `-(3/4) log y` written as `3K`;
* `p2K_psiVC L`: the right side of (eq:finite-pressure),
  `log(2 cosh h) - (3/4) log y - Σ_{n ≥ 1} B_{V,n}(y) ξ^n/n`, by (eq:finite-fourier-coefficient)
  `½ m_{V,n}(y) w^n = B_{V,n}(y) ξ^n`;
* `p2K_field_taylor` (C.01): `p2K_psiC` is analytic in `(K, h)` on the neighbourhood, equals the
  pressure at real `K ≥ 0` and real `h`, and the series may be differentiated in `h` term by term to
  every order, locally uniformly;
* `p2K_thermodynamic_limit` (C.06): the functions `p2K_psiVC L` are analytic on the same
  neighbourhood for all `L ≥ 3`, equal to the finite-volume pressure at real `K ≥ 0` and real `h`,
  converge locally uniformly to `p2K_psiC` as `L → ∞`, and so do all their `h`-derivatives
  (Cauchy's integral formula, `p2K_iteratedDeriv_tendsto`).
-/

open Filter Topology
open Polynomial (aeval)

set_option autoImplicit false

namespace Ising3D

/-! ### Cauchy's formula for the derivatives in the second variable -/

/-- The function `x ↦ F(p.1, x)` is analytic at `x` if `F` is analytic at `(p.1, x)`. -/
theorem p2K_slice_analyticAt (F : ℂ × ℂ → ℂ) (a x : ℂ) (h : AnalyticAt ℂ F (a, x)) :
    AnalyticAt ℂ (fun x ↦ F (a, x)) x :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

/-- **"Cauchy's integral formula then gives convergence of the field derivatives"** (App. C
l.29-30). If functions `F_N` of two complex variables, eventually analytic on an open set `U`,
converge locally uniformly on `U` to an analytic function `f`, then for every `j` the `j`-th
derivatives in the second variable converge locally uniformly on `U`. -/
theorem p2K_iteratedDeriv_tendsto (F : ℕ → ℂ × ℂ → ℂ) (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ))
    (hU : IsOpen U) (hF : ∀ᶠ N in atTop, AnalyticOnNhd ℂ (F N) U) (hf : AnalyticOnNhd ℂ f U)
    (h : TendstoLocallyUniformlyOn F f atTop U) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun N p ↦ iteratedDeriv j (fun x ↦ F N (p.1, x)) p.2)
      (fun p ↦ iteratedDeriv j (fun x ↦ f (p.1, x)) p.2) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p₀ hp₀
  obtain ⟨δ', hδ'0, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp₀)
  set δ := δ' / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hunif : TendstoUniformlyOn F f atTop (Metric.closedBall p₀ δ') :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall p₀ δ')).mp (h.mono hδ')
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  set ε' := ε / 2 * δ ^ j / j.factorial with hε'
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hε'0 : 0 < ε' := by positivity
  refine ⟨Metric.closedBall p₀ δ, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p₀ hδ0),
    ?_⟩
  filter_upwards [hunif ε' hε'0, hF] with N hN hFN p hp
  have hmem : ∀ z ∈ Metric.closedBall p.2 δ, (p.1, z) ∈ Metric.closedBall p₀ δ' := by
    intro z hz
    rw [Metric.mem_closedBall] at hz hp ⊢
    have h1 : dist (p.1, z) p ≤ δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_le hδ0.le hz
    calc dist (p.1, z) p₀ ≤ dist (p.1, z) p + dist p p₀ := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add h1 hp
      _ = δ' := by rw [hδ]; ring
  have hfa : ∀ z ∈ Metric.closedBall p.2 δ, AnalyticAt ℂ (fun x ↦ f (p.1, x)) z := fun z hz ↦
    p2K_slice_analyticAt f p.1 z (hf _ (hδ' (hmem z hz)))
  have hFa : ∀ z ∈ Metric.closedBall p.2 δ, AnalyticAt ℂ (fun x ↦ F N (p.1, x)) z := fun z hz ↦
    p2K_slice_analyticAt (F N) p.1 z (hFN _ (hδ' (hmem z hz)))
  have hself : p.2 ∈ Metric.closedBall p.2 δ := Metric.mem_closedBall_self hδ0.le
  have hsub : iteratedDeriv j ((fun x ↦ f (p.1, x)) - fun x ↦ F N (p.1, x)) p.2 =
      iteratedDeriv j (fun x ↦ f (p.1, x)) p.2 - iteratedDeriv j (fun x ↦ F N (p.1, x)) p.2 :=
    iteratedDeriv_sub (hfa _ hself).contDiffAt (hFa _ hself).contDiffAt
  rw [dist_eq_norm, ← hsub]
  have hdiff : DiffContOnCl ℂ ((fun x ↦ f (p.1, x)) - fun x ↦ F N (p.1, x))
      (Metric.ball p.2 δ) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_ball _ hδ0.ne'] at hz
    exact ((hfa z hz).differentiableAt.sub (hFa z hz).differentiableAt).differentiableWithinAt
  have hbound : ∀ z ∈ Metric.sphere p.2 δ,
      ‖((fun x ↦ f (p.1, x)) - fun x ↦ F N (p.1, x)) z‖ ≤ ε' := by
    intro z hz
    have h2 := hN (p.1, z) (hmem z (Metric.sphere_subset_closedBall hz))
    rw [dist_eq_norm] at h2
    exact h2.le
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hδ0 hdiff
    hbound).trans_lt ?_
  rw [hε']
  have hδj : (0 : ℝ) < δ ^ j := by positivity
  have h3 : (j.factorial : ℝ) * (ε / 2 * δ ^ j / j.factorial) / δ ^ j = ε / 2 := by
    field_simp
  rw [h3]
  linarith

/-! ### The variables and the neighbourhood -/

/-- `y = e^{-4K}` at a complex coupling. -/
noncomputable def p2K_y (K : ℂ) : ℂ := Complex.exp (-4 * K)

/-- `ξ = (1 - y)/(4 cosh² h)` at complex `K`, `h`; for real values it is `ξ₀ w`, `ξ₀ = (1 - y)/4`,
`w = sech² h`, and equals `(1 - y) t/(1 + t)²` with `t = e^{-2h}`. -/
noncomputable def p2K_xi (K h : ℂ) : ℂ := (1 - p2K_y K) / (4 * Complex.cosh h ^ 2)

/-- The complex neighbourhood of `K = h = 0`: `|h| < 1`, `|y| < 3/2` and `227 |ξ| < 1`. -/
def p2K_dom : Set (ℂ × ℂ) :=
  {p | ‖p.2‖ < 1 ∧ ‖p2K_y p.1‖ < 3 / 2 ∧ 227 * ‖p2K_xi p.1 p.2‖ < 1}

/-- The right side of (eq:field) at complex `(K, h)`:
`log(2 cosh h) + 3K - Σ_{n ≥ 1} (B_n(y)/n) ((1 - y)/(4 cosh² h))^n`; here `3K` is `-(3/4) log y`. -/
noncomputable def p2K_psiC (p : ℂ × ℂ) : ℂ :=
  Complex.log (2 * Complex.cosh p.2) + 3 * p.1 - p2K_calF (p2K_xi p.1 p.2) (p2K_y p.1)

/-- The right side of (eq:finite-pressure) at complex `(K, h)`, with the moments written through
(eq:finite-fourier-coefficient): `log(2 cosh h) + 3K - Σ_{n ≥ 1} B_{V,n}(y) ξ^n/n`, `V = L³`, where
`B_{V,n}(y)` is the value at `y` of the element `(2V)⁻¹ Tr(α^n)` of `ℚ(y)`. -/
noncomputable def p2K_psiVC (L : ℕ) [NeZero L] (p : ℂ × ℂ) : ℂ :=
  Complex.log (2 * Complex.cosh p.2) + 3 * p.1 -
    ∑' n : ℕ, RatFunc.eval (algebraMap ℚ ℂ) (p2K_y p.1) (p2C_BV L (n + 1)) / ((n + 1 : ℕ) : ℂ) *
      p2K_xi p.1 p.2 ^ (n + 1)

/-- The partial sum up to order `N` of (eq:field) at complex `(K, h)`. -/
noncomputable def p2K_psiTrunc (N : ℕ) (p : ℂ × ℂ) : ℂ :=
  Complex.log (2 * Complex.cosh p.2) + 3 * p.1 - ∑ n ∈ Finset.range N,
    aeval (p2K_y p.1) (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * p2K_xi p.1 p.2 ^ (n + 1)

/-- For `|h| < 1` the real part of `cosh h` is positive. -/
theorem p2K_cosh_re_pos (h : ℂ) (hh : ‖h‖ < 1) : 0 < (Complex.cosh h).re := by
  have him : |h.im| < 1 := (Complex.abs_im_le_norm h).trans_lt hh
  have h1 : (Complex.cosh h).re = Real.cosh h.re * Real.cos h.im := by
    conv_lhs => rw [← Complex.re_add_im h]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_sin]
  rw [h1]
  have h2 := abs_lt.mp him
  have hpi := Real.pi_gt_three
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- For `|h| < 1`, `cosh h ≠ 0`. -/
theorem p2K_cosh_ne_zero (h : ℂ) (hh : ‖h‖ < 1) : Complex.cosh h ≠ 0 := by
  intro h0
  have := p2K_cosh_re_pos h hh
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- `y = e^{-4K}` is an entire function of `K`. -/
theorem p2K_y_analyticAt (p : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p2K_y p.1) p :=
  (analyticAt_const.mul analyticAt_fst).cexp

/-- `ξ` is analytic in `(K, h)` for `|h| < 1`. -/
theorem p2K_xi_analyticAt (p : ℂ × ℂ) (hp : ‖p.2‖ < 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p2K_xi p.1 p.2) p := by
  have hc : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Complex.cosh p.2) p :=
    (Complex.differentiable_cosh.analyticAt p.2).comp analyticAt_snd
  exact (analyticAt_const.sub (p2K_y_analyticAt p)).div (analyticAt_const.mul (hc.pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (p2K_cosh_ne_zero p.2 hp)))

/-- `log(2 cosh h) + 3K` is analytic in `(K, h)` for `|h| < 1`. -/
theorem p2K_log_analyticAt (p : ℂ × ℂ) (hp : ‖p.2‖ < 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Complex.log (2 * Complex.cosh p.2) + 3 * p.1) p := by
  have hc : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Complex.cosh p.2) p :=
    (Complex.differentiable_cosh.analyticAt p.2).comp analyticAt_snd
  refine ((analyticAt_const.mul hc).clog ?_).add (analyticAt_const.mul analyticAt_fst)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have := p2K_cosh_re_pos p.2 hp
  simpa using this

/-- The neighbourhood is open. -/
theorem p2K_dom_isOpen : IsOpen p2K_dom := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.2‖ < 1 :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp.1
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖p2K_y q.1‖ < 3 / 2 :=
    (p2K_y_analyticAt p).continuousAt.norm.eventually_lt continuousAt_const hp.2.1
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, 227 * ‖p2K_xi q.1 q.2‖ < 1 :=
    (continuousAt_const.mul (p2K_xi_analyticAt p hp.1).continuousAt.norm).eventually_lt
      continuousAt_const hp.2.2
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  exact ⟨hq1, hq2, hq3⟩

/-- The neighbourhood contains the polydisc `|K| < 1/400`, `|h| < 1/400`, in particular the point
`K = h = 0`. -/
theorem p2K_polydisc_subset (K h : ℂ) (hK : ‖K‖ < 1 / 400) (hh : ‖h‖ < 1 / 400) :
    (K, h) ∈ p2K_dom := by
  have h1 : ‖-4 * K‖ ≤ 1 / 100 := by
    rw [norm_mul, norm_neg]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    linarith
  have hy1 : ‖p2K_y K - 1‖ ≤ 1 / 50 := by
    have h2 := Complex.norm_exp_sub_one_le (x := -4 * K) (h1.trans (by norm_num))
    rw [p2K_y]
    linarith
  have hy2 : ‖p2K_y K‖ < 3 / 2 := by
    have h3 := norm_add_le (p2K_y K - 1) 1
    rw [sub_add_cancel, norm_one] at h3
    linarith
  -- a lower bound for `cosh h`
  have he : ∀ x : ℂ, ‖x‖ < 1 / 400 → ‖Complex.exp x - 1‖ ≤ 1 / 200 := by
    intro x hx
    have h2 := Complex.norm_exp_sub_one_le (x := x) (by linarith)
    linarith
  have hc1 : ‖Complex.cosh h - 1‖ ≤ 1 / 200 := by
    have h4 : Complex.cosh h - 1 = ((Complex.exp h - 1) + (Complex.exp (-h) - 1)) / 2 := by
      rw [Complex.cosh]
      ring
    rw [h4, norm_div, Complex.norm_two]
    have h5 := norm_add_le (Complex.exp h - 1) (Complex.exp (-h) - 1)
    have h6 := he h hh
    have h7 := he (-h) (by rwa [norm_neg])
    linarith
  have hc2 : 199 / 200 ≤ ‖Complex.cosh h‖ := by
    have h8 := norm_sub_norm_le 1 (Complex.cosh h)
    rw [norm_one, norm_sub_rev] at h8
    linarith
  have hexp : ‖1 - p2K_y K‖ ≤ 227⁻¹ * (4 * ‖Complex.cosh h‖ ^ 2) * (99 / 100) := by
    have h9 : ‖p2K_y K - 1‖ ≤ ‖-4 * K‖ ^ 2 + ‖-4 * K‖ := by
      have h10 := Complex.norm_exp_sub_one_sub_id_le (x := -4 * K) (h1.trans (by norm_num))
      have h11 := norm_add_le (Complex.exp (-4 * K) - 1 - -4 * K) (-4 * K)
      rw [sub_add_cancel] at h11
      exact h11.trans (add_le_add h10 le_rfl)
    have h12 : ‖1 - p2K_y K‖ ≤ 1 / 100 * (51 / 50) := by
      rw [norm_sub_rev]
      have h10 := norm_nonneg (-4 * K)
      nlinarith
    have h13 : (199 / 200 : ℝ) ^ 2 ≤ ‖Complex.cosh h‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hc2 2
    nlinarith
  refine ⟨hh.trans (by norm_num), hy2, ?_⟩
  have hcpos : 0 < ‖Complex.cosh h‖ := by linarith
  change 227 * ‖p2K_xi K h‖ < 1
  rw [p2K_xi, norm_div, norm_mul, norm_pow]
  have h14 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h14, ← mul_div_assoc, div_lt_one (by positivity)]
  have h15 : 0 < ‖Complex.cosh h‖ ^ 2 := by positivity
  linarith

/-- The map `(K, h) ↦ (ξ, y)` sends the neighbourhood into the bidisc of Corollary `cor:germs`
("in a complex neighbourhood of `K = h = 0` we have `|y| < 3/2` and `227 |ξ| < 1`", App. C l.11),
and it is continuous there. -/
theorem p2K_dom_mapsTo :
    Set.MapsTo (fun p : ℂ × ℂ ↦ (p2K_xi p.1 p.2, p2K_y p.1)) p2K_dom
        {q | ‖q.1‖ < 1 / 227 ∧ ‖q.2‖ < 3 / 2} ∧
      ContinuousOn (fun p : ℂ × ℂ ↦ (p2K_xi p.1 p.2, p2K_y p.1)) p2K_dom := by
  refine ⟨fun p hp ↦ ⟨?_, hp.2.1⟩, fun p hp ↦ ?_⟩
  · have h := hp.2.2
    change ‖p2K_xi p.1 p.2‖ < 1 / 227
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · exact ((p2K_xi_analyticAt p hp.1).continuousAt.prodMk
      (p2K_y_analyticAt p).continuousAt).continuousWithinAt

/-- If `F_j → f` locally uniformly, then `a - F_j → a - f` locally uniformly. -/
theorem p2K_tendsto_const_sub (F : ℕ → ℂ × ℂ → ℂ) (f a : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ))
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (fun j p ↦ a p - F j p) (fun p ↦ a p - f p) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε p hp
  obtain ⟨t, ht, h1⟩ := h ε hε p hp
  refine ⟨t, ht, ?_⟩
  filter_upwards [h1] with j hj q hq
  have h2 := hj q hq
  rwa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]

/-! ### The infinite-volume series -/

/-- `p2K_psiC` in terms of the general series of a tame sequence. -/
theorem p2K_psiC_eq (p : ℂ × ℂ) : p2K_psiC p =
    Complex.log (2 * Complex.cosh p.2) + 3 * p.1 -
      p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) p2K_Bpoly (p2K_xi p.1 p.2, p2K_y p.1) := by
  rw [p2K_psiC, ← p2K_calF_eq]

/-- The right side of (eq:field) is analytic in `(K, h)` on the neighbourhood. -/
theorem p2K_psiC_analyticOnNhd : AnalyticOnNhd ℂ p2K_psiC p2K_dom := by
  intro p hp
  have h1 := p2K_ser_analyticOnNhd 2 227 (3 / 2) (by norm_num) (by norm_num) _ p2K_Bpoly_tame _
    p2K_inv_le_one _ (p2K_dom_mapsTo.1 hp)
  have h2 := h1.comp_of_eq ((p2K_xi_analyticAt p hp.1).prod (p2K_y_analyticAt p)) rfl
  exact ((p2K_log_analyticAt p hp.1).sub h2).congr
    (Eventually.of_forall fun q ↦ (p2K_psiC_eq q).symm)

/-- The partial sums of (eq:field) are analytic in `(K, h)` on the neighbourhood. -/
theorem p2K_psiTrunc_analyticOnNhd (N : ℕ) : AnalyticOnNhd ℂ (p2K_psiTrunc N) p2K_dom := by
  intro p hp
  refine (p2K_log_analyticAt p hp.1).sub (Finset.analyticAt_fun_sum _ fun n _ ↦ ?_)
  refine AnalyticAt.mul ?_ ((p2K_xi_analyticAt p hp.1).pow _)
  have h := (p2K_y_analyticAt p).aeval_polynomial (exAE_B (n + 1))
  exact h.div_const

/-- The value of the pressure of the library at real `K ≥ 0` and real `h` is `p2K_psiC`. -/
theorem p2K_psiC_real (K h : ℝ) (hK : 0 ≤ K) :
    p2K_psiC ((K : ℂ), (h : ℂ)) = (pressure (fun _ ↦ K) h : ℂ) := by
  have hy : p2K_y (K : ℂ) = ((exAE_y K : ℝ) : ℂ) := by
    rw [p2K_y, exAE_y]
    push_cast
    rfl
  have hxi : p2K_xi (K : ℂ) (h : ℂ) = ((exAE_d K / Real.cosh h ^ 2 : ℝ) : ℂ) := by
    rw [p2K_xi, hy, exAE_d]
    push_cast
    rw [div_div]
  have h1 := Complex.hasSum_ofReal.mpr (exAP_global_series K hK h)
  have h2 : p2K_calF (p2K_xi (K : ℂ) (h : ℂ)) (p2K_y (K : ℂ)) =
      ((3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h : ℝ) : ℂ) := by
    rw [p2K_calF, ← h1.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [hy, hxi, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
      Complex.coe_algebraMap]
    push_cast
    rfl
  have h3 : Complex.log (2 * Complex.cosh (h : ℂ)) = ((Real.log (2 * Real.cosh h) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  rw [p2K_psiC, h2, h3]
  push_cast
  ring

/-- **Audit C.01** (App. C l.11-13): "In a complex neighbourhood of `K = h = 0` we have `|y| < 3/2`
and `227 |ξ| < 1`. Corollary `cor:germs` then permits Taylor expansion of (eq:field) and
differentiation with respect to `h`."

The neighbourhood is the open set `p2K_dom`, which contains the polydisc `|K| < 1/400`,
`|h| < 1/400`; the two inequalities are part of its definition. On it the right side of (eq:field)
is an analytic function of the two variables `(K, h)` (so it has a convergent Taylor expansion at
`K = h = 0`), it is the pressure at all real `K ≥ 0` and real `h`, the partial sums converge to it
locally uniformly, and for every `j` the `j`-th derivative in `h` may be taken term by term: the
`j`-th `h`-derivatives of the partial sums converge locally uniformly to the `j`-th `h`-derivative
of the sum. -/
theorem p2K_field_taylor :
    (IsOpen p2K_dom ∧ ((0 : ℂ), (0 : ℂ)) ∈ p2K_dom ∧
      (∀ K h : ℂ, ‖K‖ < 1 / 400 → ‖h‖ < 1 / 400 → (K, h) ∈ p2K_dom) ∧
      ∀ p ∈ p2K_dom, ‖p2K_y p.1‖ < 3 / 2 ∧ 227 * ‖p2K_xi p.1 p.2‖ < 1) ∧
    AnalyticOnNhd ℂ p2K_psiC p2K_dom ∧
    (∀ K h : ℝ, 0 ≤ K → p2K_psiC ((K : ℂ), (h : ℂ)) = (pressure (fun _ ↦ K) h : ℂ)) ∧
    TendstoLocallyUniformlyOn p2K_psiTrunc p2K_psiC atTop p2K_dom ∧
    ∀ j : ℕ, TendstoLocallyUniformlyOn
      (fun N p ↦ iteratedDeriv j (fun h ↦ p2K_psiTrunc N (p.1, h)) p.2)
      (fun p ↦ iteratedDeriv j (fun h ↦ p2K_psiC (p.1, h)) p.2) atTop p2K_dom := by
  have hlim : TendstoLocallyUniformlyOn p2K_psiTrunc p2K_psiC atTop p2K_dom := by
    have h1 := (p2K_germs.1.2).comp (fun p : ℂ × ℂ ↦ (p2K_xi p.1 p.2, p2K_y p.1))
      (fun p hp ↦ ⟨(p2K_dom_mapsTo.1 hp).1, (p2K_dom_mapsTo.1 hp).2.le⟩) p2K_dom_mapsTo.2
    have h2 := p2K_tendsto_const_sub _ _
      (fun p ↦ Complex.log (2 * Complex.cosh p.2) + 3 * p.1) _ h1
    intro u hu x hx
    obtain ⟨t, ht, H⟩ := h2 u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [H] with j hj q hq
    exact hj q hq
  refine ⟨⟨p2K_dom_isOpen, p2K_polydisc_subset 0 0 (by norm_num) (by norm_num),
    p2K_polydisc_subset, fun p hp ↦ hp.2⟩, p2K_psiC_analyticOnNhd, p2K_psiC_real, hlim, fun j ↦ ?_⟩
  exact p2K_iteratedDeriv_tendsto p2K_psiTrunc p2K_psiC p2K_dom p2K_dom_isOpen
    (Eventually.of_forall p2K_psiTrunc_analyticOnNhd) p2K_psiC_analyticOnNhd hlim j

/-! ### The finite-volume series -/

/-- The sequence of the polynomials `B_{V,n}` over `ℂ`. -/
noncomputable def p2K_BVseq (L : ℕ) [NeZero L] (n : ℕ) : Polynomial ℂ :=
  (p2K_BVpoly L n).map (algebraMap ℚ ℂ)

/-- For `L ≥ 3` the polynomials `B_{V,n}` are tame with `d = 2`, `A = 227`, `s = 3/2`, uniformly in
`L`. -/
theorem p2K_BVseq_tame (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    p2K_Tame 2 227 (3 / 2) (p2K_BVseq L) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : p2K_BVseq L 0 = Polynomial.C (1 / 2) := by
      rw [p2K_BVseq, p2K_BVpoly, p2E_BVnum]
      simp
    rw [h0]
    refine ⟨by rw [Polynomial.natDegree_C], fun k ↦ ?_⟩
    rw [Polynomial.coeff_C]
    split_ifs with hk
    · rw [hk]
      norm_num
    · rw [norm_zero]
      positivity
  · refine ⟨Polynomial.natDegree_map_le.trans (p2K_BVpoly_spec L hL n hn).2.1, fun k ↦ ?_⟩
    refine ((p2K_BV_bound L hL n hn).2.2 k).le.trans_eq ?_
    norm_num

/-- `p2K_psiVC L` in terms of the general series of a tame sequence, for `L ≥ 3`. -/
theorem p2K_psiVC_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (p : ℂ × ℂ) : p2K_psiVC L p =
    Complex.log (2 * Complex.cosh p.2) + 3 * p.1 -
      p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) (p2K_BVseq L) (p2K_xi p.1 p.2, p2K_y p.1) := by
  have hterm : ∀ n : ℕ, RatFunc.eval (algebraMap ℚ ℂ) (p2K_y p.1) (p2C_BV L (n + 1)) /
      ((n + 1 : ℕ) : ℂ) * p2K_xi p.1 p.2 ^ (n + 1) =
      p2K_term (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) (p2K_BVseq L) n (p2K_xi p.1 p.2, p2K_y p.1) := by
    intro n
    rw [p2K_term, p2K_BVseq, p2K_BV_map_eval, p2K_BV_eval L hL (n + 1) (by omega),
      div_eq_inv_mul]
  rw [p2K_psiVC, tsum_congr hterm]
  rfl

/-- For `L ≥ 3` the finite-volume series is analytic in `(K, h)` on the same neighbourhood. -/
theorem p2K_psiVC_analyticOnNhd (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    AnalyticOnNhd ℂ (p2K_psiVC L) p2K_dom := by
  intro p hp
  have h1 := p2K_ser_analyticOnNhd 2 227 (3 / 2) (by norm_num) (by norm_num) _
    (p2K_BVseq_tame L hL) _ p2K_inv_le_one _ (p2K_dom_mapsTo.1 hp)
  have h2 := h1.comp_of_eq ((p2K_xi_analyticAt p hp.1).prod (p2K_y_analyticAt p)) rfl
  exact ((p2K_log_analyticAt p hp.1).sub h2).congr
    (Eventually.of_forall fun q ↦ (p2K_psiVC_eq L hL q).symm)

/-- **(eq:finite-pressure) in the notation of `p2K_psiVC`**: for `L ≥ 3`, real `K ≥ 0` and real `h`
the finite-volume pressure `ψ_V = V⁻¹ log Z_V` is the value of `p2K_psiVC L`. -/
theorem p2K_psiVC_real (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) (hK : 0 ≤ K) :
    p2K_psiVC L ((K : ℂ), (h : ℂ)) = (p2E_psi L K h : ℂ) := by
  have hy : p2K_y (K : ℂ) = ((exAE_y K : ℝ) : ℂ) := by
    rw [p2K_y, exAE_y]
    push_cast
    rfl
  have hxi : p2K_xi (K : ℂ) (h : ℂ) = ((exAE_d K * (1 / Real.cosh h ^ 2) : ℝ) : ℂ) := by
    rw [p2K_xi, hy, exAE_d]
    push_cast
    rw [mul_one_div, div_div]
  have h3 : Complex.log (2 * Complex.cosh (h : ℂ)) = ((Real.log (2 * Real.cosh h) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  have key : ∑' n : ℕ, RatFunc.eval (algebraMap ℚ ℂ) (p2K_y (K : ℂ)) (p2C_BV L (n + 1)) /
      ((n + 1 : ℕ) : ℂ) * p2K_xi (K : ℂ) (h : ℂ) ^ (n + 1) =
      ((Real.log (2 * Real.cosh h) + 3 * K - p2E_psi L K h : ℝ) : ℂ) := by
    rcases hK.eq_or_lt with rfl | hK
    · have hxi0 : p2K_xi ((0 : ℝ) : ℂ) (h : ℂ) = 0 := by
        rw [p2K_xi, p2K_y]
        simp
      have h4 := p2E_finite_pressure L 0 le_rfl h
      have h5 : ∀ n : ℕ, p2E_mom L 0 (n + 1) / ((n : ℝ) + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) =
          0 := by
        intro n
        rw [p2E_mom_zero_coupling L (n + 1) (by omega), zero_div, zero_mul]
      simp only [h5] at h4
      have h6 := h4.unique hasSum_zero
      have h7 : Real.log (2 * Real.cosh h) + 3 * 0 - p2E_psi L 0 h = 0 := by
        have h8 : Real.log (exAE_y 0) = 0 := by
          rw [exAE_y, mul_zero, Real.exp_zero, Real.log_one]
        rw [h8] at h6
        linarith
      rw [h7, hxi0, Complex.ofReal_zero]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      rw [zero_pow (by omega), mul_zero]
    · have h1 := Complex.hasSum_ofReal.mpr (p2E_pressure_correction L K hK h).2
      rw [← h1.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have h4 : aeval (exAE_y K) (p2K_BVpoly L (n + 1)) = p2E_BV L K (n + 1) := by
        have h5 := p2E_BVnum_eval L K hK (n + 1)
        rw [(p2K_BVpoly_spec L hL (n + 1) (by omega)).1, ← Polynomial.aeval_def, map_mul, map_pow,
          map_sub, map_one, Polynomial.aeval_X] at h5
        exact mul_left_cancel₀ (pow_ne_zero _ (p2E_one_sub_y_ne_zero K hK.ne')) h5
      rw [p2K_BV_eval L hL (n + 1) (by omega), hy, hxi, ← Complex.coe_algebraMap,
        Polynomial.aeval_algebraMap_apply, h4, Complex.coe_algebraMap]
      push_cast
      ring
  rw [p2K_psiVC, key, h3]
  push_cast
  ring

/-- **Audit C.06** (App. C l.22-30): "the series in (eq:finite-pressure) thus extends analytically
to a common neighbourhood of `K = h = 0`. Since `B_{V,n} = B_n` for `L > 2n`, it converges locally
uniformly to (eq:field) as `L → ∞`. Cauchy's integral formula then gives convergence of the field
derivatives."

On the neighbourhood `p2K_dom` (open, containing the polydisc `|K|, |h| < 1/400`,
`p2K_field_taylor`), which does not depend on the volume: (1) for every periodic cube of side
`L ≥ 3` the function `p2K_psiVC L` is analytic in `(K, h)`, and it is the pressure
`ψ_V = V⁻¹ log Z_V(K, h)` at all real `K ≥ 0` and real `h`; (2) along every sequence of cubes with
sides `ℓ_j → ∞` these functions converge locally uniformly to the right side `p2K_psiC` of
(eq:field); (3) for every `i` the `i`-th `h`-derivatives converge locally uniformly to the `i`-th
`h`-derivative of the limit. -/
theorem p2K_thermodynamic_limit :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L → AnalyticOnNhd ℂ (p2K_psiVC L) p2K_dom ∧
      ∀ K h : ℝ, 0 ≤ K → p2K_psiVC L ((K : ℂ), (h : ℂ)) = (p2E_psi L K h : ℂ)) ∧
    ∀ (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)], Tendsto ℓ atTop atTop →
      TendstoLocallyUniformlyOn (fun j ↦ p2K_psiVC (ℓ j)) p2K_psiC atTop p2K_dom ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun j p ↦ iteratedDeriv i (fun h ↦ p2K_psiVC (ℓ j) (p.1, h)) p.2)
        (fun p ↦ iteratedDeriv i (fun h ↦ p2K_psiC (p.1, h)) p.2) atTop p2K_dom := by
  refine ⟨fun L _ hL ↦ ⟨p2K_psiVC_analyticOnNhd L hL, fun K h hK ↦ p2K_psiVC_real L hL K h hK⟩,
    fun ℓ _ hℓ ↦ ?_⟩
  have hℓ3 : ∀ᶠ j in atTop, 3 ≤ ℓ j := hℓ.eventually (eventually_ge_atTop 3)
  have hser : TendstoLocallyUniformlyOn
      (fun j ↦ p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) (p2K_BVseq (ℓ j)))
      (p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) p2K_Bpoly) atTop
      {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ ≤ 3 / 2} := by
    refine p2K_locally_of_uniform 227 (3 / 2) (by norm_num) _ _ fun r hr hr1 ↦ ?_
    refine p2K_ser_tendsto_family 2 227 (3 / 2) r (by norm_num) (by norm_num) hr hr1 _ _ ?_
      p2K_Bpoly_tame (fun n hn ↦ ?_) _ p2K_inv_le_one
    · filter_upwards [hℓ3] with j hj
      exact p2K_BVseq_tame (ℓ j) hj
    · filter_upwards [hℓ3, hℓ.eventually (eventually_ge_atTop (2 * n))] with j hj hjn
      rw [p2K_BVseq, p2K_BVpoly_stable (ℓ j) hj n hn hjn, p2K_Bpoly, Polynomial.map_map]
      congr 1
  have hlim : TendstoLocallyUniformlyOn (fun j ↦ p2K_psiVC (ℓ j)) p2K_psiC atTop p2K_dom := by
    have h1 := hser.comp (fun p : ℂ × ℂ ↦ (p2K_xi p.1 p.2, p2K_y p.1))
      (fun p hp ↦ ⟨(p2K_dom_mapsTo.1 hp).1, (p2K_dom_mapsTo.1 hp).2.le⟩) p2K_dom_mapsTo.2
    have h2 := p2K_tendsto_const_sub _ _
      (fun p ↦ Complex.log (2 * Complex.cosh p.2) + 3 * p.1) _ h1
    intro u hu x hx
    obtain ⟨t, ht, H⟩ := h2 u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [H, hℓ3] with j hj hj3 q hq
    rw [p2K_psiVC_eq (ℓ j) hj3, p2K_psiC_eq]
    exact hj q hq
  have han : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (p2K_psiVC (ℓ j)) p2K_dom := by
    filter_upwards [hℓ3] with j hj
    exact p2K_psiVC_analyticOnNhd (ℓ j) hj
  exact ⟨hlim, fun i ↦ p2K_iteratedDeriv_tendsto (fun j ↦ p2K_psiVC (ℓ j)) p2K_psiC p2K_dom
    p2K_dom_isOpen han p2K_psiC_analyticOnNhd hlim i⟩

end Ising3D
