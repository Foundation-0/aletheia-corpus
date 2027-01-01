import Ising.PaperII.DifferentialAlgebra.Closure.Germ
import Ising.PaperII.DifferentialAlgebra.Closure.Residue
import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.MagneticField.Correlations.Global

set_option autoImplicit false

/-!
# Paper II, Appendix I: restrictions on the physical interval (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.531-556 (audit entries I.55, I.56, I.57).

For `0 < y₀ < 1` put `ξ₀ = (1 - y₀)/4`. `p2R_sum G` is the function `ξ ↦ Σ_n [ξ^n] G · ξ^n`.

* `p2R_physical_moments`, `p2R_physical_holomorphic` (I.56): `B_n(y₀) = m_n(y₀)/(2 ξ₀^n)` with
  `0 ≤ m_n ≤ 1`, and both generating functions are holomorphic on `|ξ| < ξ₀`.
* `p2R_ADE_germ`: an algebraic differential equation with coefficients in `ℂ[ξ]` on a set that
  accumulates at `c` makes the germ at `c` differentially algebraic over `ℂ(ξ)`.
* `p2R_local_exclusion`: the argument of the corollary for an arbitrary function holomorphic on a
  disk whose Taylor series at the centre is differentially transcendental.
* `p2R_physicalexclusion`, `p2R_physicalexclusion_ADE`, `p2R_physicalexclusion_function` (I.55):
  **cor:physicalexclusion**.
* `p2R_elementary_ADE`, `p2R_pressure_coordinate`, `p2R_pressure_exclusion`,
  `p2R_transcendental_temperature` (I.57).
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## Germs and differential equations -/

/-- The value at `z` of `P(ξ, h, h', …, h^{(r)})` for `P ∈ ℂ[ξ][Y_0, …, Y_r]` and a function `h` of
a complex variable. -/
def p2R_ADEval {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℂ[X]) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Polynomial.evalRingHom z) (fun i : Fin (r + 1) ↦ iteratedDeriv i h z) P

/-- The functions `z ↦ p(z)`, `p ∈ ℂ[X]`, among the functions analytic at `c`. -/
def p2R_polyHom (c : ℂ) : ℂ[X] →+* p2R_anAlg c where
  toFun p := ⟨fun z ↦ p.eval z, (Polynomial.differentiable p).analyticAt c⟩
  map_one' := Subtype.ext (funext fun z ↦ Polynomial.eval_one (x := z))
  map_mul' _ _ := Subtype.ext (funext fun z ↦ Polynomial.eval_mul (x := z))
  map_zero' := Subtype.ext (funext fun z ↦ Polynomial.eval_zero (x := z))
  map_add' _ _ := Subtype.ext (funext fun z ↦ Polynomial.eval_add (x := z))

/-- The values of `p2R_polyHom c p`. -/
theorem p2R_polyHom_apply (c : ℂ) (p : ℂ[X]) (z : ℂ) :
    ((p2R_polyHom c p : p2R_anAlg c) : ℂ → ℂ) z = p.eval z :=
  rfl

/-- The germ at `c` of the polynomial function `p` is `p(ξ) ∈ ℂ((ξ - c))`. -/
theorem p2R_germ_poly (c : ℂ) (p : ℂ[X]) :
    p2R_ofPS ℂ c (p2R_taylorHom c (p2R_polyHom c p)) =
      Polynomial.aeval (p2R_laurent ℂ c).x p := by
  have hX : p2R_taylorHom c (p2R_polyHom c Polynomial.X) = PowerSeries.C c + PowerSeries.X := by
    rw [p2R_taylorHom_apply]
    refine p2R_taylor_unique (p2R_polyHom c Polynomial.X).2 (Eventually.of_forall fun z ↦ ?_)
    have h1 := (blockEq_series_eval_add (blockEq_series_eval_C c z) (blockEq_series_eval_X z)).2
    rw [p2R_polyHom_apply, Polynomial.eval_X]
    exact h1
  have hC : ∀ a : ℂ, p2R_taylorHom c (p2R_polyHom c (Polynomial.C a)) = PowerSeries.C a := by
    intro a
    have h1 : p2R_polyHom c (Polynomial.C a) = algebraMap ℂ (p2R_anAlg c) a :=
      Subtype.ext (funext fun z ↦ (p2R_polyHom_apply c _ z).trans Polynomial.eval_C)
    rw [h1, AlgHom.commutes]
    rfl
  rw [p2R_aeval_x_ofPS]
  congr 1
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hC, hX, map_mul,
      map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

/-- **From a differential equation on a set to the germ.** Let `h` be analytic at `c`, and let a
nonzero `P ∈ ℂ[ξ][Y_0, …, Y_r]` satisfy `P(z, h(z), …, h^{(r)}(z)) = 0` for points `z ≠ c`
arbitrarily close to `c`. Then the germ of `h` at `c` is differentially algebraic over `ℂ(ξ)`. -/
theorem p2R_ADE_germ {c : ℂ} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h c) {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) ℂ[X]) (hP : P ≠ 0)
    (hz : ∃ᶠ z in 𝓝[≠] c, p2R_ADEval P h z = 0) :
    p2R_DAx (p2R_laurent ℂ c) (p2R_germAt c h) := by
  classical
  set 𝒦 := p2R_laurent ℂ c with h𝒦
  -- the analytic function `z ↦ P(z, h(z), …)` and its Taylor series
  let j : Fin (r + 1) → p2R_anAlg c := fun i ↦
    ⟨iteratedDeriv i h, p2R_iteratedDeriv_analytic hh i⟩
  set F : p2R_anAlg c := MvPolynomial.eval₂ (p2R_polyHom c) j P with hF
  have hval : ∀ z, (F : ℂ → ℂ) z = p2R_ADEval P h z := by
    intro z
    let ev : p2R_anAlg c →+* ℂ :=
      (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp (p2R_anAlg c).val.toRingHom
    have h1 : ev F = p2R_ADEval P h z := by
      rw [hF, MvPolynomial.eval₂_comp_left]
      rfl
    exact h1
  have hF0 : ∀ᶠ z in 𝓝 c, (F : ℂ → ℂ) z = 0 :=
    F.2.frequently_zero_iff_eventually_zero.mp (hz.mono fun z h0 ↦ (hval z).trans h0)
  have hT : p2R_ofPS ℂ c (p2R_taylorHom c F) = 0 := by
    rw [p2R_taylorHom_apply, (p2R_taylor_eq_zero_iff F.2).mpr hF0, map_zero]
  have hrel : MvPolynomial.eval₂ ((Polynomial.aeval 𝒦.x : ℂ[X] →ₐ[ℂ] 𝒦.K) : ℂ[X] →+* 𝒦.K)
      (fun i : Fin (r + 1) ↦ (⇑𝒦.d)^[i] (p2R_germAt c h)) P = 0 := by
    rw [← hT, hF]
    have h1 := MvPolynomial.eval₂_comp_left
      (((p2R_ofPS ℂ c).comp (p2R_taylorHom c) : p2R_anAlg c →ₐ[ℂ] 𝒦.K) : p2R_anAlg c →+* 𝒦.K)
      (p2R_polyHom c) j P
    refine Eq.trans ?_ h1.symm
    congr 1
    · exact RingHom.ext fun p ↦ (p2R_germ_poly c p).symm
    · funext i
      rw [p2R_germAt_iterate]
      change _ = p2R_ofPS ℂ c (p2R_taylor c (iteratedDeriv i h))
      rw [p2R_taylor_iteratedDeriv]
  -- the coefficients lie in `ℂ(ξ)`
  have hmem : ∀ p : ℂ[X], Polynomial.aeval 𝒦.x p ∈ p2R_rat 𝒦 := fun p ↦
    (IntermediateField.mem_adjoin_simple_iff ℂ _).mpr ⟨p, 1, by rw [map_one, div_one]⟩
  let φ : ℂ[X] →+* p2R_rat 𝒦 :=
    ((Polynomial.aeval 𝒦.x : ℂ[X] →ₐ[ℂ] 𝒦.K) : ℂ[X] →+* 𝒦.K).codRestrict (p2R_rat 𝒦) hmem
  have hφ : Function.Injective φ := fun p q hpq ↦
    p2R_aeval_x_injective c (congrArg Subtype.val hpq)
  refine ⟨MvPolynomial.rename (fun i : Fin (r + 1) ↦ (i : ℕ)) (MvPolynomial.map φ P),
    fun h0 ↦ hP ?_, ?_⟩
  · refine MvPolynomial.map_injective φ hφ ?_
    refine MvPolynomial.rename_injective _ Fin.val_injective ?_
    rw [h0, map_zero, map_zero]
  · rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hrel

/-- The Taylor series of a difference. -/
theorem p2R_taylor_sub {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    p2R_taylor c (fun z ↦ f z - g z) = p2R_taylor c f - p2R_taylor c g := by
  refine p2R_taylor_unique (hf.fun_sub hg) ?_
  filter_upwards [p2R_taylor_eval hf, p2R_taylor_eval hg] with z h1 h2
  exact (blockEq_series_eval_sub h1 h2).2

/-- **The argument of cor:physicalexclusion** (l.538-548). Let `f` be holomorphic on the disk
`|ξ| < R` and suppose that its Taylor series at `0` is not differentially algebraic. Then at every
point `c` of the disk the germ of `f` is not differentially algebraic over `ℂ(ξ)`: an equation
near `c` would, by the identity theorem, hold on the disk and at the level of germs at zero. -/
theorem p2R_local_transcendence {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (hg : ¬ p2Q_DAlg (p2R_taylor 0 f)) {c : ℂ}
    (hc : c ∈ Metric.ball (0 : ℂ) R) : ¬ p2R_DAx (p2R_laurent ℂ c) (p2R_germAt c f) := by
  intro h
  obtain ⟨Q, hQ0, hQ⟩ := p2R_germAt_DA (hf c hc) h
  have hR : 0 < R := (norm_nonneg c).trans_lt (mem_ball_zero_iff.mp hc)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  -- the identity theorem on the disk
  have hana : AnalyticOnNhd ℂ (fun ξ ↦ MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q)
      (Metric.ball 0 R) := fun z hz ↦ (p2R_taylor_aeval (hf z hz) Q).1
  have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hc hQ
  have hzero0 : ∀ᶠ ξ in 𝓝 (0 : ℂ), MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0] with ξ hξ
    exact hzero hξ
  obtain ⟨h1, h2⟩ := p2R_taylor_aeval (hf 0 h0) Q
  rw [(p2R_taylor_eq_zero_iff h1).mpr hzero0] at h2
  refine hg ⟨MvPolynomial.map (algebraMap ℂ ℂ[X]) Q, fun h3 ↦ hQ0 ?_, ?_⟩
  · exact MvPolynomial.map_injective _ (algebraMap ℂ ℂ[X]).injective (by rw [h3, map_zero])
  · rw [MvPolynomial.aeval_map_algebraMap]
    exact h2.symm

/-! ## The generating functions on the physical disk -/

/-- The sum `Σ_n [ξ^n] G · ξ^n` of a formal power series. -/
def p2R_sum (G : ℂ⟦X⟧) (ξ : ℂ) : ℂ := ∑' n, PowerSeries.coeff n G * ξ ^ n

/-- A power series with `|[ξ^n] G| ≤ ρ^n` is the Taylor series at `0` of its sum, which is
holomorphic on `|ξ| < 1/ρ`. -/
theorem p2R_sum_analytic (G : ℂ⟦X⟧) (ρ : ℝ) (hρ : 0 < ρ)
    (hG : ∀ n, ‖PowerSeries.coeff n G‖ ≤ ρ ^ n) :
    AnalyticOnNhd ℂ (p2R_sum G) (Metric.ball 0 ρ⁻¹) ∧ p2R_taylor 0 (p2R_sum G) = G ∧
      ∀ ξ ∈ Metric.ball (0 : ℂ) ρ⁻¹,
        HasSum (fun n ↦ PowerSeries.coeff n G * ξ ^ n) (p2R_sum G ξ) := by
  obtain ⟨-, h2⟩ := p2Q_germ_of_bound G ρ hρ hG
  have hana : AnalyticOnNhd ℂ (p2R_sum G) (Metric.ball 0 ρ⁻¹) := h2.analyticOnNhd
    Metric.isOpen_ball
  have hsum : ∀ ξ ∈ Metric.ball (0 : ℂ) ρ⁻¹,
      HasSum (fun n ↦ PowerSeries.coeff n G * ξ ^ n) (p2R_sum G ξ) := by
    intro ξ hξ
    have hξ' : ‖ξ‖ < ρ⁻¹ := mem_ball_zero_iff.mp hξ
    have hq : ρ * ‖ξ‖ < 1 := by
      have h3 := mul_lt_mul_of_pos_left hξ' hρ
      rwa [mul_inv_cancel₀ hρ.ne'] at h3
    refine Summable.hasSum (Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) hq) fun n ↦ ?_)
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hG n) (by positivity)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ⁻¹ := Metric.mem_ball_self (inv_pos.mpr hρ)
  refine ⟨hana, p2R_taylor_unique (hana 0 h0) ?_, hsum⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds h0] with z hz
  rw [zero_add]
  exact hsum z hz

/-- **The moments on the physical interval** (audit I.56, l.538-539). For `0 < y₀ < 1`,
`ξ₀ = (1 - y₀)/4` and `n ≥ 1`: `B_n(y₀) = m_n(y₀)/(2 ξ₀^n)` and `0 ≤ m_n(y₀) ≤ 1`. -/
theorem p2R_physical_moments {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.aeval y₀ (exAE_B n) = p2Q_mom ℝ y₀ n / (2 * ((1 - y₀) / 4) ^ n) ∧
      0 ≤ p2Q_mom ℝ y₀ n ∧ p2Q_mom ℝ y₀ n ≤ 1 := by
  obtain ⟨hK, hy, -⟩ := p2D_K_spec h0 h1.le
  have hd : exAE_d (p2D_K y₀) = (1 - y₀) / 4 := by rw [exAE_d, hy]
  have hmom : p2Q_mom ℝ y₀ n = exAE_M n (p2D_K y₀) := by
    rw [exAE_M, p2Q_mom, hd, hy]
    have hn0 : ¬ n = 0 := by omega
    simp only [hn0, ↓reduceIte]
    congr 3
    change ((1 / 4 : ℚ) : ℝ) * (1 - y₀) = _
    push_cast
    ring
  have hb := (exAG_main_J41_B.2.2.1 (p2D_K y₀) hK n hn)
  have hpos : (0 : ℝ) < (1 - y₀) / 4 := by linarith
  refine ⟨?_, by rw [hmom]; exact hb.1, by rw [hmom]; exact hb.2.trans (min_le_left _ _)⟩
  rw [hmom, exAE_M, hd, hy]
  have hn0 : ¬ n = 0 := by omega
  simp only [hn0, ↓reduceIte]
  field_simp

/-- The coefficients of `𝓕(·, y₀)` and `𝓑(·, y₀)` are at most `ξ₀^{-n}` on the physical interval. -/
theorem p2R_physical_bound {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (n : ℕ) :
    ‖PowerSeries.coeff n (p2Q_calF ℂ (y₀ : ℂ))‖ ≤ (((1 - y₀) / 4)⁻¹) ^ n ∧
      ‖PowerSeries.coeff n (p2Q_calB ℂ (y₀ : ℂ))‖ ≤ (((1 - y₀) / 4)⁻¹) ^ n := by
  have hpos : (0 : ℝ) < (1 - y₀) / 4 := by linarith
  have hB : ‖Polynomial.aeval (y₀ : ℂ) (exAE_B n)‖ ≤ (((1 - y₀) / 4)⁻¹) ^ n := by
    have hcast : Polynomial.aeval (y₀ : ℂ) (exAE_B n) =
        ((Polynomial.aeval y₀ (exAE_B n) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply ℂ y₀ (exAE_B n)
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [p2Q_B_zero, map_zero, abs_zero, pow_zero]
      exact zero_le_one
    · obtain ⟨h2, h3, h4⟩ := p2R_physical_moments h0 h1 n hn
      rw [h2, inv_pow, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      rw [show ((((1 - y₀) / 4) ^ n)⁻¹ * (2 * ((1 - y₀) / 4) ^ n) : ℝ) = 2 by field_simp]
      linarith
  refine ⟨?_, by rw [p2Q_calB, PowerSeries.coeff_mk]; exact hB⟩
  rw [p2Q_calF, PowerSeries.coeff_mk, norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((one_mul _).le.trans hB)
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  exact Nat.cast_inv_le_one n

/-- **Holomorphy on the physical disk** (audit I.56, l.538-541). For `0 < y₀ < 1` both generating
functions, as sums of their series in `ξ`, converge and are holomorphic on `|ξ| < ξ₀`,
`ξ₀ = (1 - y₀)/4`; their Taylor series at `0` are the formal series. -/
theorem p2R_physical_holomorphic {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) :
    ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
      AnalyticOnNhd ℂ (p2R_sum G) (Metric.ball 0 ((1 - y₀) / 4)) ∧
        p2R_taylor 0 (p2R_sum G) = G ∧
        ∀ ξ ∈ Metric.ball (0 : ℂ) ((1 - y₀) / 4),
          HasSum (fun n ↦ PowerSeries.coeff n G * ξ ^ n) (p2R_sum G ξ) := by
  have hpos : (0 : ℝ) < ((1 - y₀) / 4)⁻¹ := inv_pos.mpr (by linarith)
  rintro G (rfl | rfl)
  · have h := p2R_sum_analytic _ _ hpos fun n ↦ (p2R_physical_bound h0 h1 n).1
    rwa [inv_inv] at h
  · have h := p2R_sum_analytic _ _ hpos fun n ↦ (p2R_physical_bound h0 h1 n).2
    rwa [inv_inv] at h

/-! ## cor:physicalexclusion -/

/-- A real point `0 < ξ < R` as a point of the complex disk. -/
theorem p2R_ofReal_mem_ball {ξ R : ℝ} (h : ξ ∈ Set.Ioo 0 R) : (ξ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h.1.le]
  exact h.2

/-- Points of an open set of reals accumulate at each of its points, also among the complex
numbers. -/
theorem p2R_frequently_real {J : Set ℝ} (hJ : IsOpen J) {c : ℝ} (hc : c ∈ J) {p : ℂ → Prop}
    (hp : ∀ ξ ∈ J, p ξ) : ∃ᶠ z in 𝓝[≠] (c : ℂ), p z := by
  have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx h ↦ hx (Complex.ofReal_injective h))
  refine htend.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds hc)] with x hx
  exact hp x hx

/-- Two functions analytic at the real point `c` that agree on an open set of reals containing
`c` agree near `c`. -/
theorem p2R_eventually_eq_of_real {J : Set ℝ} (hJ : IsOpen J) {c : ℝ} (hc : c ∈ J) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) (h : ∀ ξ ∈ J, f ξ = g ξ) :
    f =ᶠ[𝓝 (c : ℂ)] g :=
  (hf.frequently_eq_iff_eventually_eq hg).mp (p2R_frequently_real hJ hc h)

/-- Real derivatives of the restriction of an analytic function to an open set of reals. -/
theorem p2R_iteratedDeriv_real {J : Set ℝ} (hJ : IsOpen J) {f : ℂ → ℂ} {h : ℝ → ℂ}
    (hf : ∀ ξ ∈ J, AnalyticAt ℂ f ξ) (hfh : ∀ ξ ∈ J, h ξ = f ξ) (k : ℕ) :
    ∀ ξ ∈ J, iteratedDeriv k h ξ = iteratedDeriv k f ξ := by
  induction k with
  | zero =>
    intro ξ hξ
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    exact hfh ξ hξ
  | succ k ih =>
    intro ξ hξ
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : iteratedDeriv k h =ᶠ[𝓝 ξ] fun x : ℝ ↦ iteratedDeriv k f x := by
      filter_upwards [hJ.mem_nhds hξ] with x hx
      exact ih x hx
    rw [h1.deriv_eq]
    exact ((p2R_iteratedDeriv_analytic (hf ξ hξ) k).differentiableAt.hasDerivAt.comp_ofReal).deriv

/-- The generating functions at a transcendental `0 < y₀ < 1` have germs that are not
differentially algebraic at any point of the physical disk. -/
theorem p2R_physical_germ_transcendental {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1)
    (hy : Transcendental ℚ y₀) :
    ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
      ∀ c ∈ Metric.ball (0 : ℂ) ((1 - y₀) / 4),
        ¬ p2R_DAx (p2R_laurent ℂ c) (p2R_germAt c (p2R_sum G)) := by
  intro G hG c hc
  obtain ⟨hana, htay, -⟩ := p2R_physical_holomorphic h0 h1 G hG
  have hyC : Transcendental ℚ (y₀ : ℂ) :=
    p2Q_transcendental_map Complex.ofRealHom Complex.ofReal_injective hy
  have hk := p2Q_kernels_transcendental hyC
  refine p2R_local_transcendence hana ?_ hc
  rw [htay]
  rcases hG with rfl | rfl
  · exact hk.1
  · exact hk.2

/-- **cor:physicalexclusion** (audit I.55; App. I l.531-536). Let `0 < y₀ < 1` be transcendental
over `ℚ`, `ξ₀ = (1 - y₀)/4`, let `J ⊆ (0, ξ₀)` be open (for instance an open interval) and `c ∈ J`.
Let `R` be a function analytic at `c` that agrees on `J` with one of the generating functions
`𝓕(·, y₀)`, `𝓑(·, y₀)`. Then the germ of `R` at `c` belongs to none of the classes `𝒪`, `𝒢_H`,
`𝒢_DA` of germs at `c`. -/
theorem p2R_physicalexclusion {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (hy : Transcendental ℚ y₀)
    {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4)) {c : ℝ} (hc : c ∈ J)
    {R : ℂ → ℂ} (hR : AnalyticAt ℂ R c) :
    ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
      (∀ ξ ∈ J, R ξ = p2R_sum G ξ) →
        p2R_germAt c R ∉ p2R_classO (p2R_laurent ℂ (c : ℂ)) ∧
          p2R_germAt c R ∉ p2R_classGH (p2R_laurent ℂ (c : ℂ)) ∧
          ¬ p2R_GDA (p2R_laurent ℂ (c : ℂ)) (p2R_germAt c R) := by
  intro G hG hRG
  have hcb := p2R_ofReal_mem_ball (hJs hc)
  obtain ⟨hana, -, -⟩ := p2R_physical_holomorphic h0 h1 G hG
  have hEq : p2R_germAt c R = p2R_germAt c (p2R_sum G) :=
    congrArg (p2R_ofPS ℂ c) (p2R_taylor_congr
      (p2R_eventually_eq_of_real hJ hc hR (hana _ hcb) hRG))
  have hno := p2R_physical_germ_transcendental h0 h1 hy G hG c hcb
  rw [← hEq] at hno
  exact ⟨fun h ↦ hno (p2R_DA_of_DFin (p2R_classO_dfinite _ h)),
    fun h ↦ hno (p2R_DA_of_DFin (p2R_classGH_dfinite _ h)), fun h ↦ hno (p2R_GDA_da h)⟩

/-- **The display in the proof of cor:physicalexclusion** (l.541-548), for real functions. In the
situation of `p2R_physicalexclusion` let `J` be nonempty and let `h : ℝ → ℂ` agree on `J` with
`𝓕(·, y₀)` or `𝓑(·, y₀)`. Then no nonzero `P ∈ ℂ[ξ][Y_0, …, Y_r]` satisfies
`P(ξ, h(ξ), h'(ξ), …, h^{(r)}(ξ)) = 0` for all `ξ ∈ J` (real derivatives). In particular no function
that satisfies an algebraic differential equation over `ℂ(ξ)` on `J` represents one of the
generating functions there. -/
theorem p2R_physicalexclusion_ADE {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (hy : Transcendental ℚ y₀)
    {J : Set ℝ} (hJ : IsOpen J) (hJn : J.Nonempty) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4))
    {h : ℝ → ℂ} :
    ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
      (∀ ξ ∈ J, h ξ = p2R_sum G ξ) →
        ∀ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) ℂ[X]), P ≠ 0 →
          ¬ ∀ ξ ∈ J, MvPolynomial.eval₂ (Polynomial.evalRingHom (ξ : ℂ))
            (fun i : Fin (r + 1) ↦ iteratedDeriv i h ξ) P = 0 := by
  intro G hG hhG r P hP hzero
  obtain ⟨c, hc⟩ := hJn
  obtain ⟨hana, -, -⟩ := p2R_physical_holomorphic h0 h1 G hG
  have hf : ∀ ξ ∈ J, AnalyticAt ℂ (p2R_sum G) (ξ : ℂ) := fun ξ hξ ↦
    hana _ (p2R_ofReal_mem_ball (hJs hξ))
  refine p2R_physical_germ_transcendental h0 h1 hy G hG c (p2R_ofReal_mem_ball (hJs hc)) ?_
  refine p2R_ADE_germ (hf c hc) P hP (p2R_frequently_real hJ hc fun ξ hξ ↦ ?_)
  rw [← hzero ξ hξ, p2R_ADEval]
  congr 1
  funext i
  exact (p2R_iteratedDeriv_real hJ hf hhG i ξ hξ).symm

/-! ## The pressure in a field -/

/-- The elementary contribution to the pressure (l.551-552),
`log 2 + ½ log(ξ₀/ξ) - ¾ log y₀`, `ξ₀ = (1 - y₀)/4`. -/
def p2R_elementary (y₀ ξ : ℝ) : ℝ :=
  Real.log 2 + 1 / 2 * Real.log ((1 - y₀) / 4 / ξ) - 3 / 4 * Real.log y₀

/-- The same function of a complex variable near the positive axis. -/
def p2R_elementaryC (y₀ : ℝ) (z : ℂ) : ℂ :=
  ((Real.log 2 + 1 / 2 * Real.log ((1 - y₀) / 4) - 3 / 4 * Real.log y₀ : ℝ) : ℂ) -
    1 / 2 * Complex.log z

/-- On the positive axis the two functions agree. -/
theorem p2R_elementaryC_ofReal {y₀ ξ : ℝ} (h1 : y₀ < 1) (hξ : 0 < ξ) :
    p2R_elementaryC y₀ ξ = (p2R_elementary y₀ ξ : ℂ) := by
  have hpos : (0 : ℝ) < (1 - y₀) / 4 := by linarith
  rw [p2R_elementaryC, p2R_elementary, Real.log_div hpos.ne' hξ.ne', ← Complex.ofReal_log hξ.le]
  push_cast
  ring

/-- The complex elementary part is analytic near the positive axis, with derivative `-1/(2z)`. -/
theorem p2R_elementaryC_analytic (y₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    AnalyticAt ℂ (p2R_elementaryC y₀) c ∧
      ∀ᶠ z in 𝓝 (c : ℂ), iteratedDeriv 1 (p2R_elementaryC y₀) z = -(2 * z)⁻¹ ∧ z ≠ 0 := by
  have hslit : (c : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hc
  refine ⟨analyticAt_const.sub (analyticAt_const.mul (analyticAt_clog hslit)), ?_⟩
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit] with z hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine ⟨?_, hz0⟩
  rw [iteratedDeriv_one]
  have h2 : HasDerivAt (p2R_elementaryC y₀) (0 - 1 / 2 * z⁻¹) z :=
    (hasDerivAt_const z _).sub ((Complex.hasDerivAt_log hz).const_mul (1 / 2))
  rw [h2.deriv, zero_sub, mul_inv]
  ring

/-- The polynomial `2 ξ Y_1 + 1`. -/
def p2R_elementaryPoly : MvPolynomial (Fin 2) ℂ[X] :=
  MvPolynomial.C (2 * Polynomial.X) * MvPolynomial.X 1 + 1

/-- `2 ξ Y_1 + 1 ≠ 0`. -/
theorem p2R_elementaryPoly_ne_zero : p2R_elementaryPoly ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℂ[X])) h
  simp [p2R_elementaryPoly] at h1

/-- **Audit I.57, first clause** (l.551-553): the elementary part
`e(ξ) = log 2 + ½ log(ξ₀/ξ) - ¾ log y₀` of the pressure is differentially algebraic in `ξ`: it
satisfies `2 ξ e'(ξ) + 1 = 0` for `ξ > 0`, and its germ at every `c > 0` is differentially
algebraic over `ℂ(ξ)`. -/
theorem p2R_elementary_ADE {y₀ : ℝ} (h1 : y₀ < 1) :
    (∀ ξ : ℝ, 0 < ξ → HasDerivAt (p2R_elementary y₀) (-(2 * ξ)⁻¹) ξ) ∧
      ∀ c : ℝ, 0 < c → p2R_DAx (p2R_laurent ℂ (c : ℂ)) (p2R_germAt c (p2R_elementaryC y₀)) := by
  constructor
  · intro ξ hξ
    have hpos : (0 : ℝ) < (1 - y₀) / 4 := by linarith
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log 2 + 1 / 2 * (Real.log ((1 - y₀) / 4) - Real.log x) -
        3 / 4 * Real.log y₀) (1 / 2 * (0 - ξ⁻¹)) ξ :=
      ((((hasDerivAt_const ξ _).sub (Real.hasDerivAt_log hξ.ne')).const_mul (1 / 2)).const_add
        (Real.log 2)).sub_const _
    have h3 : p2R_elementary y₀ =ᶠ[𝓝 ξ] fun x : ℝ ↦
        Real.log 2 + 1 / 2 * (Real.log ((1 - y₀) / 4) - Real.log x) - 3 / 4 * Real.log y₀ := by
      filter_upwards [lt_mem_nhds hξ] with x hx
      rw [p2R_elementary, Real.log_div hpos.ne' (ne_of_gt hx)]
    have h4 := h2.congr_of_eventuallyEq h3
    rwa [show (1 / 2 * (0 - ξ⁻¹) : ℝ) = -(2 * ξ)⁻¹ by rw [mul_inv]; ring] at h4
  · intro c hc
    obtain ⟨hana, hder⟩ := p2R_elementaryC_analytic y₀ hc
    refine p2R_ADE_germ (r := 1) hana p2R_elementaryPoly p2R_elementaryPoly_ne_zero ?_
    refine Eventually.frequently ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hder] with z hz
    rw [p2R_ADEval, p2R_elementaryPoly, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, Fin.val_one, hz.1,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      mul_neg, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hz.2), neg_add_cancel]

/-- **The pressure in the magnetic coordinate** (l.551-554, with (eq:Kpressure)). For `0 < y₀ < 1`,
`K = -¼ log y₀` and a real field `h ≠ 0` put `ξ = ξ₀/cosh² h ∈ (0, ξ₀)`. Then
`ψ_{3D}(y₀, h) = log 2 + ½ log(ξ₀/ξ) - ¾ log y₀ - 𝓕(ξ, y₀)`; and every `ξ ∈ (0, ξ₀)` is of this form
with `h > 0`. -/
theorem p2R_pressure_coordinate {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) :
    (∀ h : ℝ, h ≠ 0 → (1 - y₀) / 4 / Real.cosh h ^ 2 ∈ Set.Ioo 0 ((1 - y₀) / 4) ∧
      ((p2D_psi y₀ h : ℝ) : ℂ) = p2R_elementary y₀ ((1 - y₀) / 4 / Real.cosh h ^ 2) -
        p2R_sum (p2Q_calF ℂ (y₀ : ℂ)) (((1 - y₀) / 4 / Real.cosh h ^ 2 : ℝ) : ℂ)) ∧
      ∀ ξ ∈ Set.Ioo 0 ((1 - y₀) / 4), ∃ h : ℝ, 0 < h ∧ ξ = (1 - y₀) / 4 / Real.cosh h ^ 2 := by
  obtain ⟨hK, hy, -⟩ := p2D_K_spec h0 h1.le
  have hpos : (0 : ℝ) < (1 - y₀) / 4 := by linarith
  have hd : exAE_d (p2D_K y₀) = (1 - y₀) / 4 := by rw [exAE_d, hy]
  constructor
  · intro h hh
    have hc1 : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh
    have hc2 : 1 < Real.cosh h ^ 2 := one_lt_pow₀ hc1 two_ne_zero
    have hmem : (1 - y₀) / 4 / Real.cosh h ^ 2 ∈ Set.Ioo 0 ((1 - y₀) / 4) :=
      ⟨by positivity, div_lt_self hpos hc2⟩
    refine ⟨hmem, ?_⟩
    set ξ : ℝ := (1 - y₀) / 4 / Real.cosh h ^ 2 with hξ
    -- the series of the library
    have hser := exAP_global_series (p2D_K y₀) hK h
    rw [hy, hd, ← hξ] at hser
    have hserC := Complex.hasSum_ofReal.mpr hser
    obtain ⟨-, -, hsum⟩ := p2R_physical_holomorphic h0 h1 _ (Set.mem_insert _ _)
    have h2 := hsum (ξ : ℂ) (p2R_ofReal_mem_ball hmem)
    have h3 := (hasSum_nat_add_iff' 1).mpr h2
    have hc0 : PowerSeries.coeff 0 (p2Q_calF ℂ (y₀ : ℂ)) = 0 := by
      rw [p2Q_calF, PowerSeries.coeff_mk, p2Q_B_zero, map_zero, mul_zero]
    rw [Finset.sum_range_one, hc0, zero_mul, sub_zero] at h3
    have h4 : (fun n : ℕ ↦ PowerSeries.coeff (n + 1) (p2Q_calF ℂ (y₀ : ℂ)) * (ξ : ℂ) ^ (n + 1)) =
        fun n : ℕ ↦ ((Polynomial.aeval y₀ (exAE_B (n + 1)) / ((n : ℝ) + 1) * ξ ^ (n + 1) : ℝ) :
          ℂ) := by
      funext n
      have hcast : Polynomial.aeval (y₀ : ℂ) (exAE_B (n + 1)) =
          ((Polynomial.aeval y₀ (exAE_B (n + 1)) : ℝ) : ℂ) :=
        Polynomial.aeval_algebraMap_apply ℂ y₀ (exAE_B (n + 1))
      rw [p2Q_calF, PowerSeries.coeff_mk, hcast, map_inv₀, map_natCast]
      push_cast
      ring
    rw [h4] at h3
    have h5 := h3.unique hserC
    rw [h5, p2R_elementary]
    have h6 : Real.log (2 * Real.cosh h) = Real.log 2 + Real.log (Real.cosh h) :=
      Real.log_mul two_ne_zero (by positivity)
    have h7 : (1 - y₀) / 4 / ξ = Real.cosh h ^ 2 := by
      rw [hξ]
      field_simp
    have h8 : Real.log (Real.cosh h ^ 2) = 2 * Real.log (Real.cosh h) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h6, h7, h8, p2D_psi, p2D_K]
    push_cast
    ring
  · intro ξ hξ
    have ht : 1 < (1 - y₀) / 4 / ξ := (one_lt_div hξ.1).mpr hξ.2
    have hs : 1 < Real.sqrt ((1 - y₀) / 4 / ξ) := Real.lt_sqrt_of_sq_lt (by simpa using ht)
    refine ⟨Real.arcosh (Real.sqrt ((1 - y₀) / 4 / ξ)), Real.arcosh_pos hs, ?_⟩
    rw [Real.cosh_arcosh hs.le, Real.sq_sqrt (by linarith), div_div_cancel₀ hpos.ne']

/-- **Audit I.57, second clause** (l.553-554: "the local exclusion also applies to the pressure in
this magnetic coordinate"). Let `0 < y₀ < 1` be transcendental over `ℚ` and let `Ψ(ξ)` be the
pressure at `y₀` as a function of `ξ = ξ₀/cosh² h`. Let `J ⊆ (0, ξ₀)` be open.

1. If `R` is analytic at `c ∈ J` and agrees with `Ψ` on `J`, then the germ of `R` at `c` lies in
   none of the classes `𝒪`, `𝒢_H`, `𝒢_DA`.
2. If `J` is nonempty, then `Ψ` satisfies on `J` no equation `P(ξ, Ψ, Ψ', …, Ψ^{(r)}) = 0` with a
   nonzero `P ∈ ℂ[ξ][Y_0, …, Y_r]`. -/
theorem p2R_pressure_exclusion {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (hy : Transcendental ℚ y₀)
    {Ψ : ℝ → ℝ} (hΨ : ∀ h : ℝ, 0 < h → Ψ ((1 - y₀) / 4 / Real.cosh h ^ 2) = p2D_psi y₀ h)
    {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4)) :
    (∀ c ∈ J, ∀ R : ℂ → ℂ, AnalyticAt ℂ R (c : ℂ) → (∀ ξ ∈ J, R (ξ : ℂ) = (Ψ ξ : ℂ)) →
      p2R_germAt c R ∉ p2R_classO (p2R_laurent ℂ (c : ℂ)) ∧
        p2R_germAt c R ∉ p2R_classGH (p2R_laurent ℂ (c : ℂ)) ∧
        ¬ p2R_GDA (p2R_laurent ℂ (c : ℂ)) (p2R_germAt c R)) ∧
    (J.Nonempty → ∀ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) ℂ[X]), P ≠ 0 →
      ¬ ∀ ξ ∈ J, MvPolynomial.eval₂ (Polynomial.evalRingHom (ξ : ℂ))
        (fun i : Fin (r + 1) ↦ iteratedDeriv i (fun x : ℝ ↦ (Ψ x : ℂ)) ξ) P = 0) := by
  set f : ℂ → ℂ := p2R_sum (p2Q_calF ℂ (y₀ : ℂ)) with hf
  have hFmem : p2Q_calF ℂ (y₀ : ℂ) ∈
      ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧) := Set.mem_insert _ _
  obtain ⟨hana, -, -⟩ := p2R_physical_holomorphic h0 h1 _ hFmem
  -- `Ψ = e - 𝓕` on `(0, ξ₀)`
  have hval : ∀ ξ ∈ J, (Ψ ξ : ℂ) = p2R_elementaryC y₀ ξ - f ξ := by
    intro ξ hξ
    obtain ⟨h, hh, hξh⟩ := (p2R_pressure_coordinate h0 h1).2 ξ (hJs hξ)
    rw [p2R_elementaryC_ofReal h1 (hJs hξ).1]
    rw [hξh, hΨ h hh]
    exact ((p2R_pressure_coordinate h0 h1).1 h hh.ne').2
  have hAn : ∀ ξ ∈ J, AnalyticAt ℂ (fun z ↦ p2R_elementaryC y₀ z - f z) (ξ : ℂ) := fun ξ hξ ↦
    (p2R_elementaryC_analytic y₀ (hJs hξ).1).1.sub (hana _ (p2R_ofReal_mem_ball (hJs hξ)))
  -- the germ of `e - 𝓕` is differentially transcendental at every point of `J`
  have hgerm : ∀ c ∈ J, ¬ p2R_DAx (p2R_laurent ℂ (c : ℂ))
      (p2R_germAt c fun z ↦ p2R_elementaryC y₀ z - f z) := by
    intro c hc h
    have hfc := hana _ (p2R_ofReal_mem_ball (hJs hc))
    have hec := (p2R_elementaryC_analytic y₀ (hJs hc).1).1
    refine p2R_physical_germ_transcendental h0 h1 hy _ hFmem c (p2R_ofReal_mem_ball (hJs hc)) ?_
    have h2 : p2R_taylor c (fun z ↦ p2R_elementaryC y₀ z - f z) =
        p2R_taylor c (p2R_elementaryC y₀) - p2R_taylor c f := p2R_taylor_sub hec hfc
    have h3 : p2R_germAt c f = p2R_germAt c (p2R_elementaryC y₀) -
        p2R_germAt c fun z ↦ p2R_elementaryC y₀ z - f z := by
      rw [p2R_germAt, p2R_germAt, p2R_germAt, h2, map_sub, sub_sub_cancel]
    rw [h3]
    exact p2R_DA_sub (p2R_rat_stable _) ((p2R_elementary_ADE h1).2 c (hJs hc).1) h
  constructor
  · intro c hc R hR hRΨ
    have hEq : p2R_germAt c R = p2R_germAt c fun z ↦ p2R_elementaryC y₀ z - f z :=
      congrArg (p2R_ofPS ℂ c) (p2R_taylor_congr (p2R_eventually_eq_of_real hJ hc hR (hAn c hc)
        fun ξ hξ ↦ (hRΨ ξ hξ).trans (hval ξ hξ)))
    have hno := hgerm c hc
    rw [← hEq] at hno
    exact ⟨fun h ↦ hno (p2R_DA_of_DFin (p2R_classO_dfinite _ h)),
      fun h ↦ hno (p2R_DA_of_DFin (p2R_classGH_dfinite _ h)), fun h ↦ hno (p2R_GDA_da h)⟩
  · rintro ⟨c, hc⟩ r P hP hzero
    refine hgerm c hc (p2R_ADE_germ (hAn c hc) P hP (p2R_frequently_real hJ hc fun ξ hξ ↦ ?_))
    rw [← hzero ξ hξ, p2R_ADEval]
    congr 1
    funext i
    exact (p2R_iteratedDeriv_real hJ hAn hval i ξ hξ).symm

/-- **Audit I.57, third clause** (l.554-555): for fixed `J > 0` every open interval `(a, b)` of
positive temperatures contains a temperature `T` at which `y₀ = e^{-4J/T}` is transcendental over
`ℚ`; and `0 < y₀ < 1` there. (`T` is measured in units with Boltzmann constant one, `K = J/T`.) -/
theorem p2R_transcendental_temperature {J a b : ℝ} (hJ : 0 < J) (ha : 0 ≤ a) (hab : a < b) :
    ∃ T ∈ Set.Ioo a b, Transcendental ℚ (Real.exp (-4 * (J / T))) ∧
      0 < Real.exp (-4 * (J / T)) ∧ Real.exp (-4 * (J / T)) < 1 := by
  set g : ℝ → ℝ := fun T ↦ Real.exp (-4 * (J / T)) with hg
  have hinj : Set.InjOn g (Set.Ioo a b) := by
    intro s hs t ht hst
    have hs0 : s ≠ 0 := (ha.trans_lt hs.1).ne'
    have ht0 : t ≠ 0 := (ha.trans_lt ht.1).ne'
    have h1 : J / s = J / t := by
      have := Real.exp_injective hst
      linarith
    rw [div_eq_div_iff hs0 ht0] at h1
    exact (mul_left_cancel₀ hJ.ne' h1).symm
  by_contra hcon
  push Not at hcon
  have hsub : g '' Set.Ioo a b ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    rintro _ ⟨T, hT, rfl⟩
    by_contra halg
    have hT0 : 0 < T := ha.trans_lt hT.1
    have h2 := hcon T hT halg (Real.exp_pos _)
    have h3 : Real.exp (-4 * (J / T)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < J / T := div_pos hJ hT0
      linarith
    exact absurd h3 (not_lt.mpr h2)
  have hcount : (Set.Ioo a b).Countable :=
    Set.countable_of_injective_of_countable_image hinj ((Algebraic.countable ℚ ℝ).mono hsub)
  exact (Cardinal.Real.Ioo_countable_iff.mp hcount).not_gt hab

end

end Ising3D
