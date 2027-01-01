import Ising.Shared.LowTemperature.Extensions.Slice

/-!
# The low-temperature obstruction, supplements: the logarithm on the slit disc

Tools for functions of `u` on the slit disc `{|u| < r, u ∉ (-∞, 0]}` (principal branches):

* locality of the Euler jets `θ^a` (`lowTX_theta_iterate_congr`), holomorphy of polynomial
  expressions in holomorphic jets (`lowTX_analytic_eval₂`), and the identity theorem from the
  slit disc to the full disc (`lowTX_eq_zero_on_ball_of_slit`);
* **monodromy of the logarithm** (`lowTX_log_free`): if a polynomial relation
  `P(u; A - ½ log u + J₀(u), J₁(u), J₂(u), …) = 0` holds on the slit disc, with `J_a` holomorphic
  on the full disc, then `P(u; w, J₁(u), …) = 0` for every `w ∈ ℂ`. Proof: in the variable
  `z = log u` the relation is holomorphic on the half-plane `Re z < log r` and vanishes on the
  strip `|Im z| < π`, hence everywhere; `z ↦ z + 2πi m` fixes `u = e^z` and moves
  `A - z/2` by `-πi m`, so `P(u; ·, J₁(u), …)` has infinitely many roots.

Application (corollary `lt:cor:slices`, full pressure): for transcendental `q₀` with `|q₀| < ρ`,
`q₀ ∉ (-∞, 0]`, the slice `u ↦ 𝒫(q₀, u) = -¼ log q₀ - ½ log u + F(q₀, u)` satisfies no algebraic
differential equation in `θ = u d/du` over `ℂ(u)` on any slit disc of radius `r ≤ ρ`: its jets
are `𝒫, -½ + θF, θ²F, …`; a relation gives one for `F(q₀, ·)` with `Y₁ ↦ Y₁ - ½`, on the full
disc by the identity theorem, contradicting `lowTX_slice_not_ADEOnDisc`.
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace Ising3D

/-- The slit disc `{u : |u| < r, u ∉ (-∞, 0]}`. -/
def lowTX_slitDisc (r : ℝ) : Set ℂ := {v | ‖v‖ < r ∧ v ∈ Complex.slitPlane}

/-- `g` satisfies an algebraic differential equation in `θ = u d/du` over `ℂ(u)` on the slit
disc of radius `r`. -/
def lowTX_ADEEulerOnSlit (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ u : ℂ, ‖u‖ < r → u ∈ Complex.slitPlane →
    MvPolynomial.eval₂ (Polynomial.evalRingHom u) (fun a ↦ (lowTX_theta^[a] g) u) P = 0

/-- The slit disc is open. -/
theorem lowTX_isOpen_slitDisc (r : ℝ) : IsOpen (lowTX_slitDisc r) := by
  have h : lowTX_slitDisc r = Metric.ball 0 r ∩ Complex.slitPlane := by
    ext v
    simp [lowTX_slitDisc]
  rw [h]
  exact Metric.isOpen_ball.inter Complex.isOpen_slitPlane

/-- Locality of the Euler derivative. -/
theorem lowTX_theta_congr {g h : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hgh : ∀ v ∈ S, g v = h v) : ∀ v ∈ S, lowTX_theta g v = lowTX_theta h v := by
  intro v hv
  rw [lowTX_theta, lowTX_theta, Filter.EventuallyEq.deriv_eq]
  filter_upwards [hS.mem_nhds hv] with w hw
  exact hgh w hw

/-- Locality of the iterated Euler derivatives. -/
theorem lowTX_theta_iterate_congr {g h : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hgh : ∀ v ∈ S, g v = h v) (a : ℕ) :
    ∀ v ∈ S, (lowTX_theta^[a] g) v = (lowTX_theta^[a] h) v := by
  induction a with
  | zero => exact hgh
  | succ a ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lowTX_theta_congr hS ih v hv

/-- Polynomial expressions in holomorphic functions are holomorphic. -/
theorem lowTX_analytic_eval₂ {U : Set ℂ} {k : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k U)
    {g : ℕ → ℂ → ℂ} (hg : ∀ a, AnalyticOnNhd ℂ (g a) U) (P : MvPolynomial ℕ ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun z ↦ MvPolynomial.eval₂ (Polynomial.evalRingHom (k z)) (fun a ↦ g a z) P) U := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    have h := hk.aeval_polynomial p
    simpa only [Polynomial.coe_aeval_eq_eval] using h
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (hg n)

/-- **Identity theorem from the slit disc.** A function holomorphic on the disc and vanishing
on the slit disc vanishes on the disc. -/
theorem lowTX_eq_zero_on_ball_of_slit {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (h0 : ∀ v ∈ lowTX_slitDisc r, f v = 0) :
    ∀ v ∈ Metric.ball (0 : ℂ) r, f v = 0 := by
  have hz : ((r / 2 : ℝ) : ℂ) ∈ lowTX_slitDisc r := by
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  have hev : f =ᶠ[𝓝 ((r / 2 : ℝ) : ℂ)] 0 := by
    filter_upwards [(lowTX_isOpen_slitDisc r).mem_nhds hz] with w hw
    exact h0 w hw
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.2 hz.1
  intro v hv
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hmem hev hv

/-- **Strip extension.** A function holomorphic on the half-plane `Re z < c` and vanishing on
the strip `|Im z| < π` vanishes on the half-plane. -/
theorem lowTX_strip {c : ℝ} {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h {z | z.re < c})
    (h0 : ∀ z : ℂ, z.re < c → |z.im| < Real.pi → h z = 0) :
    ∀ z : ℂ, z.re < c → h z = 0 := by
  set z₀ : ℂ := ((c - 1 : ℝ) : ℂ) with hz₀
  have hz₀U : z₀.re < c := by simp [hz₀]
  have hopen : IsOpen {z : ℂ | z.re < c ∧ |z.im| < Real.pi} :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hmem : z₀ ∈ {z : ℂ | z.re < c ∧ |z.im| < Real.pi} :=
    ⟨hz₀U, by simp [hz₀, Real.pi_pos]⟩
  have hev : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact h0 w hw.1 hw.2
  intro z hz
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_lt c).isPreconnected hz₀U hev hz

/-- On the strip, `e^z` lies in the slit plane and `log e^z = z`. -/
theorem lowTX_exp_strip {z : ℂ} (hz : |z.im| < Real.pi) :
    Complex.exp z ∈ Complex.slitPlane ∧ Complex.log (Complex.exp z) = z := by
  have h1 : -Real.pi < z.im := by linarith [neg_abs_le z.im]
  have h2 : z.im < Real.pi := lt_of_abs_lt hz
  have hlog := Complex.log_exp h1 h2.le
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, Complex.exp_ne_zero z⟩, hlog⟩
  rw [← Complex.log_im, hlog]
  exact h2.ne

/-- On the half-plane `Re z < log r`, `|e^z| < r`. -/
theorem lowTX_norm_exp_lt {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.re < Real.log r) :
    ‖Complex.exp z‖ < r := by
  rw [Complex.norm_exp]
  calc Real.exp z.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hz
    _ = r := Real.exp_log hr

/-- A polynomial with the roots `w₀ + m c`, `m ∈ ℕ`, `c ≠ 0`, is zero. -/
theorem lowTX_poly_eq_zero {p : ℂ[X]} {w₀ c : ℂ} (hc : c ≠ 0)
    (h : ∀ m : ℕ, p.eval (w₀ + m * c) = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot p ?_
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ w₀ + m * c) ?_ fun m ↦ h m
  intro m n hmn
  have := mul_right_cancel₀ hc (add_left_cancel hmn)
  exact_mod_cast this

/-- Evaluating a polynomial in one free jet variable. -/
theorem lowTX_eval_freePoly (P : MvPolynomial ℕ ℂ[X]) (v w : ℂ) (J : ℕ → ℂ) :
    (MvPolynomial.eval₂ (Polynomial.C.comp (Polynomial.evalRingHom v))
        (fun a ↦ if a = 0 then Polynomial.X else Polynomial.C (J a)) P).eval w =
      MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ if a = 0 then w else J a) P := by
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c <;> simp
  · funext a
    by_cases ha : a = 0 <;> simp [ha]

/-- **Monodromy of the logarithm.** -/
theorem lowTX_log_free {r : ℝ} (hr : 0 < r) {A : ℂ} {J : ℕ → ℂ → ℂ}
    (hJ : ∀ a, AnalyticOnNhd ℂ (J a) (Metric.ball 0 r)) (P : MvPolynomial ℕ ℂ[X])
    (h : ∀ v ∈ lowTX_slitDisc r, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ if a = 0 then A - (1 / 2) * Complex.log v + J 0 v else J a v) P = 0) :
    ∀ v ∈ lowTX_slitDisc r, ∀ w : ℂ, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ if a = 0 then w else J a v) P = 0 := by
  set U : Set ℂ := {z | z.re < Real.log r} with hU
  have hexpU : ∀ z ∈ U, Complex.exp z ∈ Metric.ball (0 : ℂ) r := fun z hz ↦
    mem_ball_zero_iff.2 (lowTX_norm_exp_lt hr hz)
  have hJexp : ∀ a, AnalyticOnNhd ℂ (fun z ↦ J a (Complex.exp z)) U := fun a z hz ↦
    AnalyticAt.comp (f := Complex.exp) (hJ a _ (hexpU z hz)) analyticAt_cexp
  set H : ℂ → ℂ := fun z ↦ MvPolynomial.eval₂ (Polynomial.evalRingHom (Complex.exp z))
    (fun a ↦ if a = 0 then A - (1 / 2) * z + J 0 (Complex.exp z) else J a (Complex.exp z)) P
    with hH
  have hHan : AnalyticOnNhd ℂ H U := by
    refine lowTX_analytic_eval₂ (fun z _ ↦ analyticAt_cexp) (fun a ↦ ?_) P
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte]
      exact (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).add (hJexp 0)
    · simp only [ha, ↓reduceIte]
      exact hJexp a
  have hH0 : ∀ z : ℂ, z.re < Real.log r → H z = 0 := by
    refine lowTX_strip hHan fun z hz hzi ↦ ?_
    obtain ⟨hs, hlog⟩ := lowTX_exp_strip hzi
    have := h (Complex.exp z) ⟨lowTX_norm_exp_lt hr hz, hs⟩
    rw [hlog] at this
    exact this
  intro v hv w
  have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.2
  set p : ℂ[X] := MvPolynomial.eval₂ (Polynomial.C.comp (Polynomial.evalRingHom v))
    (fun a ↦ if a = 0 then Polynomial.X else Polynomial.C (J a v)) P with hp
  have hroot : ∀ m : ℕ, p.eval ((A - (1 / 2) * Complex.log v + J 0 v) +
      m * (-(Real.pi * Complex.I))) = 0 := by
    intro m
    set z : ℂ := Complex.log v + m * (2 * Real.pi * Complex.I) with hz
    have hzre : z.re < Real.log r := by
      have : z.re = Real.log ‖v‖ := by simp [hz, Complex.log_re]
      rw [this]
      exact Real.log_lt_log (norm_pos_iff.2 hv0) hv.1
    have hez : Complex.exp z = v := by
      rw [hz, Complex.exp_add, Complex.exp_log hv0, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hHz := hH0 z hzre
    simp only [hH] at hHz
    rw [hez] at hHz
    rw [hp, lowTX_eval_freePoly]
    convert hHz using 2
    funext a
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, hz]
      ring
    · simp [ha]
  have hp0 : p = 0 := lowTX_poly_eq_zero
    (neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero))
    hroot
  have := lowTX_eval_freePoly P v w (fun a ↦ J a v)
  rw [← this, ← hp, hp0, Polynomial.eval_zero]

/-- The substitution `Y_i ↦ Y_i + c` of one jet variable. -/
noncomputable def lowTX_shiftAt {A : Type*} [CommRing A] (i : ℕ) (c : A) (a : ℕ) :
    MvPolynomial ℕ A :=
  if a = i then MvPolynomial.X a + MvPolynomial.C c else MvPolynomial.X a

/-- `Y_i ↦ Y_i - c` undoes `Y_i ↦ Y_i + c`. -/
theorem lowTX_bind_shiftAt {A : Type*} [CommRing A] (i : ℕ) (c : A) (P : MvPolynomial ℕ A) :
    MvPolynomial.aeval (lowTX_shiftAt i (-c)) (MvPolynomial.aeval (lowTX_shiftAt i c) P) = P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun a ↦ MvPolynomial.aeval (lowTX_shiftAt i (-c)) (lowTX_shiftAt i c a)) =
      MvPolynomial.X := by
    funext a
    by_cases ha : a = i
    · subst ha
      simp [lowTX_shiftAt]
    · simp [lowTX_shiftAt, ha]
  rw [h, MvPolynomial.aeval_X_left_apply]

/-- Evaluating after a substitution. -/
theorem lowTX_eval₂_aeval (f : ℂ[X] →+* ℂ) (g : ℕ → ℂ)
    (s : ℕ → MvPolynomial ℕ ℂ[X]) (P : MvPolynomial ℕ ℂ[X]) :
    MvPolynomial.eval₂ f g (MvPolynomial.aeval s P) =
      MvPolynomial.eval₂ f (fun a ↦ MvPolynomial.eval₂ f g (s a)) P := by
  have h := MvPolynomial.map_aeval s (MvPolynomial.eval₂Hom f g) P
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C] at h
  exact h

/-! ## The full pressure on slices -/

/-- The slice `u ↦ F(q₀, u)` and its Euler jets are holomorphic on the disc of radius `ρ`. -/
theorem lowTX_analytic_sliceJet {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) (a : ℕ) :
    AnalyticOnNhd ℂ (lowTX_theta^[a] fun v ↦ lowTA_F (q₀, v)) (Metric.ball 0 lowTA_rho) :=
  lowTX_DS1_analytic (lowTX_DS1_iterTheta (lowTX_DS1_sliceF hq) lowTA_rho_pos a) lowTA_rho_pos

/-- The Euler jets of the full-pressure slice on the slit disc:
`θ^{a+1} 𝒫(q₀, ·) = [a = 0] (-½) + θ^{a+1} F(q₀, ·)`. -/
theorem lowTX_pressureSlice_jet {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) {r : ℝ} (hrρ : r ≤ lowTA_rho)
    (a : ℕ) : ∀ v ∈ lowTX_slitDisc r,
      (lowTX_theta^[a + 1] fun u ↦ lowTX_pressure (q₀, u)) v =
        (if a = 0 then -(1 / 2) else 0) + (lowTX_theta^[a + 1] fun u ↦ lowTA_F (q₀, u)) v := by
  have hball : ∀ v ∈ lowTX_slitDisc r, v ∈ Metric.ball (0 : ℂ) lowTA_rho := fun v hv ↦
    mem_ball_zero_iff.2 (hv.1.trans_le hrρ)
  induction a with
  | zero =>
    intro v hv
    simp only [zero_add, Function.iterate_one, ↓reduceIte]
    have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.2
    have hf := (lowTX_analytic_sliceJet hq 0 v (hball v hv)).differentiableAt.hasDerivAt
    simp only [Function.iterate_zero, id] at hf
    have hd : HasDerivAt (fun u ↦ lowTX_pressure (q₀, u))
        (0 - (1 / 2) * v⁻¹ + deriv (fun u ↦ lowTA_F (q₀, u)) v) v :=
      ((hasDerivAt_const v (-(1 / 4) * Complex.log q₀)).sub
        ((Complex.hasStrictDerivAt_log hv.2).hasDerivAt.const_mul (1 / 2))).add hf
    rw [lowTX_theta, hd.deriv, lowTX_theta]
    field_simp
    ring
  | succ a ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (a + 1)]
    rw [lowTX_theta_congr (lowTX_isOpen_slitDisc r) ih v hv]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add, lowTX_theta]
    rw [deriv_const_add]

/-- **Full pressure on slices.** For transcendental `q₀` with `|q₀| < ρ`, the slice
`u ↦ 𝒫(q₀, u)` satisfies no algebraic differential equation in `θ = u d/du` over `ℂ(u)` on the
slit disc of any radius `0 < r ≤ ρ`. -/
theorem lowTX_pressureSlice_not_ADE (q₀ : ℂ) (htr : Transcendental ℚ q₀)
    (hq : ‖q₀‖ < lowTA_rho) (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTX_ADEEulerOnSlit (fun u ↦ lowTX_pressure (q₀, u)) r := by
  rintro ⟨P, hP0, hP⟩
  set f : ℂ → ℂ := fun u ↦ lowTA_F (q₀, u) with hf
  set J : ℕ → ℂ → ℂ := fun a u ↦ (if a = 1 then -(1 / 2) else 0) + (lowTX_theta^[a] f) u
    with hJ
  have hfan : ∀ a, AnalyticOnNhd ℂ (lowTX_theta^[a] f) (Metric.ball 0 r) := fun a ↦
    (lowTX_analytic_sliceJet hq a).mono (Metric.ball_subset_ball hrρ)
  have hJan : ∀ a, AnalyticOnNhd ℂ (J a) (Metric.ball 0 r) := fun a ↦
    analyticOnNhd_const.add (hfan a)
  have hrel : ∀ v ∈ lowTX_slitDisc r, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ if a = 0 then -(1 / 4) * Complex.log q₀ - (1 / 2) * Complex.log v + J 0 v
        else J a v) P = 0 := by
    intro v hv
    have h := hP v hv.1 hv.2
    convert h using 2
    funext a
    rcases a with _ | a
    · simp [hJ, hf, lowTX_pressure]
    · rw [lowTX_pressureSlice_jet hq hrρ a v hv]
      simp [hJ, hf]
  have hfree := lowTX_log_free hr hJan P hrel
  set P' := MvPolynomial.aeval (lowTX_shiftAt 1 (Polynomial.C (-(1 / 2) : ℂ))) P with hP'
  have hP'0 : P' ≠ 0 := fun h0 ↦ hP0 (by
    rw [← lowTX_bind_shiftAt 1 (Polynomial.C (-(1 / 2) : ℂ)) P, ← hP', h0, map_zero])
  have hrelf : ∀ v ∈ lowTX_slitDisc r, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ (lowTX_theta^[a] f) v) P' = 0 := by
    intro v hv
    rw [hP', lowTX_eval₂_aeval]
    convert hfree v hv (f v) using 2
    funext a
    by_cases h1 : a = 1
    · subst h1
      simp [lowTX_shiftAt, hJ]
      ring
    · by_cases h0 : a = 0
      · subst h0
        simp [lowTX_shiftAt]
      · simp [lowTX_shiftAt, hJ, h0, h1]
  have hdisc : ∀ v : ℂ, ‖v‖ < r → MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun a ↦ (lowTX_theta^[a] f) v) P' = 0 := fun v hv ↦
    lowTX_eq_zero_on_ball_of_slit hr
      (lowTX_analytic_eval₂ (k := fun z ↦ z) analyticOnNhd_id hfan P') hrelf v
      (mem_ball_zero_iff.2 hv)
  exact (lowTX_slice_not_ADEOnDisc q₀ hq htr r hr hrρ).2 ⟨P', hP'0, hdisc⟩

end Ising3D
