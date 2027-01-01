import Ising.Shared.LowTemperature.PolymerExpansion.Branch

/-!
# Slices of the full low-temperature pressure on arbitrary logarithm branches (gap C-LS3)

`manuscript/ising_obstructions_combined.tex`, Corollary `lt:cor:slices` (l.1325-1327), last
sentence: "The conclusions of Corollary `lt:cor:thermo` hold on the corresponding chosen
branches as well", for the full pressure `𝒫_LT = -¼ log Q - ½ log V + 𝓕_LT`
(`lt:eq:fullpressure`, l.1297-1303: "its statements refer to compatible local logarithm branches
on the punctured domain") and the full partition function per site
`𝒵_LT = Q^{-1/4} V^{-1/2} 𝒢_LT`, on the slice `Q = Q₀`, `Q₀` transcendental, `|Q₀| < e^{-24}`.

The library had these slices only for the principal branches on the slit discs
`{|V| < r, V ∉ (-∞, 0]}` (`combR_lowT_fullSlice_not_ADE`). Here:

* `combQ2L_puncturedDisc r = {0 < |V| < r}`; `combQ2L_ADEEulerOn g U`, `combQ2L_ADEOrdOn g U`:
  a nonzero polynomial with coefficients in `ℂ[V]` vanishes on the jets of `g` for `θ = V d/dV`,
  resp. `d/dV`, at every point of `U ⊆ ℂ`; `combQ2L_DFiniteEulerOn`, `combQ2L_DFiniteOrdOn`: the
  linear versions.
* `combQ2L_IsLogBranch U ℓ`: `ℓ` is continuous on `U` with `exp ℓ(V) = V` there.
* `combQ2L_slice_oneVar`: for every nonempty open subset `U` of the punctured disc of radius
  `e^{-24}`, every branch `ℓ` of `log V` on `U`, every constant `c` and every constant `B ≠ 0`,
  the functions `c - ½ ℓ(V) + 𝓕_LT(Q₀, V)` and `B e^{-ℓ(V)/2} e^{𝓕_LT(Q₀, V)}` satisfy no
  algebraic differential equation over `ℂ(V)` on `U`, for `θ` or `d/dV` (the factors
  `-¼ log Q₀`, `Q₀^{-1/4}` are constants on a slice).
* `combQ2L_IsSliceBranch Q₀ U ℓ_Q ℓ_V`: the restrictions to the slice `Q = Q₀` of two functions
  `ℓ_Q`, `ℓ_V` on `ℂ²` are continuous on `U` with `exp ℓ_Q(Q₀, V) = Q₀`, `exp ℓ_V(Q₀, V) = V`.
  `combQ2L_slice_branch`: then the slices `V ↦ 𝒫_LT(Q₀, V)`, `V ↦ 𝒵_LT(Q₀, V)` of
  `combQL_pressure ℓ_Q ℓ_V`, `combQL_partitionZ ℓ_Q ℓ_V` (the objects of
  `combQL_main_fullPressure`) satisfy no algebraic differential equation over `ℂ(V)` on `U`;
  `combQ2L_slice_branch_not_DFinite`: nor a linear one.
* `combQ2L_slice_of_branch`: in particular for the slice of any open subset `W` of the punctured
  polydisc carrying logarithm branches in the sense of `combQL_IsLogBranch` - "the corresponding
  chosen branches".
* `combQ2L_slice_branch_principal`: the principal branches on a slit disc are an instance.

Proof. Near a point of `U` off the negative real axis the branch `ℓ` differs from the principal
logarithm by a constant, and `ℓ_Q(Q₀, ·)` is constant; so there the functions are `a + b g₀`
with `b ≠ 0` and `g₀` the principal slice. A relation on that neighbourhood becomes, after the
affine substitution `combR_lowTF_affSub`, a relation for `g₀`, which extends to the whole slit
disc of radius `e^{-24}` by the identity theorem (`combQ2L_transfer`) and is excluded by
`lowTX_pressureSlice_not_ADE`, `lowTX_sqrtSlice_not_ADE`. Relations in `d/dV` are first turned
into relations in `θ` (`combR_lowTF_euler_of_ord`).
-/

set_option autoImplicit false

open scoped Polynomial
open Filter Topology

namespace Ising3D

/-- The punctured disc `{V : 0 < |V| < r}`. -/
def combQ2L_puncturedDisc (r : ℝ) : Set ℂ := {v | v ≠ 0 ∧ ‖v‖ < r}

/-- `g` satisfies an algebraic differential equation over `ℂ(V)` in `θ = V d/dV` on the set
`U`: a nonzero polynomial with coefficients in `ℂ[V]` vanishes on `g, θg, θ²g, …` at every
point of `U`. -/
def combQ2L_ADEEulerOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ v ∈ U,
    MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ (lowTX_theta^[a] g) v) P = 0

/-- The same with the ordinary derivative `d/dV`. -/
def combQ2L_ADEOrdOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ v ∈ U,
    MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ (deriv^[a] g) v) P = 0

/-- `g` is D-finite over `ℂ(V)` on `U` (Euler form): a nonzero linear relation
`Σ_i a_i(V) θ^i g = 0` with polynomial coefficients holds at every point of `U`. -/
def combQ2L_DFiniteEulerOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ v ∈ U,
    (a.sum fun i c ↦ c.eval v * (lowTX_theta^[i] g) v) = 0

/-- The same with the ordinary derivative `d/dV`. -/
def combQ2L_DFiniteOrdOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ v ∈ U, (a.sum fun i c ↦ c.eval v * (deriv^[i] g) v) = 0

/-- A function that is D-finite on `U` (Euler form) satisfies an algebraic differential
equation there. -/
theorem combQ2L_ADEEulerOn_of_DFinite {g : ℂ → ℂ} {U : Set ℂ}
    (h : combQ2L_DFiniteEulerOn g U) : combQ2L_ADEEulerOn g U := by
  obtain ⟨a, ha, hS⟩ := h
  exact ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, fun v hv ↦ by
    rw [combR_lowTF_eval₂_linPoly]
    exact hS v hv⟩

/-- The same for the ordinary derivative. -/
theorem combQ2L_ADEOrdOn_of_DFinite {g : ℂ → ℂ} {U : Set ℂ}
    (h : combQ2L_DFiniteOrdOn g U) : combQ2L_ADEOrdOn g U := by
  obtain ⟨a, ha, hS⟩ := h
  exact ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, fun v hv ↦ by
    rw [combR_lowTF_eval₂_linPoly]
    exact hS v hv⟩

/-- A relation on a set holds on every subset (Euler form). -/
theorem combQ2L_ADEEulerOn_mono {g : ℂ → ℂ} {U N : Set ℂ} (hNU : N ⊆ U)
    (h : combQ2L_ADEEulerOn g U) : combQ2L_ADEEulerOn g N := by
  obtain ⟨P, hP0, hP⟩ := h
  exact ⟨P, hP0, fun v hv ↦ hP v (hNU hv)⟩

/-- A relation on a set holds on every subset (ordinary form). -/
theorem combQ2L_ADEOrdOn_mono {g : ℂ → ℂ} {U N : Set ℂ} (hNU : N ⊆ U)
    (h : combQ2L_ADEOrdOn g U) : combQ2L_ADEOrdOn g N := by
  obtain ⟨P, hP0, hP⟩ := h
  exact ⟨P, hP0, fun v hv ↦ hP v (hNU hv)⟩

/-- Locality: on an open set a relation in `θ` depends only on the values of the function
there. -/
theorem combQ2L_ADEEulerOn_congr {g g' : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N)
    (h : ∀ v ∈ N, g v = g' v) (hA : combQ2L_ADEEulerOn g N) : combQ2L_ADEEulerOn g' N := by
  obtain ⟨P, hP0, hP⟩ := hA
  refine ⟨P, hP0, fun v hv ↦ ?_⟩
  have hj : (fun a ↦ (lowTX_theta^[a] g') v) = fun a ↦ (lowTX_theta^[a] g) v :=
    funext fun a ↦ (lowTX_theta_iterate_congr hN h a v hv).symm
  rw [hj]
  exact hP v hv

/-- Locality of the iterated ordinary derivatives. -/
theorem combQ2L_deriv_iterate_congr {g g' : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N)
    (h : ∀ v ∈ N, g v = g' v) (a : ℕ) : ∀ v ∈ N, (deriv^[a] g) v = (deriv^[a] g') v := by
  induction a with
  | zero => exact h
  | succ a ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hN.mem_nhds hv] with w hw
    exact ih w hw

/-- Locality: on an open set a relation in `d/dV` depends only on the values of the function
there. -/
theorem combQ2L_ADEOrdOn_congr {g g' : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N)
    (h : ∀ v ∈ N, g v = g' v) (hA : combQ2L_ADEOrdOn g N) : combQ2L_ADEOrdOn g' N := by
  obtain ⟨P, hP0, hP⟩ := hA
  refine ⟨P, hP0, fun v hv ↦ ?_⟩
  have hj : (fun a ↦ (deriv^[a] g') v) = fun a ↦ (deriv^[a] g) v :=
    funext fun a ↦ (combQ2L_deriv_iterate_congr hN h a v hv).symm
  rw [hj]
  exact hP v hv

/-- `θ (a + b f) = b θ f`. -/
theorem combQ2L_theta_affine (f : ℂ → ℂ) (a b : ℂ) :
    lowTX_theta (fun v ↦ a + b * f v) = fun v ↦ b * lowTX_theta f v := by
  funext v
  simp only [lowTX_theta]
  rw [deriv_const_add, deriv_const_mul_field]
  ring

/-- **Transfer of a relation from a small open set, one variable.** If `g = a + b g₀` (`b ≠ 0`)
on a nonempty open subset `N` of a connected open set `W` on which `g₀` is holomorphic, then an
algebraic differential equation in `θ` over `ℂ(V)` for `g` on `N` gives one for `g₀` on all of
`W`. -/
theorem combQ2L_transfer {W N : Set ℂ} (hW : IsPreconnected W) (hN : IsOpen N) (hNW : N ⊆ W)
    (hNne : N.Nonempty) {g g₀ : ℂ → ℂ} (hg₀ : AnalyticOnNhd ℂ g₀ W) {a b : ℂ} (hb : b ≠ 0)
    (hg : ∀ v ∈ N, g v = a + b * g₀ v) (h : combQ2L_ADEEulerOn g N) :
    combQ2L_ADEEulerOn g₀ W := by
  obtain ⟨P, hP, h⟩ := h
  have hjet : ∀ k, ∀ v ∈ N,
      (lowTX_theta^[k] g) v = (lowTX_theta^[k] fun v ↦ a + b * g₀ v) v :=
    fun k ↦ lowTX_theta_iterate_congr hN hg k
  have hmul : ∀ (k : ℕ) (f : ℂ → ℂ),
      (lowTX_theta^[k] fun v ↦ b * f v) = fun v ↦ b * (lowTX_theta^[k] f) v := by
    intro k
    induction k with
    | zero => exact fun f ↦ rfl
    | succ k ih =>
      intro f
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have := combQ2L_theta_affine (lowTX_theta^[k] f) 0 b
      simpa only [zero_add] using this
  have hsucc : ∀ k, (lowTX_theta^[k + 1] fun v ↦ a + b * g₀ v) =
      fun v ↦ b * (lowTX_theta^[k + 1] g₀) v := by
    intro k
    rw [Function.iterate_succ_apply, combQ2L_theta_affine, hmul, Function.iterate_succ_apply]
  set P' : MvPolynomial ℕ ℂ[X] :=
    MvPolynomial.aeval (combR_lowTF_affSub (Polynomial.C a) (Polynomial.C b)) P with hP'
  refine ⟨P', fun h0 ↦ hP ?_, ?_⟩
  · rw [← combR_lowTF_affSub_comp (Polynomial.C a) (Polynomial.C b) (Polynomial.C (-a / b))
      (Polynomial.C b⁻¹) ?_ ?_ P, ← hP', h0, map_zero]
    · rw [← map_mul, ← map_add, show a + b * (-a / b) = 0 by field_simp; ring, map_zero]
    · rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  have hval : ∀ v : ℂ, MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun k ↦ (lowTX_theta^[k] g₀) v) P' =
      MvPolynomial.eval₂ (Polynomial.evalRingHom v)
        (fun k ↦ (lowTX_theta^[k] fun v ↦ a + b * g₀ v) v) P := by
    intro v
    rw [hP', lowTX_eval₂_aeval]
    congr 1
    funext k
    rcases k with _ | k
    · simp [combR_lowTF_affSub]
    · rw [hsucc]
      simp [combR_lowTF_affSub]
  have hH := lowTX_analytic_eval₂ (k := fun z ↦ z) analyticOnNhd_id
    (combR_lowTF_analytic_theta hg₀) P'
  obtain ⟨v₀, hv₀⟩ := hNne
  have hev : (fun v ↦ MvPolynomial.eval₂ (Polynomial.evalRingHom v)
      (fun k ↦ (lowTX_theta^[k] g₀) v) P') =ᶠ[𝓝 v₀] 0 := by
    filter_upwards [hN.mem_nhds hv₀] with v hv
    rw [hval v, Pi.zero_apply, ← h v hv]
    congr 1
    funext k
    exact (hjet k v hv).symm
  intro v hv
  exact hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW (hNW hv₀) hev hv

/-- The slit disc of positive radius is connected. -/
theorem combQ2L_isPreconnected_slitDisc {r : ℝ} (hr : 0 < r) :
    IsPreconnected (lowTX_slitDisc r) := by
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hstar : StarConvex ℝ ((r / 2 : ℝ) : ℂ) (lowTX_slitDisc r) := by
    have h := ((convex_ball (0 : ℂ) r).starConvex hmem).inter
      (Complex.starConvex_ofReal_slitPlane (by positivity : (0 : ℝ) < r / 2))
    have heq : lowTX_slitDisc r = Metric.ball (0 : ℂ) r ∩ Complex.slitPlane := by
      ext v
      simp [lowTX_slitDisc]
    rw [heq]
    exact h
  have hz : ((r / 2 : ℝ) : ℂ) ∈ lowTX_slitDisc r :=
    ⟨mem_ball_zero_iff.1 hmem, Complex.ofReal_mem_slitPlane.2 (by positivity)⟩
  exact (hstar.isPathConnected hz).isConnected.isPreconnected

/-- **Affine images on a small open set.** Let `g₀` be holomorphic on the slit disc of radius
`r` and satisfy no algebraic differential equation in `θ` over `ℂ(V)` there. If `g = a + b g₀`
(`b ≠ 0`) on a nonempty open subset `N` of the slit disc, then `g` satisfies no algebraic
differential equation over `ℂ(V)` on `N`, in `θ` or in `d/dV`. -/
theorem combQ2L_not_ADE_of_affine {r : ℝ} (hr : 0 < r) {g₀ : ℂ → ℂ}
    (hg₀ : AnalyticOnNhd ℂ g₀ (lowTX_slitDisc r)) (hno : ¬ lowTX_ADEEulerOnSlit g₀ r)
    {N : Set ℂ} (hN : IsOpen N) (hNne : N.Nonempty) (hNsub : N ⊆ lowTX_slitDisc r)
    {g : ℂ → ℂ} {a b : ℂ} (hb : b ≠ 0) (hg : ∀ v ∈ N, g v = a + b * g₀ v) :
    ¬ combQ2L_ADEEulerOn g N ∧ ¬ combQ2L_ADEOrdOn g N := by
  have hE : ¬ combQ2L_ADEEulerOn g N := by
    intro h
    obtain ⟨P, hP0, hP⟩ := combQ2L_transfer (combQ2L_isPreconnected_slitDisc hr) hN hNsub hNne
      hg₀ hb hg h
    exact hno ⟨P, hP0, fun u hu hus ↦ hP u ⟨hu, hus⟩⟩
  refine ⟨hE, fun h ↦ hE ?_⟩
  obtain ⟨P, hP0, hP⟩ := h
  have hgan : AnalyticOnNhd ℂ g N :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul (hg₀.mono hNsub))).congr hN
      fun v hv ↦ (hg v hv).symm
  obtain ⟨Q, hQ0, hQ⟩ := combR_lowTF_euler_of_ord hN hgan hP0 hP
  exact ⟨Q, hQ0, hQ⟩

/-! ### Branches of the logarithm in one variable -/

/-- `ℓ` is a branch of `log V` on `U ⊆ ℂ`: continuous on `U` with `exp ℓ(V) = V` there. -/
def combQ2L_IsLogBranch (U : Set ℂ) (l : ℂ → ℂ) : Prop :=
  ContinuousOn l U ∧ ∀ v ∈ U, Complex.exp (l v) = v

/-- Near a point of `U` off the negative real axis, a branch of the logarithm differs from the
principal one by an additive constant. -/
theorem combQ2L_branch_local {U : Set ℂ} (hU : IsOpen U) {l : ℂ → ℂ}
    (hl : combQ2L_IsLogBranch U l) {v₀ : ℂ} (hv₀ : v₀ ∈ U) (hs : v₀ ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 v₀, l v = Complex.log v + (l v₀ - Complex.log v₀) := by
  obtain ⟨hc, hexp⟩ := hl
  have hUn : ∀ᶠ v in 𝓝 v₀, v ∈ U := hU.mem_nhds hv₀
  have hsn : ∀ᶠ v in 𝓝 v₀, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds hs
  have h := combQL_eventually_const (h := fun v : ℂ ↦ l v - Complex.log v)
    ((hc.continuousAt (hU.mem_nhds hv₀)).sub (continuousAt_clog hs)) (by
      filter_upwards [hUn, hsn] with v hv hvs
      rw [Complex.exp_sub, hexp v hv, Complex.exp_log (Complex.slitPlane_ne_zero hvs),
        div_self (Complex.slitPlane_ne_zero hvs)])
  filter_upwards [h] with v hv
  rw [← hv]
  ring

/-- A nonempty open subset of `ℂ` contains a point off the negative real axis. -/
theorem combQ2L_exists_slit_point {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, v ∈ Complex.slitPlane := by
  obtain ⟨v₁, hv₁⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU v₁ hv₁
  obtain ⟨z, hz, hs⟩ := combQL_exists_slitPlane_near v₁ hδ
  exact ⟨z, hball (Metric.mem_ball.2 hz), hs⟩

/-- **Slices on an arbitrary branch of `log V`** (`lt:cor:slices`, last sentence). Let `Q₀` be
transcendental with `|Q₀| < e^{-24}`, `U` a nonempty open subset of the punctured disc
`0 < |V| < e^{-24}`, `ℓ` a branch of `log V` on `U`, `c` a constant and `B ≠ 0` a constant.
Then neither `V ↦ c - ½ ℓ(V) + 𝓕_LT(Q₀, V)` (the slice of the full pressure; `c = -¼ log Q₀`
for any value of the logarithm) nor `V ↦ B e^{-ℓ(V)/2} e^{𝓕_LT(Q₀, V)}` (the slice of the full
partition function per site; `B = Q₀^{-1/4}` for any value of the root) satisfies an algebraic
differential equation over `ℂ(V)` on `U`, in `θ = V d/dV` or in `d/dV`. The functions `g_P`,
`g_Z` only need to have these values on `U`. -/
theorem combQ2L_slice_oneVar (q₀ : ℂ) (htr : Transcendental ℚ q₀) (hq : ‖q₀‖ < lowTA_rho)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ combQ2L_puncturedDisc lowTA_rho) {l : ℂ → ℂ} (hl : combQ2L_IsLogBranch U l)
    (c : ℂ) {B : ℂ} (hB : B ≠ 0) {gP gZ : ℂ → ℂ}
    (hP : ∀ v ∈ U, gP v = c - (1 / 2) * l v + lowTA_F (q₀, v))
    (hZ : ∀ v ∈ U, gZ v =
      B * Complex.exp (-(1 / 2) * l v) * Complex.exp (lowTA_F (q₀, v))) :
    (¬ combQ2L_ADEEulerOn gP U ∧ ¬ combQ2L_ADEOrdOn gP U) ∧
      (¬ combQ2L_ADEEulerOn gZ U ∧ ¬ combQ2L_ADEOrdOn gZ U) := by
  obtain ⟨v₀, hv₀, hs⟩ := combQ2L_exists_slit_point hU hne
  have hv₀d : v₀ ∈ lowTX_slitDisc lowTA_rho := ⟨(hsub hv₀).2, hs⟩
  have hev : ∀ᶠ v in 𝓝 v₀, v ∈ U ∧ v ∈ lowTX_slitDisc lowTA_rho ∧
      l v = Complex.log v + (l v₀ - Complex.log v₀) := by
    filter_upwards [hU.mem_nhds hv₀, (lowTX_isOpen_slitDisc lowTA_rho).mem_nhds hv₀d,
      combQ2L_branch_local hU hl hv₀ hs] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hNsub, hNopen, hv₀N⟩ := eventually_nhds_iff.1 hev
  have hNU : N ⊆ U := fun v hv ↦ (hNsub v hv).1
  have hND : N ⊆ lowTX_slitDisc lowTA_rho := fun v hv ↦ (hNsub v hv).2.1
  set κ : ℂ := l v₀ - Complex.log v₀ with hκ
  have hP' : ∀ v ∈ N, gP v =
      (c - (1 / 2) * κ + (1 / 4) * Complex.log q₀) + 1 * lowTX_pressure (q₀, v) := by
    intro v hv
    rw [hP v (hNU hv), (hNsub v hv).2.2, lowTX_pressure]
    ring
  have hZ' : ∀ v ∈ N, gZ v = 0 + (B * Complex.exp (-(1 / 2) * κ) *
      Complex.exp ((1 / 4) * Complex.log q₀)) * lowTX_partitionZ (q₀, v) := by
    intro v hv
    rw [hZ v (hNU hv), (hNsub v hv).2.2, lowTX_partitionZ, lowTX_pressure]
    simp only [zero_add, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hb : B * Complex.exp (-(1 / 2) * κ) * Complex.exp ((1 / 4) * Complex.log q₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have h1 := combQ2L_not_ADE_of_affine lowTA_rho_pos
    (combR_lowTF_analytic_pressureSlice hq le_rfl)
    (lowTX_pressureSlice_not_ADE q₀ htr hq lowTA_rho lowTA_rho_pos le_rfl) hNopen ⟨v₀, hv₀N⟩
    hND one_ne_zero hP'
  have h2 := combQ2L_not_ADE_of_affine lowTA_rho_pos
    (combR_lowTF_analytic_partitionZSlice hq le_rfl)
    (lowTX_sqrtSlice_not_ADE q₀ htr hq lowTA_rho lowTA_rho_pos le_rfl (Complex.exp_ne_zero _)
      fun v _ ↦ lowTX_partitionZ_slice _ v) hNopen ⟨v₀, hv₀N⟩ hND hb hZ'
  exact ⟨⟨fun h ↦ h1.1 (combQ2L_ADEEulerOn_mono hNU h),
      fun h ↦ h1.2 (combQ2L_ADEOrdOn_mono hNU h)⟩,
    fun h ↦ h2.1 (combQ2L_ADEEulerOn_mono hNU h), fun h ↦ h2.2 (combQ2L_ADEOrdOn_mono hNU h)⟩

/-! ### Slices of two-variable branches -/

/-- The functions `ℓ_Q`, `ℓ_V` on `ℂ²` restrict to logarithm branches on the part `U` of the
slice `Q = Q₀`: `V ↦ ℓ_Q(Q₀, V)` and `V ↦ ℓ_V(Q₀, V)` are continuous on `U`, with
`exp ℓ_Q(Q₀, V) = Q₀` and `exp ℓ_V(Q₀, V) = V` there. -/
def combQ2L_IsSliceBranch (q₀ : ℂ) (U : Set ℂ) (lQ lV : ℂ × ℂ → ℂ) : Prop :=
  ContinuousOn (fun v ↦ lQ (q₀, v)) U ∧ ContinuousOn (fun v ↦ lV (q₀, v)) U ∧
    ∀ v ∈ U, Complex.exp (lQ (q₀, v)) = q₀ ∧ Complex.exp (lV (q₀, v)) = v

/-- Logarithm branches on an open set `W ⊆ ℂ²` (`combQL_IsLogBranch`) restrict to slice
branches on the slice `{V : (Q₀, V) ∈ W}`. -/
theorem combQ2L_isSliceBranch_of_isLogBranch {W : Set (ℂ × ℂ)} {lQ lV : ℂ × ℂ → ℂ}
    (hb : combQL_IsLogBranch W lQ lV) (q₀ : ℂ) :
    combQ2L_IsSliceBranch q₀ {v | (q₀, v) ∈ W} lQ lV := by
  have hc : ContinuousOn (fun v : ℂ ↦ ((q₀, v) : ℂ × ℂ)) {v | (q₀, v) ∈ W} :=
    (Continuous.prodMk continuous_const continuous_id).continuousOn
  exact ⟨hb.1.comp hc fun v hv ↦ hv, hb.2.1.comp hc fun v hv ↦ hv, fun v hv ↦ hb.2.2 _ hv⟩

/-- On a slit disc the principal logarithms are slice branches, for every `Q₀ ≠ 0`. -/
theorem combQ2L_slice_branch_principal {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (r : ℝ) :
    combQ2L_IsSliceBranch q₀ (lowTX_slitDisc r) (fun x ↦ Complex.log x.1)
      (fun x ↦ Complex.log x.2) :=
  ⟨(continuousOn_const : ContinuousOn (fun _ : ℂ ↦ Complex.log q₀) _),
    fun _ hv ↦ (continuousAt_clog hv.2).continuousWithinAt,
    fun _ hv ↦ ⟨Complex.exp_log hq₀, Complex.exp_log (Complex.slitPlane_ne_zero hv.2)⟩⟩

/-- **Slices of the full pressure and of the full partition function per site on local
logarithm branches** (`lt:cor:slices`, l.1325-1327, with `lt:eq:fullpressure`). Let `Q₀` be
transcendental with `|Q₀| < e^{-24}`, `U` a nonempty open subset of the punctured disc
`0 < |V| < e^{-24}` and `ℓ_Q`, `ℓ_V` logarithm branches on the part `U` of the slice `Q = Q₀`.
Then neither `V ↦ 𝒫_LT(Q₀, V) = -¼ ℓ_Q - ½ ℓ_V + 𝓕_LT` nor
`V ↦ 𝒵_LT(Q₀, V) = e^{-ℓ_Q/4} e^{-ℓ_V/2} e^{𝓕_LT}` satisfies an algebraic differential equation
over `ℂ(V)` on `U`, in `θ = V d/dV` or in `d/dV`. -/
theorem combQ2L_slice_branch (q₀ : ℂ) (htr : Transcendental ℚ q₀) (hq : ‖q₀‖ < lowTA_rho)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ combQ2L_puncturedDisc lowTA_rho) {lQ lV : ℂ × ℂ → ℂ}
    (hb : combQ2L_IsSliceBranch q₀ U lQ lV) :
    ¬ combQ2L_ADEEulerOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) U ∧
      ¬ combQ2L_ADEEulerOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) U ∧
      ¬ combQ2L_ADEOrdOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) U ∧
      ¬ combQ2L_ADEOrdOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) U := by
  obtain ⟨hcQ, hcV, hexp⟩ := hb
  have hq0 : q₀ ≠ 0 := fun h ↦ htr (h ▸ isAlgebraic_zero)
  obtain ⟨v₀, hv₀⟩ := hne
  have hconst := combQL_eventually_const (h := fun v : ℂ ↦ lQ (q₀, v) - Complex.log q₀)
    ((hcQ.continuousAt (hU.mem_nhds hv₀)).sub continuousAt_const) (by
      filter_upwards [hU.mem_nhds hv₀] with v hv
      rw [Complex.exp_sub, (hexp v hv).1, Complex.exp_log hq0, div_self hq0])
  have hev : ∀ᶠ v in 𝓝 v₀, v ∈ U ∧ lQ (q₀, v) = lQ (q₀, v₀) := by
    filter_upwards [hU.mem_nhds hv₀, hconst] with v h1 h2
    exact ⟨h1, sub_left_injective h2⟩
  obtain ⟨N, hNsub, hNopen, hv₀N⟩ := eventually_nhds_iff.1 hev
  have hNU : N ⊆ U := fun v hv ↦ (hNsub v hv).1
  have hl : combQ2L_IsLogBranch N fun v ↦ lV (q₀, v) :=
    ⟨hcV.mono hNU, fun v hv ↦ (hexp v (hNU hv)).2⟩
  have h := combQ2L_slice_oneVar q₀ htr hq hNopen ⟨v₀, hv₀N⟩ (hNU.trans hsub) hl
    (-(1 / 4) * lQ (q₀, v₀)) (Complex.exp_ne_zero (-(1 / 4) * lQ (q₀, v₀)))
    (gP := fun v ↦ combQL_pressure lQ lV (q₀, v))
    (gZ := fun v ↦ combQL_partitionZ lQ lV (q₀, v))
    (fun v hv ↦ by rw [combQL_pressure, (hNsub v hv).2])
    (fun v hv ↦ by rw [combQL_partitionZ, (hNsub v hv).2])
  exact ⟨fun h' ↦ h.1.1 (combQ2L_ADEEulerOn_mono hNU h'),
    fun h' ↦ h.2.1 (combQ2L_ADEEulerOn_mono hNU h'),
    fun h' ↦ h.1.2 (combQ2L_ADEOrdOn_mono hNU h'),
    fun h' ↦ h.2.2 (combQ2L_ADEOrdOn_mono hNU h')⟩

/-- **Non-D-finiteness of the slices on local logarithm branches** (`lt:cor:slices` with the
last sentence of `lt:cor:thermo`): in the situation of `combQ2L_slice_branch`, neither slice is
D-finite over `ℂ(V)` on `U`, for `θ` or for `d/dV`. -/
theorem combQ2L_slice_branch_not_DFinite (q₀ : ℂ) (htr : Transcendental ℚ q₀)
    (hq : ‖q₀‖ < lowTA_rho) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ combQ2L_puncturedDisc lowTA_rho) {lQ lV : ℂ × ℂ → ℂ}
    (hb : combQ2L_IsSliceBranch q₀ U lQ lV) :
    ¬ combQ2L_DFiniteEulerOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) U ∧
      ¬ combQ2L_DFiniteEulerOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) U ∧
      ¬ combQ2L_DFiniteOrdOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) U ∧
      ¬ combQ2L_DFiniteOrdOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) U := by
  obtain ⟨h1, h2, h3, h4⟩ := combQ2L_slice_branch q₀ htr hq hU hne hsub hb
  exact ⟨fun h ↦ h1 (combQ2L_ADEEulerOn_of_DFinite h),
    fun h ↦ h2 (combQ2L_ADEEulerOn_of_DFinite h),
    fun h ↦ h3 (combQ2L_ADEOrdOn_of_DFinite h),
    fun h ↦ h4 (combQ2L_ADEOrdOn_of_DFinite h)⟩

/-- **The slices of the branches chosen in two variables** (`lt:cor:slices`: "on the
corresponding chosen branches"). Let `W` be an open subset of the punctured polydisc
`0 < |Q|, |V| < e^{-24}` with logarithm branches `ℓ_Q`, `ℓ_V` (the setting of
`combQL_main_fullPressure`) and `Q₀` a transcendental number whose slice
`W_{Q₀} = {V : (Q₀, V) ∈ W}` is not empty. Then the restrictions to `W_{Q₀}` of the full
pressure and of the full partition function per site satisfy no algebraic differential equation
over `ℂ(V)`, in `θ` or in `d/dV`. -/
theorem combQ2L_slice_of_branch (q₀ : ℂ) (htr : Transcendental ℚ q₀) {W : Set (ℂ × ℂ)}
    (hW : IsOpen W) (hsub : W ⊆ combQL_punctured lowTA_rho) {lQ lV : ℂ × ℂ → ℂ}
    (hb : combQL_IsLogBranch W lQ lV) (hne : ∃ v, (q₀, v) ∈ W) :
    ¬ combQ2L_ADEEulerOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) {v | (q₀, v) ∈ W} ∧
      ¬ combQ2L_ADEEulerOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) {v | (q₀, v) ∈ W} ∧
      ¬ combQ2L_ADEOrdOn (fun v ↦ combQL_pressure lQ lV (q₀, v)) {v | (q₀, v) ∈ W} ∧
      ¬ combQ2L_ADEOrdOn (fun v ↦ combQL_partitionZ lQ lV (q₀, v)) {v | (q₀, v) ∈ W} := by
  obtain ⟨v₁, hv₁⟩ := hne
  have hq : ‖q₀‖ < lowTA_rho := (hsub hv₁).2.1
  have hopen : IsOpen {v : ℂ | (q₀, v) ∈ W} :=
    hW.preimage (Continuous.prodMk continuous_const continuous_id)
  exact combQ2L_slice_branch q₀ htr hq hopen ⟨v₁, hv₁⟩
    (fun v hv ↦ ⟨(hsub hv).2.2.1, (hsub hv).2.2.2⟩)
    (combQ2L_isSliceBranch_of_isLogBranch hb q₀)

end Ising3D
