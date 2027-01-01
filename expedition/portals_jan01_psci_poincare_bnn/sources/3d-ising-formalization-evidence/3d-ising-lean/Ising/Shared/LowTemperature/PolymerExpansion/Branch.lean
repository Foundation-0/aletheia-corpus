import Ising.Shared.LowTemperature.Expansion.NonHolonomicity
import Ising.Shared.LowTemperature.Extensions.Main

/-!
# The full low-temperature pressure and partition function on local logarithm branches

Lines 1297-1303 of `manuscript/ising_obstructions_combined.tex`: the physical pressure is
`𝒫_LT = -¼ log Q - ½ log V + 𝓕_LT` (`lt:eq:fullpressure`), and "its statements refer to
compatible local logarithm branches on the punctured domain". The library treats `𝒫_LT` and
`𝒵_LT = Q^{-1/4} V^{-1/2} 𝒢_LT` only with the principal branches on the slit polydiscs
`lowTX_slit r` (`lowTX_full_main`, `combR_lowT_full_not_ADEuOrd`, `combR_lowT_full_not_DFinite`).
This file states and proves the tex's own formulation.

* `combQL_punctured r`: the punctured polydisc `0 < |Q|, |V| < r`.
* `combQL_IsLogBranch U ℓ_Q ℓ_V`: `ℓ_Q`, `ℓ_V` are continuous on `U` with `exp ℓ_Q = Q`,
  `exp ℓ_V = V` there (local branches of `log Q`, `log V`).
* `combQL_pressure ℓ_Q ℓ_V = -¼ ℓ_Q - ½ ℓ_V + F` and
  `combQL_partitionZ ℓ_Q ℓ_V = e^{-ℓ_Q/4} e^{-ℓ_V/2} e^F` (the compatible branch of
  `Q^{-1/4} V^{-1/2} 𝒢_LT`; it is `exp` of the pressure, `combQL_partitionZ_eq_exp`).
* `combQL_branch_main`: for every nonempty open subset `U` of the punctured polydisc of radius
  `e^{-24}` and all local logarithm branches on `U`, neither the full pressure nor the full
  partition function per site satisfies an algebraic differential equation in `V` over
  `ℂ(Q, V)` on `U`, for `δ = V ∂_V` or for `∂_V`; in particular neither is D-finite in `V`
  (`combQL_branch_not_DFinite`).
* `combQL_branch_principal`: on a slit polydisc the principal logarithms are such branches and
  give back `lowTX_pressure`, `lowTX_partitionZ`.

Proof. Near a point of `U` with both coordinates off the negative real axis, continuous
branches differ from the principal ones by additive constants (`combQL_branch_local`), so there
the pressure is `c + 𝒫` and the partition function `e^c 𝒵` with the principal `𝒫`, `𝒵`. A
relation on that neighbourhood becomes, after the affine substitution `lowTX_affSub`, a relation
for the principal functions on the neighbourhood, and by the identity theorem for analytic
functions of two variables on the connected slit polydisc (`combQL_transfer`) a relation on the
whole slit polydisc of radius `e^{-24}`, which the library excludes.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- The punctured polydisc `{(Q, V) : 0 < |Q| < r, 0 < |V| < r}`. -/
def combQL_punctured (r : ℝ) : Set (ℂ × ℂ) := {x | x.1 ≠ 0 ∧ ‖x.1‖ < r ∧ x.2 ≠ 0 ∧ ‖x.2‖ < r}

/-- `ℓ_Q`, `ℓ_V` are local logarithm branches on `U`: continuous on `U` with `exp ℓ_Q = Q` and
`exp ℓ_V = V` there. -/
def combQL_IsLogBranch (U : Set (ℂ × ℂ)) (lQ lV : ℂ × ℂ → ℂ) : Prop :=
  ContinuousOn lQ U ∧ ContinuousOn lV U ∧
    ∀ x ∈ U, Complex.exp (lQ x) = x.1 ∧ Complex.exp (lV x) = x.2

/-- The full pressure `𝒫_LT = -¼ log Q - ½ log V + 𝓕_LT` on given logarithm branches. -/
noncomputable def combQL_pressure (lQ lV : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  -(1 / 4) * lQ x - (1 / 2) * lV x + lowTA_F x

/-- The full partition function per site `𝒵_LT = Q^{-1/4} V^{-1/2} 𝒢_LT` on given logarithm
branches: `Q^{-1/4} = e^{-ℓ_Q/4}`, `V^{-1/2} = e^{-ℓ_V/2}`, `𝒢_LT = e^{𝓕_LT}`. -/
noncomputable def combQL_partitionZ (lQ lV : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  Complex.exp (-(1 / 4) * lQ x) * Complex.exp (-(1 / 2) * lV x) * Complex.exp (lowTA_F x)

/-- The full partition function per site is the exponential of the full pressure on the same
branches. -/
theorem combQL_partitionZ_eq_exp (lQ lV : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :
    combQL_partitionZ lQ lV x = Complex.exp (combQL_pressure lQ lV x) := by
  rw [combQL_partitionZ, combQL_pressure, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- On a slit polydisc the principal logarithms are logarithm branches, and they give the full
pressure and the full partition function per site of `LowTExtraDefs.lean`. -/
theorem combQL_branch_principal (r : ℝ) :
    combQL_IsLogBranch (lowTX_slit r) (fun x ↦ Complex.log x.1) (fun x ↦ Complex.log x.2) ∧
      combQL_pressure (fun x ↦ Complex.log x.1) (fun x ↦ Complex.log x.2) = lowTX_pressure ∧
      combQL_partitionZ (fun x ↦ Complex.log x.1) (fun x ↦ Complex.log x.2) =
        lowTX_partitionZ := by
  refine ⟨⟨?_, ?_, fun x hx ↦ ⟨Complex.exp_log (Complex.slitPlane_ne_zero hx.2.1),
    Complex.exp_log (Complex.slitPlane_ne_zero hx.2.2)⟩⟩, rfl, ?_⟩
  · exact fun x hx ↦ ((continuousAt_clog hx.2.1).comp continuousAt_fst).continuousWithinAt
  · exact fun x hx ↦ ((continuousAt_clog hx.2.2).comp continuousAt_snd).continuousWithinAt
  · funext x
    rw [combQL_partitionZ_eq_exp]
    rfl

/-! ### Local form of the branches -/

/-- A function into `ℂ` which is continuous at `x₀` and has `exp ∘ h = 1` near `x₀` is constant
near `x₀`. -/
theorem combQL_eventually_const {X : Type*} [TopologicalSpace X] {h : X → ℂ} {x₀ : X}
    (hc : ContinuousAt h x₀) (he : ∀ᶠ x in 𝓝 x₀, Complex.exp (h x) = 1) :
    ∀ᶠ x in 𝓝 x₀, h x = h x₀ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n₀, hn₀⟩ := Complex.exp_eq_one_iff.1 he.self_of_nhds
  filter_upwards [he, hc.eventually (Metric.ball_mem_nhds (h x₀) hpi)] with x hx hd
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hx
  rw [dist_eq_norm, hn, hn₀, ← sub_mul, norm_mul] at hd
  have h2 : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [h2] at hd
  have h3 : ‖((n : ℂ) - n₀)‖ < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  have h4 : n = n₀ := by
    have h5 : ‖((n - n₀ : ℤ) : ℂ)‖ < 1 := by
      push_cast
      exact h3
    rw [Complex.norm_intCast] at h5
    have h6 : |n - n₀| < 1 := by exact_mod_cast h5
    have := abs_lt.1 h6
    omega
  rw [hn, hn₀, h4]

/-- **Local form of logarithm branches.** Near a point of `U` with both coordinates off the
negative real axis, logarithm branches differ from the principal ones by additive constants. -/
theorem combQL_branch_local {U : Set (ℂ × ℂ)} (hU : IsOpen U) {lQ lV : ℂ × ℂ → ℂ}
    (hb : combQL_IsLogBranch U lQ lV) {x₀ : ℂ × ℂ} (hx₀ : x₀ ∈ U)
    (h1 : x₀.1 ∈ Complex.slitPlane) (h2 : x₀.2 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 x₀, lQ x = Complex.log x.1 + (lQ x₀ - Complex.log x₀.1) ∧
      lV x = Complex.log x.2 + (lV x₀ - Complex.log x₀.2) := by
  obtain ⟨hcQ, hcV, hexp⟩ := hb
  have hUn : ∀ᶠ x in 𝓝 x₀, x ∈ U := hU.mem_nhds hx₀
  have hs1 : ∀ᶠ x : ℂ × ℂ in 𝓝 x₀, x.1 ∈ Complex.slitPlane :=
    continuousAt_fst.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
  have hs2 : ∀ᶠ x : ℂ × ℂ in 𝓝 x₀, x.2 ∈ Complex.slitPlane :=
    continuousAt_snd.eventually (Complex.isOpen_slitPlane.mem_nhds h2)
  have hQ := combQL_eventually_const (h := fun x : ℂ × ℂ ↦ lQ x - Complex.log x.1)
    ((hcQ.continuousAt (hU.mem_nhds hx₀)).sub
      ((continuousAt_clog h1).comp continuousAt_fst)) (by
      filter_upwards [hUn, hs1] with x hx hx1
      rw [Complex.exp_sub, (hexp x hx).1, Complex.exp_log (Complex.slitPlane_ne_zero hx1),
        div_self (Complex.slitPlane_ne_zero hx1)])
  have hV := combQL_eventually_const (h := fun x : ℂ × ℂ ↦ lV x - Complex.log x.2)
    ((hcV.continuousAt (hU.mem_nhds hx₀)).sub
      ((continuousAt_clog h2).comp continuousAt_snd)) (by
      filter_upwards [hUn, hs2] with x hx hx2
      rw [Complex.exp_sub, (hexp x hx).2, Complex.exp_log (Complex.slitPlane_ne_zero hx2),
        div_self (Complex.slitPlane_ne_zero hx2)])
  filter_upwards [hQ, hV] with x hxQ hxV
  constructor
  · rw [← hxQ]
    ring
  · rw [← hxV]
    ring

/-- Every neighbourhood of a complex number contains a point off the negative real axis. -/
theorem combQL_exists_slitPlane_near (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z' : ℂ, dist z' z < δ ∧ z' ∈ Complex.slitPlane := by
  have hnorm : ‖((δ / 2 : ℝ) : ℂ) * Complex.I‖ = δ / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  by_cases hz : 0 ≤ z.im
  · refine ⟨z + ((δ / 2 : ℝ) : ℂ) * Complex.I, ?_, Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
    · rw [dist_eq_norm, add_sub_cancel_left, hnorm]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      intro h
      linarith
  · refine ⟨z - ((δ / 2 : ℝ) : ℂ) * Complex.I, ?_, Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm]
      linarith
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      intro h
      push Not at hz
      linarith

/-- A nonempty open subset of `ℂ²` contains a point with both coordinates off the negative real
axis. -/
theorem combQL_exists_slit_point {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, x.1 ∈ Complex.slitPlane ∧ x.2 ∈ Complex.slitPlane := by
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x₁ hx₁
  obtain ⟨z₁, hz₁, hs₁⟩ := combQL_exists_slitPlane_near x₁.1 hδ
  obtain ⟨z₂, hz₂, hs₂⟩ := combQL_exists_slitPlane_near x₁.2 hδ
  refine ⟨(z₁, z₂), hball ?_, hs₁, hs₂⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt hz₁ hz₂

/-! ### Derivatives in `V`: locality, affine images, analyticity -/

/-- The slice `u ↦ (q, u)` maps a neighbourhood of `x.2` into a neighbourhood of `x`. -/
theorem combQL_slice_eventually {N : Set (ℂ × ℂ)} (hN : IsOpen N) {x : ℂ × ℂ} (hx : x ∈ N) :
    ∀ᶠ u in 𝓝 x.2, (x.1, u) ∈ N :=
  (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
    (hN.mem_nhds hx)

/-- Locality of `∂_V`: two functions that agree on an open set have the same `V`-derivative
there. -/
theorem combQL_derivU_congr {G G' : ℂ × ℂ → ℂ} {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (h : ∀ x ∈ N, G x = G' x) : ∀ x ∈ N, lowTA_derivU G x = lowTA_derivU G' x := by
  intro x hx
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [combQL_slice_eventually hN hx] with u hu
  exact h _ hu

/-- Locality of `δ = V ∂_V`. -/
theorem combQL_deltaU_congr {G G' : ℂ × ℂ → ℂ} {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (h : ∀ x ∈ N, G x = G' x) : ∀ x ∈ N, lowTA_deltaU G x = lowTA_deltaU G' x := by
  intro x hx
  have := combQL_derivU_congr hN h x hx
  rw [lowTA_derivU, lowTA_derivU] at this
  rw [lowTA_deltaU, lowTA_deltaU, this]

/-- `∂_V (a + b G) = b ∂_V G`. -/
theorem combQL_derivU_affine (G : ℂ × ℂ → ℂ) (a b : ℂ) :
    lowTA_derivU (fun x ↦ a + b * G x) = fun x ↦ b * lowTA_derivU G x := by
  funext x
  simp only [lowTA_derivU]
  rw [deriv_const_add, deriv_const_mul_field]

/-- `δ (a + b G) = b δG`. -/
theorem combQL_deltaU_affine (G : ℂ × ℂ → ℂ) (a b : ℂ) :
    lowTA_deltaU (fun x ↦ a + b * G x) = fun x ↦ b * lowTA_deltaU G x := by
  funext x
  simp only [lowTA_deltaU]
  rw [deriv_const_add, deriv_const_mul_field]
  ring

/-- The `V`-derivative of a function analytic on an open set is analytic there. -/
theorem combQL_derivU_analytic {G : ℂ × ℂ → ℂ} {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hG : AnalyticOnNhd ℂ G W) : AnalyticOnNhd ℂ (lowTA_derivU G) W := by
  have h1 : AnalyticOnNhd ℂ (fun x ↦ (fderiv ℂ G x) ((0 : ℂ), (1 : ℂ))) W := fun x hx ↦
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hG.fderiv x hx)
  refine h1.congr hW fun x hx ↦ ?_
  have hd : HasFDerivAt G (fderiv ℂ G x) (x.1, x.2) :=
    (hG x hx).differentiableAt.hasFDerivAt
  have hp : HasDerivAt (fun u : ℂ ↦ (x.1, u)) ((0 : ℂ), (1 : ℂ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (hd.comp_hasDerivAt x.2 hp).deriv.symm

/-- The Euler derivative `δ = V ∂_V` of a function analytic on an open set is analytic
there. -/
theorem combQL_deltaU_analytic {G : ℂ × ℂ → ℂ} {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hG : AnalyticOnNhd ℂ G W) : AnalyticOnNhd ℂ (lowTA_deltaU G) W :=
  (analyticOnNhd_snd.mul (combQL_derivU_analytic hW hG) :)

/-- Polynomial expressions in analytic functions of two variables, with coefficients in
`ℂ[Q, V]`, are analytic. -/
theorem combQL_analytic_eval₂ {W : Set (ℂ × ℂ)} {g : ℕ → ℂ × ℂ → ℂ}
    (hg : ∀ k, AnalyticOnNhd ℂ (g k) W) (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
    AnalyticOnNhd ℂ
      (fun x ↦ MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun k ↦ g k x) P) W := by
  have hcoef : ∀ p : MvPolynomial (Fin 2) ℂ,
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ MvPolynomial.eval ![x.1, x.2] p) W := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticOnNhd_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine hp.mul ?_
      fin_cases i
      · exact analyticOnNhd_fst
      · exact analyticOnNhd_snd
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C]
    exact hcoef p
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (hg n)

/-- Evaluating after a substitution of the jet variables. -/
theorem combQL_eval₂_aeval (f : MvPolynomial (Fin 2) ℂ →+* ℂ) (g : ℕ → ℂ)
    (s : ℕ → MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ))
    (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
    MvPolynomial.eval₂ f g (MvPolynomial.aeval s P) =
      MvPolynomial.eval₂ f (fun a ↦ MvPolynomial.eval₂ f g (s a)) P := by
  have h := MvPolynomial.map_aeval s (MvPolynomial.eval₂Hom f g) P
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C] at h
  exact h

/-- **Transfer of a relation from a small open set.** Let `D` be `∂_V` or `δ` (any operator
which is local, maps `a + b G` to `b · D G` and preserves analyticity on open sets). If
`G = a + b G₀` (`b ≠ 0`) on a nonempty open subset `N` of a connected open set `W` on which `G₀`
is analytic, then a nonzero polynomial relation with coefficients in `ℂ[Q, V]` among the
`D`-jets of `G` on `N` gives one among the `D`-jets of `G₀` on all of `W`. -/
theorem combQL_transfer (D : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ)
    (hloc : ∀ (G G' : ℂ × ℂ → ℂ) (N : Set (ℂ × ℂ)), IsOpen N → (∀ x ∈ N, G x = G' x) →
      ∀ x ∈ N, D G x = D G' x)
    (haff : ∀ (G : ℂ × ℂ → ℂ) (a b : ℂ), D (fun x ↦ a + b * G x) = fun x ↦ b * D G x)
    (han : ∀ (G : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)), IsOpen W → AnalyticOnNhd ℂ G W →
      AnalyticOnNhd ℂ (D G) W)
    {W N : Set (ℂ × ℂ)} (hW : IsOpen W) (hWc : IsPreconnected W) (hN : IsOpen N) (hNW : N ⊆ W)
    (hNne : N.Nonempty) {G G₀ : ℂ × ℂ → ℂ} (hG₀ : AnalyticOnNhd ℂ G₀ W) {a b : ℂ} (hb : b ≠ 0)
    (hG : ∀ x ∈ N, G x = a + b * G₀ x) (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ))
    (hP : P ≠ 0)
    (h : ∀ x ∈ N, MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun k ↦ (D^[k] G) x) P = 0) :
    ∃ P' : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P' ≠ 0 ∧ ∀ x ∈ W,
      MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun k ↦ (D^[k] G₀) x) P' = 0 := by
  -- jets of `G` on `N` are those of `a + b G₀`
  have hjet : ∀ k, ∀ x ∈ N, (D^[k] G) x = (D^[k] fun x ↦ a + b * G₀ x) x := by
    intro k
    induction k with
    | zero => exact hG
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hloc _ _ N hN ih x hx
  have hmul : ∀ (k : ℕ) (H : ℂ × ℂ → ℂ), (D^[k] fun x ↦ b * H x) = fun x ↦ b * (D^[k] H) x := by
    intro k
    induction k with
    | zero => exact fun H ↦ rfl
    | succ k ih =>
      intro H
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have := haff (D^[k] H) 0 b
      simpa only [zero_add] using this
  have hsucc : ∀ k, (D^[k + 1] fun x ↦ a + b * G₀ x) = fun x ↦ b * (D^[k + 1] G₀) x := by
    intro k
    rw [Function.iterate_succ_apply, haff, hmul, Function.iterate_succ_apply]
  -- the substituted polynomial
  refine ⟨MvPolynomial.aeval (lowTX_affSub a b) P, fun h0 ↦ hP ?_, ?_⟩
  · rw [← lowTX_affSub_comp a b (-a / b) b⁻¹ (by field_simp; ring) (by field_simp) P, h0,
      map_zero]
  have hval : ∀ x : ℂ × ℂ, MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun k ↦ (D^[k] G₀) x) (MvPolynomial.aeval (lowTX_affSub a b) P) =
      MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
        (fun k ↦ (D^[k] fun x ↦ a + b * G₀ x) x) P := by
    intro x
    rw [combQL_eval₂_aeval]
    congr 1
    funext k
    rcases k with _ | k
    · simp [lowTX_affSub]
    · rw [hsucc]
      simp [lowTX_affSub]
  have han' : ∀ k, AnalyticOnNhd ℂ (D^[k] G₀) W := by
    intro k
    induction k with
    | zero => exact hG₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact han _ W hW ih
  have hH := combQL_analytic_eval₂ han' (MvPolynomial.aeval (lowTX_affSub a b) P)
  obtain ⟨x₀, hx₀⟩ := hNne
  have hev : (fun x ↦ MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun k ↦ (D^[k] G₀) x) (MvPolynomial.aeval (lowTX_affSub a b) P)) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hN.mem_nhds hx₀] with x hx
    rw [hval x, Pi.zero_apply, ← h x hx]
    congr 1
    funext k
    exact (hjet k x hx).symm
  intro x hx
  exact hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc (hNW hx₀) hev hx

/-! ### The slit polydisc -/

/-- The slit polydisc is the product of two slit discs. -/
theorem combQL_slit_eq_prod (r : ℝ) : lowTX_slit r = lowTX_slitDisc r ×ˢ lowTX_slitDisc r := by
  ext x
  simp only [lowTX_slit, lowTA_polydisc, lowTX_slitDisc, Set.mem_ofPred_eq, Set.mem_prod]
  tauto

/-- The slit polydisc is open. -/
theorem combQL_isOpen_slit (r : ℝ) : IsOpen (lowTX_slit r) := by
  rw [combQL_slit_eq_prod]
  exact (lowTX_isOpen_slitDisc r).prod (lowTX_isOpen_slitDisc r)

/-- The slit polydisc of positive radius is connected. -/
theorem combQL_isPreconnected_slit {r : ℝ} (hr : 0 < r) : IsPreconnected (lowTX_slit r) := by
  have hdisc : IsPreconnected (lowTX_slitDisc r) := by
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
    have hz : ((r / 2 : ℝ) : ℂ) ∈ lowTX_slitDisc r := by
      refine ⟨mem_ball_zero_iff.1 hmem, ?_⟩
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    exact (hstar.isPathConnected hz).isConnected.isPreconnected
  rw [combQL_slit_eq_prod]
  exact hdisc.prod hdisc

/-- The principal full pressure is analytic on the slit polydisc of radius `e^{-24}`. -/
theorem combQL_analytic_pressure : AnalyticOnNhd ℂ lowTX_pressure (lowTX_slit lowTA_rho) := by
  intro x hx
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ ↦ Complex.log x.1) x :=
    (analyticAt_clog hx.2.1).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ ↦ Complex.log x.2) x :=
    (analyticAt_clog hx.2.2).comp analyticAt_snd
  exact ((analyticAt_const.mul h1).sub (analyticAt_const.mul h2)).add
    (lowTA_analyticOnNhd_F x hx.1)

/-- The principal full partition function per site is analytic on the slit polydisc of radius
`e^{-24}`. -/
theorem combQL_analytic_partitionZ :
    AnalyticOnNhd ℂ lowTX_partitionZ (lowTX_slit lowTA_rho) :=
  fun x hx ↦ (combQL_analytic_pressure x hx).cexp'

/-! ### The main statements -/

/-- **The full pressure and the full partition function per site on local logarithm branches**
(l.1297-1303 with corollary `lt:cor:thermo`). Let `U` be a nonempty open subset of the punctured
polydisc `0 < |Q|, |V| < e^{-24}` and `ℓ_Q`, `ℓ_V` logarithm branches on `U`. Then neither
`𝒫_LT = -¼ ℓ_Q - ½ ℓ_V + 𝓕_LT` nor `𝒵_LT = e^{-ℓ_Q/4} e^{-ℓ_V/2} e^{𝓕_LT}` satisfies an
algebraic differential equation in `V` over `ℂ(Q, V)` on `U`, for the Euler derivative
`δ = V ∂_V` or for `∂_V`. -/
theorem combQL_branch_main {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    {lQ lV : ℂ × ℂ → ℂ} (hsub : U ⊆ combQL_punctured lowTA_rho)
    (hb : combQL_IsLogBranch U lQ lV) :
    ¬ lowTX_ADEuOnSet (combQL_pressure lQ lV) U ∧
      ¬ lowTX_ADEuOnSet (combQL_partitionZ lQ lV) U ∧
      ¬ combR_ADEuOrdOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_ADEuOrdOnSet (combQL_partitionZ lQ lV) U := by
  obtain ⟨x₀, hx₀, h1, h2⟩ := combQL_exists_slit_point hU hne
  have hx₀s : x₀ ∈ lowTX_slit lowTA_rho := ⟨⟨(hsub hx₀).2.1, (hsub hx₀).2.2.2⟩, h1, h2⟩
  have hloc := combQL_branch_local hU hb hx₀ h1 h2
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ x ∈ lowTX_slit lowTA_rho ∧
      (lQ x = Complex.log x.1 + (lQ x₀ - Complex.log x₀.1) ∧
        lV x = Complex.log x.2 + (lV x₀ - Complex.log x₀.2)) := by
    filter_upwards [hU.mem_nhds hx₀, (combQL_isOpen_slit lowTA_rho).mem_nhds hx₀s, hloc]
      with x hx hxs hxl
    exact ⟨hx, hxs, hxl⟩
  obtain ⟨N, hNsub, hNopen, hx₀N⟩ := eventually_nhds_iff.1 hev
  have hNU : N ⊆ U := fun x hx ↦ (hNsub x hx).1
  have hNW : N ⊆ lowTX_slit lowTA_rho := fun x hx ↦ (hNsub x hx).2.1
  set c : ℂ := -(1 / 4) * (lQ x₀ - Complex.log x₀.1) - (1 / 2) * (lV x₀ - Complex.log x₀.2)
    with hc
  have hP : ∀ x ∈ N, combQL_pressure lQ lV x = c + 1 * lowTX_pressure x := by
    intro x hx
    obtain ⟨-, -, hq, hv⟩ := hNsub x hx
    rw [combQL_pressure, hq, hv, lowTX_pressure, hc]
    ring
  have hZ : ∀ x ∈ N, combQL_partitionZ lQ lV x = 0 + Complex.exp c * lowTX_partitionZ x := by
    intro x hx
    rw [combQL_partitionZ_eq_exp, hP x hx, lowTX_partitionZ, one_mul, Complex.exp_add,
      zero_add]
  have hWo := combQL_isOpen_slit lowTA_rho
  have hWc := combQL_isPreconnected_slit lowTA_rho_pos
  have hfull := lowTX_full_not_ADEuOnSet lowTA_rho lowTA_rho_pos le_rfl
  have hfullOrd := combR_lowT_full_not_ADEuOrd lowTA_rho_pos le_rfl
  have hdelta : ∀ (G₀ G : ℂ × ℂ → ℂ) (a b : ℂ), b ≠ 0 →
      AnalyticOnNhd ℂ G₀ (lowTX_slit lowTA_rho) → (∀ x ∈ N, G x = a + b * G₀ x) →
      lowTX_ADEuOnSet G U → lowTX_ADEuOnSet G₀ (lowTX_slit lowTA_rho) := by
    intro G₀ G a b hb hG₀ hG hade
    obtain ⟨P, hP0, hPU⟩ := hade
    exact combQL_transfer lowTA_deltaU (fun G G' N hN h ↦ combQL_deltaU_congr hN h)
      combQL_deltaU_affine (fun G W hW hG ↦ combQL_deltaU_analytic hW hG) hWo hWc hNopen hNW
      ⟨x₀, hx₀N⟩ hG₀ hb hG P hP0 fun x hx ↦ hPU x (hNU hx)
  have hderiv : ∀ (G₀ G : ℂ × ℂ → ℂ) (a b : ℂ), b ≠ 0 →
      AnalyticOnNhd ℂ G₀ (lowTX_slit lowTA_rho) → (∀ x ∈ N, G x = a + b * G₀ x) →
      combR_ADEuOrdOnSet G U → combR_ADEuOrdOnSet G₀ (lowTX_slit lowTA_rho) := by
    intro G₀ G a b hb hG₀ hG hade
    obtain ⟨P, hP0, hPU⟩ := hade
    exact combQL_transfer lowTA_derivU (fun G G' N hN h ↦ combQL_derivU_congr hN h)
      combQL_derivU_affine (fun G W hW hG ↦ combQL_derivU_analytic hW hG) hWo hWc hNopen hNW
      ⟨x₀, hx₀N⟩ hG₀ hb hG P hP0 fun x hx ↦ hPU x (hNU hx)
  exact ⟨fun h ↦ hfull.1 (hdelta _ _ c 1 one_ne_zero combQL_analytic_pressure hP h),
    fun h ↦ hfull.2 (hdelta _ _ 0 _ (Complex.exp_ne_zero c) combQL_analytic_partitionZ hZ h),
    fun h ↦ hfullOrd.1 (hderiv _ _ c 1 one_ne_zero combQL_analytic_pressure hP h),
    fun h ↦ hfullOrd.2 (hderiv _ _ 0 _ (Complex.exp_ne_zero c) combQL_analytic_partitionZ hZ h)⟩

/-- **Non-D-finiteness on local logarithm branches** (last sentence of `lt:cor:thermo`): in the
situation of `combQL_branch_main`, neither the full pressure nor the full partition function
per site is D-finite in `V` on `U`, for `δ` or for `∂_V`. -/
theorem combQL_branch_not_DFinite {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    {lQ lV : ℂ × ℂ → ℂ} (hsub : U ⊆ combQL_punctured lowTA_rho)
    (hb : combQL_IsLogBranch U lQ lV) :
    ¬ combR_DFiniteuOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_DFiniteuOrdOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_DFiniteuOnSet (combQL_partitionZ lQ lV) U ∧
      ¬ combR_DFiniteuOrdOnSet (combQL_partitionZ lQ lV) U := by
  obtain ⟨h1, h2, h3, h4⟩ := combQL_branch_main hU hne hsub hb
  exact ⟨fun h ↦ h1 (combR_lowTF_ADEuOnSet_of_DFinite h),
    fun h ↦ h3 (combR_lowTF_ADEuOrdOnSet_of_DFinite h),
    fun h ↦ h2 (combR_lowTF_ADEuOnSet_of_DFinite h),
    fun h ↦ h4 (combR_lowTF_ADEuOrdOnSet_of_DFinite h)⟩

end Ising3D
