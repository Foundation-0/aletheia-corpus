import Ising.Shared.Foundations.CollectedResults

/-!
# Low-temperature corollaries: conversion lemmas

Auxiliary results for `CombRLowTForms.lean`.

* **Ordinary versus Euler derivative on an open set.** For `g` holomorphic on an open set
  `U ⊆ ℂ`, `u^k g^{(k)}(u) = Σ_{a ≤ k} s(k, a) θ^a g(u)` on `U`, where `θ = u d/du` and `s(k, a)`
  are the coefficients of the falling factorial `T(T-1)⋯(T-k+1)`. Hence a nonzero polynomial
  relation over `ℂ[u]` among the `g^{(k)}` on `U` gives one among the `θ^k g` (weighted
  homogenisation and the unitriangular substitution of `SpreadTriangular.lean`).
* **Reduction to slices.** A relation in `∂_V` on the slit polydisc specialises at a generic
  real transcendental `Q = t` to a relation on the slit disc.
* **Linear relations** `Σ_i a_i Y_i` as polynomial relations, and **affine images** `a + bH`
  (`b ≠ 0`) of one-variable series.
* **The slice at `Q = 0`**: `[Q^0 V^m] 𝓕_LT = 0`, as every nonempty set of sites has
  `A(S) ≥ 1`.
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace Ising3D

noncomputable section

/-! ## Ordinary versus Euler derivative on an open set -/

/-- The recursion `s(k + 1, a) = s(k, a - 1) - k s(k, a)` of the falling-factorial
coefficients, paired with an arbitrary sequence `Θ`. -/
theorem combR_lowTF_fall_succ (k : ℕ) (Θ : ℕ → ℂ) :
    ∑ a ∈ Finset.range (k + 2), (((descPochhammer ℤ (k + 1)).coeff a : ℤ) : ℂ) * Θ a =
      ∑ a ∈ Finset.range (k + 1), (((descPochhammer ℤ k).coeff a : ℤ) : ℂ) * Θ (a + 1) -
        (k : ℂ) * ∑ a ∈ Finset.range (k + 1),
          (((descPochhammer ℤ k).coeff a : ℤ) : ℂ) * Θ a := by
  set p := descPochhammer ℤ k with hp
  have hrec : descPochhammer ℤ (k + 1) = p * (Polynomial.X - Polynomial.C (k : ℤ)) := by
    rw [descPochhammer_succ_right, hp, map_natCast]
  have hsucc : ∀ a, (descPochhammer ℤ (k + 1)).coeff (a + 1) =
      p.coeff a - p.coeff (a + 1) * k := fun a ↦ by
    rw [hrec, Polynomial.coeff_mul_X_sub_C]
  have hzero : (descPochhammer ℤ (k + 1)).coeff 0 = -(p.coeff 0 * k) := by
    rw [hrec, Polynomial.mul_coeff_zero]
    simp
  have htop : p.coeff (k + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp, descPochhammer_natDegree]; omega)
  have hshift : ∑ a ∈ Finset.range (k + 1), ((p.coeff a : ℤ) : ℂ) * Θ a =
      ∑ a ∈ Finset.range (k + 1), ((p.coeff (a + 1) : ℤ) : ℂ) * Θ (a + 1) +
        ((p.coeff 0 : ℤ) : ℂ) * Θ 0 := by
    have h := Finset.sum_range_succ' (fun a ↦ ((p.coeff a : ℤ) : ℂ) * Θ a) (k + 1)
    rw [Finset.sum_range_succ (fun a ↦ ((p.coeff a : ℤ) : ℂ) * Θ a) (k + 1), htop,
      Int.cast_zero, zero_mul, add_zero] at h
    exact h
  have hmid : ∑ a ∈ Finset.range (k + 1),
      (((p.coeff a - p.coeff (a + 1) * k : ℤ) : ℂ) * Θ (a + 1)) =
      ∑ a ∈ Finset.range (k + 1), ((p.coeff a : ℤ) : ℂ) * Θ (a + 1) -
        (k : ℂ) * ∑ a ∈ Finset.range (k + 1), ((p.coeff (a + 1) : ℤ) : ℂ) * Θ (a + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    ring
  rw [Finset.sum_range_succ', hshift]
  simp only [hsucc, hzero]
  rw [hmid]
  push_cast
  ring

/-- Iterated Euler derivatives of a holomorphic function are holomorphic. -/
theorem combR_lowTF_analytic_theta {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U)
    (a : ℕ) : AnalyticOnNhd ℂ (lowTX_theta^[a] g) U := by
  induction a with
  | zero => exact hg
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact analyticOnNhd_id.mul ih.deriv

/-- **`u^k g^{(k)} = θ(θ - 1)⋯(θ - k + 1) g`** on an open set where `g` is holomorphic. -/
theorem combR_lowTF_pow_mul_iterDeriv {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) (k : ℕ) : ∀ u ∈ U, u ^ k * (deriv^[k] g) u =
      ∑ a ∈ Finset.range (k + 1),
        (((descPochhammer ℤ k).coeff a : ℤ) : ℂ) * (lowTX_theta^[a] g) u := by
  have hθ := combR_lowTF_analytic_theta hg
  induction k with
  | zero =>
    intro u _
    simp
  | succ k ih =>
    intro u hu
    set s : ℕ → ℂ := fun a ↦ (((descPochhammer ℤ k).coeff a : ℤ) : ℂ) with hs
    have hev : (fun w ↦ w ^ k * (deriv^[k] g) w) =ᶠ[𝓝 u]
        fun w ↦ ∑ a ∈ Finset.range (k + 1), s a * (lowTX_theta^[a] g) w :=
      Filter.eventually_of_mem (hU.mem_nhds hu) ih
    have hL : HasDerivAt (fun w ↦ w ^ k * (deriv^[k] g) w)
        ((k : ℂ) * u ^ (k - 1) * (deriv^[k] g) u + u ^ k * (deriv^[k + 1] g) u) u := by
      have h1 := hasDerivAt_pow k u
      have h2 := ((hg.iterated_deriv k) u hu).differentiableAt.hasDerivAt
      rw [Function.iterate_succ_apply']
      exact h1.mul h2
    have hR : HasDerivAt (fun w ↦ ∑ a ∈ Finset.range (k + 1), s a * (lowTX_theta^[a] g) w)
        (∑ a ∈ Finset.range (k + 1), s a * deriv (lowTX_theta^[a] g) u) u :=
      HasDerivAt.fun_sum fun a _ ↦ ((hθ a u hu).differentiableAt.hasDerivAt).const_mul (s a)
    have heq := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    have hpow : u * ((k : ℂ) * u ^ (k - 1)) = (k : ℂ) * u ^ k := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    have hθs : ∑ a ∈ Finset.range (k + 1), s a * (lowTX_theta^[a + 1] g) u =
        u * ∑ a ∈ Finset.range (k + 1), s a * deriv (lowTX_theta^[a] g) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Function.iterate_succ_apply', lowTX_theta]
      ring
    have key : u ^ (k + 1) * (deriv^[k + 1] g) u =
        ∑ a ∈ Finset.range (k + 1), s a * (lowTX_theta^[a + 1] g) u -
          (k : ℂ) * ∑ a ∈ Finset.range (k + 1), s a * (lowTX_theta^[a] g) u := by
      rw [← ih u hu, hθs, ← heq]
      linear_combination (-(deriv^[k] g) u) * hpow
    rw [key, combR_lowTF_fall_succ]

/-- **Ordinary to Euler derivative on an open set.** If `g` is holomorphic on the open set `U`
and a nonzero polynomial with coefficients in `ℂ[u]` vanishes on `g, g', g'', …` throughout
`U`, then a nonzero polynomial with coefficients in `ℂ[u]` vanishes on `g, θg, θ²g, …`
throughout `U`. -/
theorem combR_lowTF_euler_of_ord {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) {P : MvPolynomial ℕ ℂ[X]} (hP0 : P ≠ 0)
    (hP : ∀ u ∈ U,
      MvPolynomial.eval₂ (Polynomial.evalRingHom u) (fun a ↦ (deriv^[a] g) u) P = 0) :
    ∃ Q : MvPolynomial ℕ ℂ[X], Q ≠ 0 ∧ ∀ u ∈ U,
      MvPolynomial.eval₂ (Polynomial.evalRingHom u) (fun a ↦ (lowTX_theta^[a] g) u) Q = 0 := by
  set M : ℕ := P.support.sup spread_weight with hM
  refine ⟨MvPolynomial.aeval (R := ℂ[X]) spread_fallForm (spread_homog Polynomial.X M P),
    ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hP0
    have hne : spread_homog Polynomial.X M P ≠ 0 := by
      intro h0
      have := spread_coeff_homog Polynomial.X M P m₀
      rw [h0] at this
      exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hm₀ this.symm
    intro h0
    exact hne (spread_aeval_injective spread_fallForm spread_fallForm_sub_X_mem
      (h0.trans (map_zero _).symm))
  · intro u hu
    rw [lowTX_eval₂_aeval]
    have hfall : (fun k ↦ MvPolynomial.eval₂ (Polynomial.evalRingHom u)
        (fun a ↦ (lowTX_theta^[a] g) u) (spread_fallForm k)) =
        fun k ↦ (Polynomial.evalRingHom u Polynomial.X) ^ k * (deriv^[k] g) u := by
      funext k
      rw [spread_eval₂_fallForm, ← combR_lowTF_pow_mul_iterDeriv hU hg k u hu,
        Polynomial.coe_evalRingHom, Polynomial.eval_X]
    rw [hfall, spread_eval₂_homog _ _ _ _ _ fun m hm ↦ Finset.le_sup (f := spread_weight) hm,
      hP u hu, mul_zero]

/-- **Ordinary to Euler derivative on the slit disc.** -/
theorem combR_lowTF_eulerOnSlit_of_ord {g : ℂ → ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (lowTX_slitDisc r))
    (h : ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ u : ℂ, ‖u‖ < r → u ∈ Complex.slitPlane →
      MvPolynomial.eval₂ (Polynomial.evalRingHom u) (fun a ↦ (deriv^[a] g) u) P = 0) :
    lowTX_ADEEulerOnSlit g r := by
  obtain ⟨P, hP0, hP⟩ := h
  obtain ⟨Q, hQ0, hQ⟩ := combR_lowTF_euler_of_ord (lowTX_isOpen_slitDisc r) hg hP0
    fun u hu ↦ hP u hu.1 hu.2
  exact ⟨Q, hQ0, fun u hu hus ↦ hQ u ⟨hu, hus⟩⟩

/-! ## Reduction to slices for `∂_V` -/

/-- The ordinary jets in `u` at `(q₀, v)` are those of the slice `u ↦ G(q₀, u)`. -/
theorem combR_lowTF_derivU_iterate_slice (G : ℂ × ℂ → ℂ) (q₀ : ℂ) (a : ℕ) :
    (fun v ↦ (lowTA_derivU^[a] G) (q₀, v)) = deriv^[a] fun u ↦ G (q₀, u) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lowTA_derivU]
    simp only
    rw [ih]

/-- **Reduction to slices, ordinary derivative.** If for every real transcendental `t ∈ (0, r)`
the slice `u ↦ G(t, u)` is holomorphic on the slit disc of radius `r` and satisfies no
algebraic differential equation in `θ` there, then `G` satisfies no algebraic differential
equation in `∂_u` over `ℂ(q, u)` on the slit polydisc of radius `r`. -/
theorem combR_lowTF_not_ordOnSlit {G : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (han : ∀ t : ℝ, 0 < t → t < r →
      AnalyticOnNhd ℂ (fun u ↦ G ((t : ℂ), u)) (lowTX_slitDisc r))
    (hslice : ∀ t : ℝ, 0 < t → t < r → Transcendental ℚ (t : ℂ) →
      ¬ lowTX_ADEEulerOnSlit (fun u ↦ G ((t : ℂ), u)) r) :
    ¬ ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTX_slit r,
      MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P =
        0 := by
  rintro ⟨P, hP0, hP⟩
  obtain ⟨t, ht0, htr, htt, hPt⟩ := lowTX_exists_good_q₀ P hP0 hr
  refine hslice t ht0 htr htt (combR_lowTF_eulerOnSlit_of_ord (han t ht0 htr)
    ⟨MvPolynomial.map (lowTX_evQ t) P, hPt, fun u hu hus ↦ ?_⟩)
  have hmem : ((t : ℂ), u) ∈ lowTX_slit r := by
    refine ⟨⟨?_, hu⟩, Complex.ofReal_mem_slitPlane.2 ht0, hus⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htr
  have h := hP _ hmem
  rw [MvPolynomial.eval₂_map, lowTX_evalRingHom_comp_evQ]
  have hj : (fun a ↦ (deriv^[a] fun u ↦ G ((t : ℂ), u)) u) =
      fun a ↦ (lowTA_derivU^[a] G) ((t : ℂ), u) := by
    funext a
    rw [← combR_lowTF_derivU_iterate_slice]
  rw [hj]
  exact h

/-! ## Holomorphy of the slices -/

/-- The slice `u ↦ 𝒫(q₀, u)` of the full pressure is holomorphic on the slit disc of radius
`r ≤ ρ` for `|q₀| < ρ`. -/
theorem combR_lowTF_analytic_pressureSlice {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) {r : ℝ}
    (hrρ : r ≤ lowTA_rho) :
    AnalyticOnNhd ℂ (fun u ↦ lowTX_pressure (q₀, u)) (lowTX_slitDisc r) := by
  intro v hv
  have hF : AnalyticAt ℂ (fun u ↦ lowTA_F (q₀, u)) v :=
    lowTX_analytic_sliceJet hq 0 v (mem_ball_zero_iff.2 (hv.1.trans_le hrρ))
  show AnalyticAt ℂ (fun u ↦ -(1 / 4) * Complex.log q₀ - (1 / 2) * Complex.log u +
    lowTA_F (q₀, u)) v
  have hlog : AnalyticAt ℂ (fun u ↦ -(1 / 4) * Complex.log q₀ - (1 / 2) * Complex.log u) v :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_clog hv.2))
  exact hlog.add hF

/-- The slice `u ↦ 𝒵(q₀, u)` of the full partition function per site is holomorphic on the slit
disc of radius `r ≤ ρ` for `|q₀| < ρ`. -/
theorem combR_lowTF_analytic_partitionZSlice {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) {r : ℝ}
    (hrρ : r ≤ lowTA_rho) :
    AnalyticOnNhd ℂ (fun u ↦ lowTX_partitionZ (q₀, u)) (lowTX_slitDisc r) := fun v hv ↦ by
  unfold lowTX_partitionZ
  exact (combR_lowTF_analytic_pressureSlice hq hrρ v hv).cexp

/-- The slice `u ↦ q₀^{-1/4} u^{-1/2} e^{F(q₀, u)}` is holomorphic on the slit disc of radius
`r ≤ ρ` for `|q₀| < ρ`. -/
theorem combR_lowTF_analytic_ZSlice {q₀ : ℂ} (hq : ‖q₀‖ < lowTA_rho) {r : ℝ}
    (hrρ : r ≤ lowTA_rho) :
    AnalyticOnNhd ℂ (fun u ↦ comb_lowT_Z (q₀, u)) (lowTX_slitDisc r) := by
  intro v hv
  have hF : AnalyticAt ℂ (fun u ↦ lowTA_F (q₀, u)) v :=
    lowTX_analytic_sliceJet hq 0 v (mem_ball_zero_iff.2 (hv.1.trans_le hrρ))
  have h1 : AnalyticAt ℂ (fun u : ℂ ↦ u ^ (-(1 / 2) : ℂ)) v :=
    analyticAt_id.cpow analyticAt_const hv.2
  have h2 : AnalyticAt ℂ (fun u : ℂ ↦ q₀ ^ (-(1 / 4) : ℂ) * u ^ (-(1 / 2) : ℂ)) v :=
    analyticAt_const.mul h1
  unfold comb_lowT_Z
  exact h2.mul hF.cexp

/-! ## Linear relations -/

/-- The linear polynomial `Σ_i a_i Y_i` in the jet variables. -/
def combR_lowTF_linPoly {A : Type*} [CommRing A] (a : ℕ →₀ A) : MvPolynomial ℕ A :=
  a.sum fun i c ↦ MvPolynomial.C c * MvPolynomial.X i

/-- A nonzero family of coefficients gives a nonzero linear polynomial. -/
theorem combR_lowTF_linPoly_ne_zero {A : Type*} [CommRing A] {a : ℕ →₀ A} (ha : a ≠ 0) :
    combR_lowTF_linPoly a ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (Finsupp.ext hc)
  intro h0
  apply hj
  have hc := congrArg (fun p : MvPolynomial ℕ A ↦ p.coeff (Finsupp.single j 1)) h0
  simp only [combR_lowTF_linPoly, Finsupp.sum, MvPolynomial.coeff_sum,
    MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
    Finsupp.single_left_inj one_ne_zero, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_ite_eq'] at hc
  split_ifs at hc with hmem
  · exact hc
  · exact Finsupp.notMem_support_iff.1 hmem

/-- Evaluation of the linear polynomial: `Σ_i f(a_i) z_i`. -/
theorem combR_lowTF_eval₂_linPoly {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (z : ℕ → B) (a : ℕ →₀ A) :
    MvPolynomial.eval₂ f z (combR_lowTF_linPoly a) = a.sum fun i c ↦ f c * z i := by
  rw [combR_lowTF_linPoly, Finsupp.sum, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rfl

/-! ## Affine images of one-variable series -/

/-- The substitution `Y₀ ↦ a + b Y₀`, `Y_k ↦ b Y_k` (`k ≥ 1`) of the jet variables. -/
def combR_lowTF_affSub {A : Type*} [CommRing A] (a b : A) (k : ℕ) : MvPolynomial ℕ A :=
  if k = 0 then MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0
  else MvPolynomial.C b * MvPolynomial.X k

/-- Two affine substitutions with `a + b c = 0` and `b d = 1` compose to the identity. -/
theorem combR_lowTF_affSub_comp {A : Type*} [CommRing A] (a b c d : A) (h1 : a + b * c = 0)
    (h2 : b * d = 1) (P : MvPolynomial ℕ A) :
    MvPolynomial.aeval (combR_lowTF_affSub c d)
      (MvPolynomial.aeval (combR_lowTF_affSub a b) P) = P := by
  rw [MvPolynomial.comp_aeval_apply]
  have e1 : MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.C c =
      (0 : MvPolynomial ℕ A) := by
    rw [← map_mul, ← map_add, h1, map_zero]
  have e2 : MvPolynomial.C b * MvPolynomial.C d = (1 : MvPolynomial ℕ A) := by
    rw [← map_mul, h2, map_one]
  have h : (fun i ↦ MvPolynomial.aeval (combR_lowTF_affSub c d) (combR_lowTF_affSub a b i)) =
      MvPolynomial.X := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [combR_lowTF_affSub, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      linear_combination e1 + (MvPolynomial.X 0 : MvPolynomial ℕ A) * e2
    · simp only [combR_lowTF_affSub, hi, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      linear_combination (MvPolynomial.X i : MvPolynomial ℕ A) * e2
  rw [h, MvPolynomial.aeval_X_left_apply]

/-- Iterates of an operator `D` with `D(a + bJ) = b DJ` on an affine image:
`D^{k+1}(a + bH) = b D^{k+1} H`. -/
theorem combR_lowTF_iterate_affine (D : ℂ⟦X⟧ → ℂ⟦X⟧)
    (hD : ∀ (a b : ℂ) (J : ℂ⟦X⟧),
      D (PowerSeries.C a + PowerSeries.C b * J) = PowerSeries.C b * D J)
    (H : ℂ⟦X⟧) (a b : ℂ) (k : ℕ) :
    D^[k + 1] (PowerSeries.C a + PowerSeries.C b * H) = PowerSeries.C b * D^[k + 1] H := by
  induction k with
  | zero => exact hD a b H
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' D (k + 1)]
    have h := hD 0 b (D^[k + 1] H)
    rwa [map_zero, zero_add] at h

/-- **Affine images in one variable.** If a nonzero polynomial with coefficients in `ℂ[u]`
vanishes on the `D`-jets of `a + bH`, `b ≠ 0`, then one vanishes on the `D`-jets of `H`
(for an operator `D` with `D(a + bJ) = b DJ`). -/
theorem combR_lowTF_ADE_of_affine (D : ℂ⟦X⟧ → ℂ⟦X⟧)
    (hD : ∀ (a b : ℂ) (J : ℂ⟦X⟧),
      D (PowerSeries.C a + PowerSeries.C b * J) = PowerSeries.C b * D J)
    (H : ℂ⟦X⟧) (a b : ℂ) (hb : b ≠ 0) (P : MvPolynomial ℕ ℂ[X]) (hP0 : P ≠ 0)
    (hP : MvPolynomial.aeval (fun k ↦ D^[k] (PowerSeries.C a + PowerSeries.C b * H)) P = 0) :
    ∃ Q : MvPolynomial ℕ ℂ[X], Q ≠ 0 ∧ MvPolynomial.aeval (fun k ↦ D^[k] H) Q = 0 := by
  refine ⟨MvPolynomial.aeval (combR_lowTF_affSub (Polynomial.C a) (Polynomial.C b)) P,
    fun h0 ↦ hP0 ?_, ?_⟩
  · rw [← combR_lowTF_affSub_comp (Polynomial.C a) (Polynomial.C b) (Polynomial.C (-a / b))
      (Polynomial.C b⁻¹) ?_ ?_ P, h0, map_zero]
    · rw [← map_mul, ← map_add, show a + b * (-a / b) = 0 by field_simp; ring, map_zero]
    · rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  · rw [MvPolynomial.comp_aeval_apply]
    convert hP using 3
    funext k
    rcases k with _ | k
    · simp only [combR_lowTF_affSub, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, spread_algebraMap_coe, Polynomial.coe_C, Function.iterate_zero,
        id]
    · simp only [combR_lowTF_affSub, Nat.add_one_ne_zero, ↓reduceIte, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, spread_algebraMap_coe, Polynomial.coe_C]
      exact (combR_lowTF_iterate_affine D hD H a b k).symm

/-- `d/du (a + bJ) = b dJ/du`. -/
theorem combR_lowTF_derivative_affine (a b : ℂ) (J : ℂ⟦X⟧) :
    PowerSeries.derivative (PowerSeries.C a + PowerSeries.C b * J) =
      PowerSeries.C b * PowerSeries.derivative J := by
  rw [map_add, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_C,
    smul_zero, add_zero, zero_add, smul_eq_mul]

/-- `θ (a + bJ) = b θJ` for `θ = u d/du`. -/
theorem combR_lowTF_theta_affine (a b : ℂ) (J : ℂ⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.C a + PowerSeries.C b * J) =
      PowerSeries.C b * (PowerSeries.X * PowerSeries.derivative J) := by
  rw [combR_lowTF_derivative_affine]
  ring

/-! ## The slice at `Q = 0` -/

/-- `[Q^a V^m] (Ξ(T) - 1)^{k+1} = 0` for `a = 0`: every nonempty set of sites has
`A(S) ≥ 1`. -/
theorem combR_lowTF_coeff_pow_zero_left (T : Finset Site) (k : ℕ) {e : Fin 2 →₀ ℕ}
    (he : e 0 = 0) : MvPowerSeries.coeff e ((lowTM_ser T - 1) ^ (k + 1)) = 0 := by
  rw [pow_succ, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 0 = 0 := by
    have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    simp only [Finsupp.add_apply, he] at h
    omega
  rw [lowTM_coeff_ser_sub_one, Finset.sum_eq_zero, mul_zero]
  intro S _
  refine ite_eq_right_iff.2 fun hSe ↦ ?_
  exfalso
  obtain ⟨hS, hexp⟩ := hSe
  have h1 := lowTA_one_le_A hS
  have h2 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hexp
  simp only [lowTM_expo_zero, hp2] at h2
  omega

/-- **`𝓕_LT(0, V) = 0` formally**: `[Q^0 V^m] 𝓕_LT = 0` for every `m`. -/
theorem combR_lowTF_coeff_zero_left (m : ℕ) :
    MvPowerSeries.coeff (lowT_mono 0 m) lowT_freeEnergy = 0 := by
  have he : lowT_mono 0 m 0 = 0 := lowTC_mono_zero 0 m
  rw [lowTM_coeff_freeEnergy, lowTM_lim]
  refine Finset.sum_eq_zero fun T₀ _ ↦ ?_
  rw [lowTM_w, map_sum]
  refine Finset.sum_eq_zero fun T' _ ↦ ?_
  rw [MvPowerSeries.coeff_smul, lowTM_coeff_log, Finset.sum_eq_zero, mul_zero]
  intro k _
  rcases k with _ | k
  · simp
  · rw [combR_lowTF_coeff_pow_zero_left T' k he, smul_zero]

end

end Ising3D
