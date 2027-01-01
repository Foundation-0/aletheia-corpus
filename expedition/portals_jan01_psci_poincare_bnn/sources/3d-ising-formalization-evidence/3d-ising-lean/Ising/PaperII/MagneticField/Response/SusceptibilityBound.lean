import Ising.Shared.Pressure.Anisotropic.Roots
import Ising.Shared.Pressure.Anisotropic.Lattice
import Ising.Shared.Criticality.MeanField.Derivatives
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv
import Ising.PaperII.MagneticField.Correlations.Magnetization
import Ising.PaperII.MagneticField.Correlations.Griffiths
import Ising.PaperII.Moments.Thermodynamics.Definitions
import Ising.Shared.Criticality.Susceptibility.Definitions
import Ising.Shared.Criticality.Susceptibility.Limit

set_option autoImplicit false

/-!
# The moment series of the Lee–Yang measure is bounded by the susceptibility

Lemma B of the decomposition of 17 December (section 8 of Paper II): when the two-point function
is summable, `χ(K) = 1 + Σ_{n ≥ 1} M_n(K) ≤ Σ_x ⟨σ_0 σ_x⟩_K`. Route: (B1) for a Lee–Yang polynomial
the magnetization `m_P(h) = 1 - 2tP'(t)/(vP(t))`, `t = e^{-2h}`, is at most `tanh h · χ_P`, factor
by factor; (B2) the free-box partition function is the lattice-gas polynomial; (B3) on a free box
the total magnetization is at most `|Λ| tanh h · χ` (second field derivative at `0`, Griffiths,
translation invariance); (B4) in the limit `m(K, h) ≤ tanh h · χ(K)` by convexity of the
pressures; (B5) `m/h → χ` gives the lemma.

In the proof below the Lee–Yang factorisation `Ξ_Λ = Π_i (1 - c_i z)`, `|c_i| = 1`, is used in the
form `log Z_Λ(h) = Σ_b K + ½ Σ_i log (2 cosh 2h - 2 Re c_i)` (`h ≠ 0`), whose field derivative is
`tanh h · Σ_i (1 + (1 + Re c_i)/(cosh 2h - Re c_i))`; the second factor decreases in `h > 0`, and
its limit at `0⁺` is the field derivative at `0` of the total magnetization,
`Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_Λ`. Step (B4) uses the mean value theorem instead of convexity.
-/

open Filter Topology

noncomputable section

namespace Ising3D

/-! ### Elementary facts -/

/-- `tanh` is monotone. -/
theorem suscLe_aux_tanh_le_tanh {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have h1 : Real.sinh (a - b) ≤ 0 := Real.sinh_nonpos_iff.2 (by linarith)
  rw [Real.sinh_sub] at h1
  linarith

/-- `‖1 - c t‖² = 1 - 2 t Re c + t²` for `|c| = 1` and real `t`. -/
theorem suscLe_aux_normSq_one_sub {c : ℂ} (hc : ‖c‖ = 1) (t : ℝ) :
    Complex.normSq (1 - c * t) = 1 - 2 * t * c.re + t ^ 2 := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    have h2 := Complex.normSq_eq_norm_sq c
    rw [hc, Complex.normSq_apply] at h2
    linarith
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  linear_combination t ^ 2 * h1

/-- The real part of a number of modulus `1` is less than `cosh 2s` when `s ≠ 0`. -/
theorem suscLe_aux_re_lt_cosh {c : ℂ} (hc : ‖c‖ = 1) {s : ℝ} (hs : s ≠ 0) :
    c.re < Real.cosh (2 * s) := by
  have h1 : c.re ≤ 1 := hc ▸ Complex.re_le_norm c
  have h2 : 1 < Real.cosh (2 * s) := Real.one_lt_cosh.2 (mul_ne_zero two_ne_zero hs)
  linarith

/-! ### The Lee–Yang form of the partition function -/

/-- For a Lee–Yang factorisation `P = Π_i (1 - c_i X)`, `|c_i| = 1`:
`(e^{sv} P(e^{-2s}))² = Π_i (2 cosh 2s - 2 Re c_i)`. -/
theorem suscLe_aux_poly_sq {P : Polynomial ℝ} {v : ℕ} {c : Fin v → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (s : ℝ) :
    (Real.exp (s * v) * P.eval (Real.exp (-2 * s))) ^ 2 =
      ∏ i, (2 * Real.cosh (2 * s) - 2 * (c i).re) := by
  have h := congrArg Complex.normSq (anisoBS_poly_eval_eq_prod hfac (Real.exp (-2 * s)))
  rw [Complex.normSq_ofReal, map_prod] at h
  have he : Real.exp (s * v) ^ 2 = ∏ _i : Fin v, Real.exp (2 * s) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul]
    ring_nf
  rw [mul_pow, he, sq, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [suscLe_aux_normSq_one_sub (hc i), Real.cosh_eq]
  have hu := Real.exp_pos (2 * s)
  have hinv : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hinv, show -(2 * s) = -2 * s by ring, hinv]
  field_simp
  ring

/-- **Lee–Yang form of the free energy.** For `K ≥ 0`, a Lee–Yang factorisation
`Ξ_Λ = Π_i (1 - c_i X)` of the lattice-gas polynomial and `s ≠ 0`:
`log Z_Λ(K, s) = Σ_b K + ½ Σ_i log (2 cosh 2s - 2 Re c_i)`. -/
theorem suscLe_aux_log_partitionFn (Λ : Finset Site) (K : ℝ) {c : Fin Λ.card → ℂ}
    (hc : ∀ i, ‖c i‖ = 1)
    (hfac : (anisoBS_gasPoly Λ fun _ ↦ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) {s : ℝ} (hs : s ≠ 0) :
    Real.log (partitionFn Λ (fun _ ↦ K) s) =
      (∑ _b ∈ bonds Λ, K) + (∑ i, Real.log (2 * Real.cosh (2 * s) - 2 * (c i).re)) / 2 := by
  set X := Real.exp (s * Λ.card) * (anisoBS_gasPoly Λ fun _ ↦ K).eval (Real.exp (-2 * s))
    with hX
  have hXpos : 0 < X := mul_pos (Real.exp_pos _)
    (anisoBS_gasPoly_eval_pos Λ _ (Real.exp_pos _).le)
  have hZ : partitionFn Λ (fun _ ↦ K) s = Real.exp (∑ _b ∈ bonds Λ, K) * X := by
    rw [anisoBS_partitionFn_eq_gasPoly, hX, Real.exp_add, mul_assoc]
  have hD : ∀ i, 2 * Real.cosh (2 * s) - 2 * (c i).re ≠ 0 := fun i ↦ by
    have := suscLe_aux_re_lt_cosh (hc i) hs
    linarith
  have hlogX : Real.log X = (∑ i, Real.log (2 * Real.cosh (2 * s) - 2 * (c i).re)) / 2 := by
    rw [← Real.log_prod fun i _ ↦ hD i, ← suscLe_aux_poly_sq hc hfac s, ← hX,
      Real.log_pow]
    push_cast
    ring
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' hXpos.ne', Real.log_exp, hlogX]

/-- The field derivative of `½ log (2 cosh 2s - 2a)` is `tanh s · (1 + (1 + a)/(cosh 2s - a))`
where `cosh 2s ≠ a`. -/
theorem suscLe_aux_hasDerivAt_log_cosh (a : ℝ) {s : ℝ} (hs : a < Real.cosh (2 * s)) :
    HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.cosh (2 * u) - 2 * a) / 2)
      (Real.tanh s * (1 + (1 + a) / (Real.cosh (2 * s) - a))) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.cosh (2 * u)) (Real.sinh (2 * s) * (2 * 1)) s :=
    (Real.hasDerivAt_cosh (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
  have h2 := (((h1.const_mul 2).sub_const (2 * a)).log (by linarith)).div_const 2
  convert h2 using 1
  have hc := Real.cosh_pos s
  have hD : Real.cosh (2 * s) - a ≠ 0 := by linarith
  have hD2 : 2 * Real.cosh (2 * s) - 2 * a ≠ 0 := by linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, Real.cosh_two_mul] at *
  field_simp
  have := Real.cosh_sq s
  linear_combination (-Real.sinh s) * this

/-- **Lee–Yang form of the magnetization.** For `K ≥ 0`, a Lee–Yang factorisation of the
lattice-gas polynomial and `s > 0`:
`Σ_{x ∈ Λ} ⟨σ_x⟩_{Λ, K, s} = tanh s · Σ_i (1 + (1 + Re c_i)/(cosh 2s - Re c_i))`. -/
theorem suscLe_aux_mag_eq (Λ : Finset Site) (K : ℝ) {c : Fin Λ.card → ℂ}
    (hc : ∀ i, ‖c i‖ = 1)
    (hfac : (anisoBS_gasPoly Λ fun _ ↦ K).map (algebraMap ℝ ℂ) =
      ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) {s : ℝ} (hs : 0 < s) :
    ∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) s (fun S ↦ spin S x) =
      Real.tanh s * ∑ i, (1 + (1 + (c i).re) / (Real.cosh (2 * s) - (c i).re)) := by
  have hF : HasDerivAt (fun u : ℝ ↦ (∑ _b ∈ bonds Λ, K) +
      ∑ i, Real.log (2 * Real.cosh (2 * u) - 2 * (c i).re) / 2)
      (∑ i, Real.tanh s * (1 + (1 + (c i).re) / (Real.cosh (2 * s) - (c i).re))) s :=
    (HasDerivAt.fun_sum fun i _ ↦
      suscLe_aux_hasDerivAt_log_cosh (c i).re (suscLe_aux_re_lt_cosh (hc i) hs.ne')).const_add _
  have heq : (fun u : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ K) u)) =ᶠ[𝓝 s]
      fun u : ℝ ↦ (∑ _b ∈ bonds Λ, K) +
        ∑ i, Real.log (2 * Real.cosh (2 * u) - 2 * (c i).re) / 2 := by
    filter_upwards [lt_mem_nhds hs] with u hu
    rw [suscLe_aux_log_partitionFn Λ K hc hfac hu.ne', Finset.sum_div]
  rw [Finset.mul_sum]
  exact (magMF_hasDerivAt_log_partitionFn_field Λ K s).unique (hF.congr_of_eventuallyEq heq)

/-- The field derivative at `0` of the total magnetization of a finite region is
`Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_{Λ, K, 0}`. -/
theorem suscLe_aux_hasDerivAt_mag_zero (Λ : Finset Site) (K : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) s (fun S ↦ spin S x))
      (∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x * spin S y)) 0 := by
  have h := HasDerivAt.fun_sum (u := Λ) fun x _ ↦
    magMF_hasDerivAt_gibbs_field Λ (fun S ↦ spin S x) K 0
  convert h using 1
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [exAP_gks_gibbs_spin_zero_field Λ K hx]
  ring

/-- **(B3) The finite-volume bound.** For `K ≥ 0` and `h > 0`, on every finite region:
`Σ_{x ∈ Λ} ⟨σ_x⟩_{Λ, K, h} ≤ tanh h · Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_{Λ, K, 0}`. -/
theorem suscLe_aux_box_mag_le (Λ : Finset Site) {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    ∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) h (fun S ↦ spin S x) ≤
      Real.tanh h * ∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x * spin S y) := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots
    (anisoBS_gasPoly_isLeeYangPoly Λ (fun _ ↦ K) fun _ ↦ hK)
  set M : ℝ → ℝ := fun s ↦ ∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) s (fun S ↦ spin S x) with hM
  set V : ℝ := ∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x * spin S y)
  set R : ℝ → ℝ := fun s ↦ ∑ i, (1 + (1 + (c i).re) / (Real.cosh (2 * s) - (c i).re)) with hR
  have hMR : ∀ s, 0 < s → M s = Real.tanh s * R s := fun s hs ↦
    suscLe_aux_mag_eq Λ K hc hfac hs
  have hM0 : M 0 = 0 := Finset.sum_eq_zero fun x hx ↦ exAP_gks_gibbs_spin_zero_field Λ K hx
  have hanti : ∀ s, 0 < s → s ≤ h → R h ≤ R s := by
    intro s hs hsh
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hre := (abs_le.1 ((hc i) ▸ Complex.abs_re_le_norm (c i))).1
    have hlt := suscLe_aux_re_lt_cosh (hc i) hs.ne'
    have hcs : Real.cosh (2 * s) ≤ Real.cosh (2 * h) :=
      Real.cosh_le_cosh.2 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
    gcongr
    linarith
  have hslope : Tendsto (fun s ↦ M s / s) (𝓝[>] 0) (𝓝 V) := by
    have h1 := (suscLe_aux_hasDerivAt_mag_zero Λ K).tendsto_slope_zero_right
    refine h1.congr fun s ↦ ?_
    rw [zero_add]
    change s⁻¹ • (M s - M 0) = M s / s
    rw [hM0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hlim : Tendsto R (𝓝[>] 0) (𝓝 V) := by
    have h2 := hslope.div exAC_tanh_div_tendsto one_ne_zero
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [Pi.div_apply, hMR s hs0]
    have ht := (exAP_tanh_pos s hs0).ne'
    field_simp
  have hRV : R h ≤ V := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with s hs
    exact hanti s hs.1 hs.2.le
  rw [show (∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) h (fun S ↦ spin S x)) = M h from rfl, hMR h hh]
  exact mul_le_mul_of_nonneg_left hRV (exAP_tanh_pos h hh).le

/-! ### The infinite-volume bound -/

/-- **Box chord bound.** For `K ≥ 0` with summable two-point function, `h > 0` and `δ > 0`, the
box free energies per site satisfy `f_L(h + δ) - f_L(h) ≤ δ tanh(h + δ) χ(K)`. -/
theorem suscLe_aux_box_chord_le {K : ℝ} (hK : 0 ≤ K) (hs : Summable (twoPoint K))
    (L : Fin 3 → ℕ) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    Real.log (partitionFn (box L) (fun _ ↦ K) (h + δ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        Real.log (partitionFn (box L) (fun _ ↦ K) h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) ≤
      δ * (Real.tanh (h + δ) * susceptibility K) := by
  set Λ := box L with hΛ
  set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hN
  set V : ℝ := ∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ K) 0 (fun S ↦ spin S x * spin S y) with hV
  have hχ : 0 ≤ susceptibility K := tsum_nonneg (twoPoint_nonneg K hK)
  have htδ : 0 < Real.tanh (h + δ) := exAP_tanh_pos _ (by linarith)
  have hR : 0 ≤ δ * (Real.tanh (h + δ) * susceptibility K) := by positivity
  rcases (Nat.cast_nonneg (L 0 * L 1 * L 2) : (0 : ℝ) ≤ N).eq_or_lt with hN0 | hNpos
  · rw [show N = 0 from hN0.symm, div_zero, div_zero, sub_zero]
    exact hR
  have hcard : (Λ.card : ℝ) = N := by rw [hΛ, card_box]
  have hVχ : V ≤ N * susceptibility K := by
    have h1 := suscFinReal_le_susceptibility hK hs Λ
    rw [suscFinReal, hcard, div_le_iff₀ hNpos] at h1
    linarith
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
    suscGibbs_pair_nonneg hK hx hy
  set F : ℝ → ℝ := fun u ↦ Real.log (partitionFn Λ (fun _ ↦ K) u) with hF
  have hd : ∀ u, HasDerivAt F (∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) u (fun S ↦ spin S x)) u :=
    fun u ↦ magMF_hasDerivAt_log_partitionFn_field Λ K u
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F _ (by linarith : h < h + δ)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u _ ↦ hd u
  have hbound : ∑ x ∈ Λ, gibbs Λ (fun _ ↦ K) ξ (fun S ↦ spin S x) ≤
      Real.tanh (h + δ) * (N * susceptibility K) :=
    (suscLe_aux_box_mag_le Λ hK (hh.trans hξ.1)).trans
      (mul_le_mul (suscLe_aux_tanh_le_tanh hξ.2.le) hVχ hV0 htδ.le)
  rw [hξeq, add_sub_cancel_left, div_le_iff₀ hδ] at hbound
  rw [← sub_div, div_le_iff₀ hNpos]
  change F (h + δ) - F h ≤ _
  nlinarith

/-- **(B4) The magnetization bound.** For `K ≥ 0` with summable two-point function and `h > 0`:
`m(K, h) ≤ tanh h · χ(K)`. -/
theorem suscLe_aux_mag_le {K : ℝ} (hK : 0 ≤ K) (hs : Summable (twoPoint K)) {h : ℝ}
    (hh : 0 < h) : exAG_mag K h ≤ Real.tanh h * susceptibility K := by
  set p : ℝ → ℝ := fun u ↦ pressure (fun _ ↦ K) u with hp
  have hchord : ∀ δ : ℝ, 0 < δ → p (h + δ) - p h ≤ δ * (Real.tanh (h + δ) * susceptibility K) :=
    fun δ hδ ↦ le_of_tendsto_of_tendsto'
      ((tendsto_pressure (fun _ ↦ K) (h + δ)).sub (tendsto_pressure (fun _ ↦ K) h))
      tendsto_const_nhds fun L ↦ suscLe_aux_box_chord_le hK hs L hh hδ
  have hslope := (exAG_mag_hasDerivAt K hK h hh).tendsto_slope_zero_right
  have hcont : Tendsto (fun δ : ℝ ↦ Real.tanh (h + δ) * susceptibility K) (𝓝[>] 0)
      (𝓝 (Real.tanh h * susceptibility K)) := by
    have ht : Continuous Real.tanh := by
      rw [funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    have h1 : Continuous fun δ : ℝ ↦ Real.tanh (h + δ) * susceptibility K := by fun_prop
    have h2 := h1.tendsto 0
    rw [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hslope hcont ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (0 : ℝ) < δ := hδ
  rw [smul_eq_mul, inv_mul_le_iff₀ hδ0]
  exact hchord δ hδ0

/-- **Lemma B.** If the two-point function is summable, the moment series `χ(K)` of the Lee–Yang
measure is at most the susceptibility `Σ_x ⟨σ_0 σ_x⟩_K`. -/
theorem chi_le_susceptibility (K : ℝ) (hK : 0 ≤ K) (hs : Summable (twoPoint K)) :
    exAP_chiE K ≤ ENNReal.ofReal (susceptibility K) := by
  have h1 := exAP_susceptibility_tendsto K hK
  have h2 : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (Real.tanh h / h * susceptibility K))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 * susceptibility K))) :=
    ENNReal.tendsto_ofReal (exAC_tanh_div_tendsto.mul_const _)
  rw [one_mul] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (suscLe_aux_mag_le hK hs hh0) hh0.le

end Ising3D

end
