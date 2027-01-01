import Ising.Shared.Pressure.Coercivity.Anisotropic
import Ising.Shared.Pressure.Coercivity.Endpoint

/-!
# Curvature floors of the pressure (claim SCALAR-COMPACT-COERCIVITY-v2): main file

Final file of the module `coerc_`. On every finite region `Λ ⊆ ℤ³` with free boundary and
coupling `K ≥ 0`, the energy `E = Σ_{bonds} σ_x σ_y` satisfies `Var(E) ≥ |bonds Λ| sech²(6K)`
and `Var(E) ≥ (12 / sinh 12K) ⟨E⟩` (`CoercFinite.lean`); hence finite-volume convexity and, in
the thermodynamic limit, convexity of `ψ - (1/12) log cosh 6K` and of `z ↦ ψ(K(z))`
(`CoercConvex.lean`); the anisotropic forms SC-C3 are in `CoercFinite.lean` and
`CoercAniso.lean`. This file proves the statements about the right derivative of `ψ`:

* `coerc_hasRightDeriv`: `ψ'_+(a)` exists for `a ≥ 0`, and `ψ'_+(0) = 0`;
* `coerc_lower_bound`: `ψ(K) ≥ log 2 + (1/12) log cosh 6K`;
* `coerc_slopes`: `ψ'_+(a) ≥ (1/2) tanh 6a`, and the Bregman gap of `ψ` dominates that of `g`;
* `coerc_increment`: `ψ(b) - ψ(a) ≥ ψ'_+(a) / (6 tanh 6a) · (log cosh 6b - log cosh 6a)`;
* `coerc_ratio`: `ψ'_+(K) / tanh 6K` is nondecreasing on `(0, ∞)` with limit `1/2` at `0⁺`;
* `coerc_curvature_coupling`: the coupling part of CURVATURE-LOWER-BOUNDS-v1 (Hessian floor
  `e^{-28 Σ K} / 32` along segments), a corollary of `coerc_aniso_convex`.

The limit `1/2` uses the upper bound `ψ(K) - log 2 ≤ (3/2) K² + O(K⁴)` of
`CoercEndpoint.lean` (from the high-temperature series of the library).

Layout of the module: `CoercDefs` (definitions, Gibbs-expectation algebra), `CoercCalculus`
(log-sum-exp calculus, the conditional variance inequality), `CoercBipartite` (sublattices,
fields, GKS), `CoercFinite` (finite-volume bounds), `CoercConvex` (convexity, thermodynamic
limit), `CoercAniso` (anisotropic segments), `CoercEndpoint` (behaviour near `K = 0`, right
derivatives), `CoercMain`.
-/

open Filter Topology

namespace Ising3D

/-- The right derivative of `ψ - g`. -/
theorem coerc_F_hasDerivWithinAt {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun K ↦ isoPressure K - coerc_g K)
      (coerc_rderiv a - Real.tanh (6 * a) / 2) (Set.Ioi a) a :=
  (coerc_hasDerivWithinAt_rderiv ha).sub (coerc_hasDerivAt_g a).hasDerivWithinAt

/-- The right derivative of the pressure exists at every `a ≥ 0`, and it is `0` at `a = 0`. -/
theorem coerc_hasRightDeriv {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt isoPressure (coerc_rderiv a) (Set.Ioi a) a ∧ coerc_rderiv 0 = 0 :=
  ⟨coerc_hasDerivWithinAt_rderiv ha, coerc_rderiv_zero⟩

/-- **SC-C2, lower bound.** `ψ(K) ≥ log 2 + (1/12) log cosh 6K` for every `K ≥ 0`. -/
theorem coerc_lower_bound {K : ℝ} (hK : 0 ≤ K) :
    Real.log 2 + coerc_g K ≤ isoPressure K := by
  rcases hK.eq_or_lt with h | h
  · subst h
    rw [coerc_g_zero, isoPressure_zero, add_zero]
  · have hs := coerc_convex_sub.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hK) h (coerc_F_hasDerivWithinAt le_rfl)
    have e : slope (fun K ↦ isoPressure K - coerc_g K) 0 K =
        (isoPressure K - coerc_g K - Real.log 2) / K := by
      rw [slope_def_field, isoPressure_zero, coerc_g_zero, sub_zero, sub_zero]
    rw [e, coerc_rderiv_zero] at hs
    have h0 : (0 : ℝ) ≤ (isoPressure K - coerc_g K - Real.log 2) / K := by
      simpa using hs
    have h1 := mul_nonneg h0 h.le
    rw [div_mul_cancel₀ _ h.ne'] at h1
    linarith

/-- **SC-C2, slopes.** `ψ'_+(a) ≥ (1/2) tanh 6a`, and the Bregman gap of `ψ` dominates that of
`g`: `ψ(b) - ψ(a) - ψ'_+(a)(b - a) ≥ g(b) - g(a) - g'(a)(b - a)` for `0 ≤ a < b`. -/
theorem coerc_slopes {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.tanh (6 * a) / 2 ≤ coerc_rderiv a ∧
      coerc_g b - coerc_g a - Real.tanh (6 * a) / 2 * (b - a) ≤
        isoPressure b - isoPressure a - coerc_rderiv a * (b - a) := by
  have hF := coerc_F_hasDerivWithinAt ha
  have hs := coerc_convex_sub.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_Ici.2 ha)
    (Set.mem_Ici.2 (ha.trans hab.le)) hab hF
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hab)] at hs
  refine ⟨?_, by linarith⟩
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    rw [coerc_rderiv_zero]
    simp
  · have hlim := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 hF
    have hle : (isoPressure a - coerc_g a - Real.log 2) / a ≤
        coerc_rderiv a - Real.tanh (6 * a) / 2 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : a < x := hx
      have h3 := coerc_convex_sub.slope_mono_adjacent (Set.mem_Ici.2 le_rfl)
        (Set.mem_Ici.2 (h0.le.trans hx'.le)) h0 hx'
      rw [slope_def_field]
      convert h3 using 1
      simp only [isoPressure_zero, coerc_g_zero, sub_zero]
    have hlb := coerc_lower_bound h0.le
    have hnn : 0 ≤ (isoPressure a - coerc_g a - Real.log 2) / a :=
      div_nonneg (by linarith) h0.le
    linarith

/-- **SC-C4, increments.** For `0 < a < b`,
`ψ(b) - ψ(a) ≥ ψ'_+(a) / (6 tanh 6a) · (log cosh 6b - log cosh 6a)`. -/
theorem coerc_increment {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    coerc_rderiv a / (6 * Real.tanh (6 * a)) *
        (Real.log (Real.cosh (6 * b)) - Real.log (Real.cosh (6 * a))) ≤
      isoPressure b - isoPressure a := by
  have hz : 0 < coerc_z b - coerc_z a := sub_pos.2 (coerc_z_lt ha.le hab)
  have hle : coerc_rderiv a / (6 * Real.tanh (6 * a)) ≤
      (isoPressure b - isoPressure a) / (coerc_z b - coerc_z a) := by
    refine le_of_tendsto (coerc_zslope_tendsto ha) ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    have hzx : 0 < coerc_z x - coerc_z a := sub_pos.2 (coerc_z_lt ha.le hx.1)
    rw [div_le_div_iff₀ hzx hz]
    exact coerc_zslope_left ha.le hx.1 hx.2
  rw [le_div_iff₀ hz] at hle
  exact hle

/-- The ratio `ψ'_+(K) / tanh 6K` is at least `1/2` for `K > 0`. -/
theorem coerc_half_le_ratio {K : ℝ} (hK : 0 < K) :
    1 / 2 ≤ coerc_rderiv K / Real.tanh (6 * K) := by
  have h := (coerc_slopes hK.le (lt_add_one K)).1
  rw [le_div_iff₀ (coerc_tanh_six_pos hK)]
  linarith

/-- For `0 < x < K`, `ψ'_+(x) / tanh 6x ≤ 6 (ψ(K) - log 2) / (z(K) - z(x))`. -/
theorem coerc_ratio_le {x K : ℝ} (hx : 0 < x) (hxK : x < K) :
    coerc_rderiv x / Real.tanh (6 * x) ≤
      6 * (isoPressure K - Real.log 2) / (coerc_z K - coerc_z x) := by
  have hzx : 0 < coerc_z K - coerc_z x := sub_pos.2 (coerc_z_lt hx.le hxK)
  have hinc : coerc_rderiv x / (6 * Real.tanh (6 * x)) * (coerc_z K - coerc_z x) ≤
      isoPressure K - isoPressure x := coerc_increment hx hxK
  have hpx := coerc_log_two_le_isoPressure hx.le
  rw [le_div_iff₀ hzx]
  have e : coerc_rderiv x / Real.tanh (6 * x) * (coerc_z K - coerc_z x) =
      6 * (coerc_rderiv x / (6 * Real.tanh (6 * x)) * (coerc_z K - coerc_z x)) := by ring
  rw [e]
  linarith

/-- For every `c > 1/2` there is `K > 0` with `6 (ψ(K) - log 2) < c · log cosh 6K`. -/
theorem coerc_exists_small {c : ℝ} (hc : 1 / 2 < c) :
    ∃ K : ℝ, 0 < K ∧ 6 * (isoPressure K - Real.log 2) < c * coerc_z K := by
  have hc' : 9 < 18 * c := by linarith
  have hpoly : Tendsto (fun K : ℝ ↦ (9 + 6 * (192 * 2700 ^ 2) * K ^ 2) * (1 + 18 * K ^ 2))
      (𝓝[>] 0) (𝓝 9) := by
    have hcont : Continuous
        (fun K : ℝ ↦ (9 + 6 * (192 * 2700 ^ 2) * K ^ 2) * (1 + 18 * K ^ 2)) := by fun_prop
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hev := hpoly.eventually (gt_mem_nhds hc')
  obtain ⟨K, hK1, hK2⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100))).exists
  refine ⟨K, hK2.1, ?_⟩
  have hup := coerc_isoPressure_upper hK2.1.le hK2.2.le
  have hK2' : 0 < K ^ 2 := by have := hK2.1; positivity
  have hD : 0 < 1 + 18 * K ^ 2 := by positivity
  have hzK : 18 * K ^ 2 / (1 + 18 * K ^ 2) ≤ coerc_z K := by
    have h := coerc_log_cosh_ge (6 * K)
    have e : (6 * K) ^ 2 / 2 / (1 + (6 * K) ^ 2 / 2) = 18 * K ^ 2 / (1 + 18 * K ^ 2) := by
      ring
    rw [e] at h
    exact h
  have hc0 : 0 < c := by linarith
  have h3 : K ^ 2 * (9 + 6 * (192 * 2700 ^ 2) * K ^ 2) <
      c * (18 * K ^ 2 / (1 + 18 * K ^ 2)) := by
    rw [mul_div_assoc', lt_div_iff₀ hD]
    nlinarith [mul_lt_mul_of_pos_left hK1 hK2']
  nlinarith [mul_le_mul_of_nonneg_left hzK hc0.le]

/-- **SC-C4, ratio form.** `K ↦ ψ'_+(K)/tanh 6K` is nondecreasing on `(0, ∞)` and tends to
`1/2` as `K → 0⁺`. -/
theorem coerc_ratio :
    MonotoneOn (fun K ↦ coerc_rderiv K / Real.tanh (6 * K)) (Set.Ioi 0) ∧
      Tendsto (fun K ↦ coerc_rderiv K / Real.tanh (6 * K)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have e : ∀ K : ℝ, coerc_rderiv K / (6 * Real.tanh (6 * K)) =
      coerc_rderiv K / Real.tanh (6 * K) / 6 := fun K ↦ by ring
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    rcases hab.eq_or_lt with h | h
    · rw [h]
    · have hz : 0 < coerc_z b - coerc_z a := sub_pos.2 (coerc_z_lt ha'.le h)
      have h1 : coerc_rderiv a / (6 * Real.tanh (6 * a)) ≤
          (isoPressure b - isoPressure a) / (coerc_z b - coerc_z a) := by
        rw [le_div_iff₀ hz]
        exact coerc_increment ha' h
      have h2 : (isoPressure b - isoPressure a) / (coerc_z b - coerc_z a) ≤
          coerc_rderiv b / (6 * Real.tanh (6 * b)) := by
        refine ge_of_tendsto (coerc_zslope_tendsto hb') ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : b < w := hw
        have hzw : 0 < coerc_z w - coerc_z b := sub_pos.2 (coerc_z_lt hb'.le hw')
        rw [div_le_div_iff₀ hz hzw]
        exact coerc_isoPressure_slopes ha'.le h hw'
      have h12 := h1.trans h2
      rw [e, e] at h12
      show coerc_rderiv a / Real.tanh (6 * a) ≤ coerc_rderiv b / Real.tanh (6 * b)
      linarith
  · refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_of_lt_of_le hc (coerc_half_le_ratio hx)
    · obtain ⟨K, hK0, hKc⟩ := coerc_exists_small hc
      have hzK : 0 < coerc_z K := by
        have h := coerc_z_lt le_rfl hK0
        rwa [coerc_z_zero] at h
      have hz0 : coerc_z K - coerc_z 0 ≠ 0 := by
        rw [coerc_z_zero, sub_zero]
        exact hzK.ne'
      have hcont : Tendsto (fun x ↦ 6 * (isoPressure K - Real.log 2) / (coerc_z K - coerc_z x))
          (𝓝 0) (𝓝 (6 * (isoPressure K - Real.log 2) / (coerc_z K - coerc_z 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.sub (coerc_hasDerivAt_z 0).continuousAt.tendsto) hz0
      have hlt : 6 * (isoPressure K - Real.log 2) / (coerc_z K - coerc_z 0) < c := by
        rw [coerc_z_zero, sub_zero, div_lt_iff₀ hzK]
        linarith
      have hev := (hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
        (gt_mem_nhds hlt)
      filter_upwards [hev, Ioo_mem_nhdsGT hK0] with x hx1 hx2
      exact lt_of_le_of_lt (coerc_ratio_le hx2.1 hx2.2) hx1

/-! ### The coupling part of CURVATURE-LOWER-BOUNDS-v1 -/

/-- `sech⁴(2M) ≥ e^{-28 M} / 32` for `M ≥ 0` (since `cosh(2M) ≤ e^{2M}`). -/
theorem coerc_exp_le_inv_cosh_pow {M : ℝ} (hM : 0 ≤ M) :
    Real.exp (-(28 * M)) / 32 ≤ 1 / Real.cosh (2 * M) ^ 4 := by
  have hc : Real.cosh (2 * M) ≤ Real.exp (2 * M) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(2 * M)) ≤ Real.exp (2 * M) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hc4 : Real.cosh (2 * M) ^ 4 ≤ Real.exp (2 * M) ^ 4 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hc 4
  have he : Real.exp (2 * M) ^ 4 = Real.exp (8 * M) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h1 : 1 / Real.exp (8 * M) ≤ 1 / Real.cosh (2 * M) ^ 4 :=
    one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 4) (he ▸ hc4)
  have h2 : Real.exp (-(28 * M)) ≤ 1 / Real.exp (8 * M) := by
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : 0 ≤ Real.exp (-(28 * M)) := (Real.exp_pos _).le
  linarith

/-- **CURVATURE-LOWER-BOUNDS-v1, coupling part (segment form).** If `K₀ + t v` stays in the
closed orthant with coupling sum at most `M` for `t ∈ [0, T]`, then
`t ↦ Ψ(K₀ + t v, 0) - (e^{-28 M} / 32) |v|² t² / 2` is convex on `[0, T]`: the coupling Hessian
of the pressure is at least `e^{-28 Σ K} / 32` along segments. It is weaker than
`coerc_aniso_convex`, since `sech⁴(2M) ≥ e^{-28 M} / 32`. -/
theorem coerc_curvature_coupling (K₀ v : Fin 3 → ℝ) {T M : ℝ} (hM : 0 ≤ M)
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, 0 ≤ K₀ d + t * v d)
    (hsum : ∀ t ∈ Set.Icc 0 T, ∑ d, (K₀ d + t * v d) ≤ M) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦
      pressure (fun d ↦ K₀ d + t * v d) 0 -
        Real.exp (-(28 * M)) / 32 * (∑ d, v d ^ 2) * t ^ 2 / 2 := by
  have h1 := coerc_aniso_convex K₀ v hseg hsum
  have hV : 0 ≤ ∑ d, v d ^ 2 := Finset.sum_nonneg fun d _ ↦ sq_nonneg _
  have hcoef : 0 ≤ ((∑ d, v d ^ 2) / Real.cosh (2 * M) ^ 4 -
      Real.exp (-(28 * M)) / 32 * (∑ d, v d ^ 2)) / 2 := by
    have h := mul_le_mul_of_nonneg_left (coerc_exp_le_inv_cosh_pow hM) hV
    rw [mul_one_div] at h
    linarith
  have hq : ConvexOn ℝ (Set.Icc 0 T) fun t : ℝ ↦
      (((∑ d, v d ^ 2) / Real.cosh (2 * M) ^ 4 -
        Real.exp (-(28 * M)) / 32 * (∑ d, v d ^ 2)) / 2) • t ^ 2 :=
    ((even_two.convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _) (convex_Icc 0 T)).smul hcoef
  refine (h1.add hq).congr fun t _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul]
  ring

end Ising3D
