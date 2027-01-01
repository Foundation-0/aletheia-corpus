import Ising.Shared.HighField.Operator.Limit
import Ising.Shared.HighField.Operator.Transfer
import Ising.Shared.HighField.Operator.Pressure
import Ising.Shared.HighField.Scalar.Main

/-!
# AOO construction, stage S10: physical identification and the instance of the interface

The physical high-field scalar `hfScalar K` coincides on the anchor disc `|z| < 1/32` with the
scalar `c(u_*)` of the fixed point of the AOO operator: on the real interval by the trace limit,
the sheared-torus comparison and the finite-to-infinite passage, and then on the whole disc by
the identity principle. Hence the AOO maps are an instance of `HfScalarInterface`.

The assembly is carried out here relative to the statements of the stages S6-S9:

* `aooPressure_sub_aooCL_le`: letting `M → ∞` in the sheared-torus comparison (S8) with the
  trace limit (S7), `|Ψ(K, h) - 3K - h - Re c_L(U_{*,L})| ≤ 4K / L` for `L ≥ 3`;
* `hfScalar_eq_aooScalar_real`: letting `L → ∞` with the finite-to-infinite passage (S9) and
  the reality of the finite scalars (S6), `F*_K(x) = c(u_*(x))` for real `0 < x ≤ 1/32`;
* `hfScalar_eq_aooScalar`: both sides are holomorphic on the disc `|z| < 1/32` (S5) and agree
  on the real points `1/64 + 1/(64 (n + 1))`, which accumulate at `1/64`.
-/

open Filter Topology Metric

namespace Ising3D

/-- **Transverse error at fixed `L`** ((9.4) of the source): for `L ≥ 3`, `K ≥ 0` and an
anchor field `h ≥ (log 32) / 2`, `|Ψ(K, h) - 3K - h - Re c_L(U_{*,L})| ≤ 4K / L`. -/
theorem aooPressure_sub_aooCL_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K h : ℝ} (hK : 0 ≤ K)
    (hh : Real.log 32 / 2 ≤ h) :
    |pressure (fun _ ↦ K) h - (3 * K + h + (aooCL L (Real.exp (-2 * K)) (Real.exp (-2 * h))
      (aooUStarL L (Real.exp (-2 * K)) (Real.exp (-2 * h)))).re)| ≤ 4 * K / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h7 := aooTransfer_tendsto_log_trace L (by omega : 2 ≤ L) hK hh
  have hlhs := (tendsto_const_nhds (x := pressure (fun _ ↦ K) h)).sub h7
  have hrhs : Tendsto (fun M : ℕ ↦ 2 * (3 * K / M + 2 * K * (1 / L - 1 / (L * M)))) atTop
      (𝓝 (2 * (0 + 2 * K * (1 / (L : ℝ) - 0)))) := by
    have h1 : Tendsto (fun M : ℕ ↦ 3 * K / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun M : ℕ ↦ 1 / ((L : ℝ) * M)) atTop (𝓝 0) := by
      have h3 := tendsto_const_div_atTop_nhds_zero_nat (1 / (L : ℝ))
      refine h3.congr fun M ↦ ?_
      rw [div_div]
    exact (h1.add ((tendsto_const_nhds.sub h2).const_mul (2 * K))).const_mul 2
  have hle := le_of_tendsto_of_tendsto hlhs.abs hrhs
    ((eventually_ge_atTop 3).mono fun M hM ↦
      abs_pressure_sub_aooTransfer_log_trace_le L M hL hM hK)
  refine hle.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Physical identification at real anchor activities**: for `K ≥ 0` and real
`0 < x ≤ 1/32`, `F*_K(x) = c(u_*(x))` with `w = e^{-2K}`. -/
theorem hfScalar_eq_aooScalar_real {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ 1 / 32) :
    hfScalar K (x : ℂ) =
      aooC (Real.exp (-2 * K)) x (aooUStar (Real.exp (-2 * K)) x) := by
  have hw0 : 0 ≤ Real.exp (-2 * K) := (Real.exp_pos _).le
  have hw1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨h, hexp, hh32⟩ : ∃ h : ℝ, Real.exp (-2 * h) = x ∧ Real.log 32 / 2 ≤ h := by
    refine ⟨-(Real.log x) / 2, ?_, ?_⟩
    · rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring]
      exact Real.exp_log hx0
    · have h1 : Real.log x ≤ Real.log (1 / 32) := Real.log_le_log hx0 hx
      rw [one_div, Real.log_inv] at h1
      linarith
  have hhpos : 0 < h :=
    lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hh32
  have hlimc := aooCL_tendsto hw0 hw1 hx0 hx
  have hlimre := (Complex.continuous_re.tendsto _).comp hlimc
  have hlimim := (Complex.continuous_im.tendsto _).comp hlimc
  -- the scalar is real
  have him : (aooC (Real.exp (-2 * K)) x (aooUStar (Real.exp (-2 * K)) x)).im = 0 := by
    refine tendsto_nhds_unique hlimim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (aooCL_im_eq_zero (L + 1) (by omega) hw0 hw1 hx0.le hx).symm
  -- the pressure identity
  have hre : pressure (fun _ ↦ K) h = 3 * K + h +
      (aooC (Real.exp (-2 * K)) x (aooUStar (Real.exp (-2 * K)) x)).re := by
    have hbound : ∀ᶠ L : ℕ in atTop, |pressure (fun _ ↦ K) h - (3 * K + h +
        (aooCL (L + 1) (Real.exp (-2 * K)) x
          (aooUStarL (L + 1) (Real.exp (-2 * K)) x)).re)| ≤ 4 * K / ((L + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with L hL
      have hb := aooPressure_sub_aooCL_le (L + 1) (by omega) hK hh32
      rwa [hexp] at hb
    have hl : Tendsto (fun L : ℕ ↦ |pressure (fun _ ↦ K) h - (3 * K + h +
        (aooCL (L + 1) (Real.exp (-2 * K)) x
          (aooUStarL (L + 1) (Real.exp (-2 * K)) x)).re)|) atTop
        (𝓝 |pressure (fun _ ↦ K) h - (3 * K + h +
          (aooC (Real.exp (-2 * K)) x (aooUStar (Real.exp (-2 * K)) x)).re)|) :=
      ((tendsto_const_nhds (x := pressure (fun _ ↦ K) h)).sub
        (hlimre.const_add (3 * K + h))).abs
    have hr : Tendsto (fun L : ℕ ↦ 4 * K / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (4 * K)).comp (tendsto_add_atTop_nat 1)
    have h0 := le_of_tendsto_of_tendsto hl hr hbound
    have h1 := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
    linarith
  obtain ⟨hp, hpim⟩ := hfScalar_pressure_eq hK hhpos
  rw [hexp] at hp hpim
  refine Complex.ext ?_ ?_
  · linarith
  · rw [hpim, him]

/-- **[S10] Physical identification on the anchor disc**: for `K ≥ 0` and `|z| < 1/32`,
`F*_K(z) = c(u_*(z))` with `w = e^{-2K}`. -/
theorem hfScalar_eq_aooScalar {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    hfScalar K z = aooC (Real.exp (-2 * K)) z (aooUStar (Real.exp (-2 * K)) z) := by
  have hw0 : 0 ≤ Real.exp (-2 * K) := (Real.exp_pos _).le
  have hw1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hf : AnalyticOnNhd ℂ (hfScalar K) (ball 0 (1 / 32)) :=
    (hfScalar_analyticOnNhd hK).mono (ball_subset_ball (by norm_num))
  have hg : AnalyticOnNhd ℂ
      (fun y ↦ aooC (Real.exp (-2 * K)) y (aooUStar (Real.exp (-2 * K)) y))
      (ball 0 (1 / 32)) :=
    (aooScalar_differentiableOn hw0 hw1).analyticOnNhd isOpen_ball
  have hconn : IsPreconnected (ball (0 : ℂ) (1 / 32)) := (convex_ball 0 _).isPreconnected
  have hmem : (((1 / 64 : ℝ)) : ℂ) ∈ ball (0 : ℂ) (1 / 32) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  -- real points accumulating at `1/64`
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / 64 * (1 / ((n : ℝ) + 1)) := fun n ↦ by positivity
  have hle : ∀ n : ℕ, (1 / 64 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / 64 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have htend : Tendsto (fun n : ℕ ↦ (((1 / 64 + 1 / 64 * (1 / ((n : ℝ) + 1)) : ℝ)) : ℂ)) atTop
      (𝓝[≠] (((1 / 64 : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ (1 / 64 + 1 / 64 * (1 / ((n : ℝ) + 1)) : ℝ)) atTop
          (𝓝 (1 / 64 + 1 / 64 * 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
      rw [mul_zero, add_zero] at h1
      exact (Complex.continuous_ofReal.tendsto _).comp h1
    · intro heq
      have h2 := Complex.ofReal_injective heq
      linarith [hpos n]
  have hfreq : ∃ᶠ y in 𝓝[≠] (((1 / 64 : ℝ)) : ℂ),
      hfScalar K y = aooC (Real.exp (-2 * K)) y (aooUStar (Real.exp (-2 * K)) y) :=
    htend.frequently (Frequently.of_forall fun n ↦
      hfScalar_eq_aooScalar_real hK (by linarith [hpos n]) (by linarith [hle n]))
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconn hmem hfreq (mem_ball_zero_iff.2 hz)

/-- **Target: the faithful AOO instance of the operator interface.** For `K ≥ 0` the AOO
operator `R`, scalar `c` and fixed point `u_*` at `w = e^{-2K}` satisfy `HfScalarInterface`. -/
theorem aoo_interface {K : ℝ} (hK : 0 ≤ K) :
    HfScalarInterface (X := AooX) K (aooR (Real.exp (-2 * K))) (aooC (Real.exp (-2 * K)))
      (aooUStar (Real.exp (-2 * K))) := by
  have hw0 : 0 ≤ Real.exp (-2 * K) := (Real.exp_pos _).le
  have hw1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact ⟨fun z hz u hu ↦ aooR_maps_ball hw0 hw1 hz hu,
    fun z hz u v hu hv ↦ aooR_lipschitz hw0 hw1 hz hu hv,
    fun z hz u v hu hv ↦ aooC_lipschitz hw0 hw1 hz hu hv,
    fun z hz ↦ aooUStar_mem hw0 hw1 hz, fun z hz ↦ aooUStar_fixed hw0 hw1 hz,
    fun z hz ↦ hfScalar_eq_aooScalar hK hz⟩

end Ising3D
