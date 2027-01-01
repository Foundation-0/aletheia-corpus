import Ising.PaperII.Arithmetic.Kernels.Series
import Ising.PaperII.DifferentialAlgebra.Layers.KDT
import Ising.Shared.HighField.Virial.Series
import Ising.PaperII.MagneticField.Correlations.Main

set_option autoImplicit false

/-!
# Paper II, stage P2W: the formal germ of cor:KDT is the germ of the physical kernel

cor:KDT (App. I l.513-519) speaks about the germ at `u = 1` of the kernel
`𝒦(y, u) = u Σ_{n ≥ 1} m_n(y) (1 - u²)^{n-1}` of (eq:regularized-kernel), (eq:Kpressure). Stage
P2Q defines this germ as a formal power series in `v = u - 1`, `p2Q_calK E y₀`; the kernel of the
pressure formula is the library's real function `exAG_kernel K` (`= exAG_kernelB K`), defined for
`0 < u < 1`. This file proves that the formal germ is the Taylor series at `u = 1` of the function.

* `p2W_kern E y u = u Σ_{j ≥ 0} m_{j+1}(y) (1 - u²)^j`, the series of (eq:regularized-kernel) at a
  point `(y, u)` of a normed field;
* `p2W_kern_complex`: for every complex `y₀` the function `u ↦ 𝒦(y₀, u)` is holomorphic at
  `u = 1` with Taylor series `p2Q_calK ℂ y₀`;
* `p2W_kern_real`: the same for real `y₀` over `ℝ`;
* `p2W_kernel_germ`: for every real `K`, `y = e^{-4K}`, the physical kernel agrees with
  `p2W_kern ℝ y` wherever `u² ≠ 1`; it extends analytically to `u = 1`, and the Taylor coefficients
  there of any analytic extension are the coefficients of `p2Q_calK ℝ y`;
* `p2W_calK_map`, `p2W_calK_universal`: the formal germs at different points and over different
  fields are images of the germ with `y` indeterminate;
* `p2W_kern_hasSum`, `p2W_kern_one`: convergence for `0 < u < √2` (`K ≥ 0`); the value `m_1(y)` at
  `u = 1`;
* `p2W_kernel_transcendental`: for transcendental `y` the Taylor series at `u = 1` of the physical
  kernel is differentially transcendental.
-/

open Filter Topology
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- The kernel `𝒦(y, u) = u Σ_{n ≥ 1} m_n(y) (1 - u²)^{n-1}` of (eq:regularized-kernel) at a point
of a normed field, as the value of the series (index `n = j + 1`), `m_n(y) = 2 ξ₀^n B_n(y)`. -/
def p2W_kern (E : Type*) [NormedField E] [Algebra ℚ E] (y u : E) : E :=
  u * ∑' j : ℕ, p2Q_mom E y (j + 1) * (1 - u ^ 2) ^ j

/-- The moments at a complex point grow at most geometrically. -/
theorem p2W_mom_bound (y₀ : ℂ) : ∃ c : ℝ, 0 < c ∧ ∀ n, ‖p2Q_mom ℂ y₀ n‖ ≤ 2 * c ^ n := by
  set ρ : ℝ := 1024 * max 1 ‖y₀‖ ^ 2 with hρ
  set x : ℂ := algebraMap ℚ ℂ (1 / 4) * (1 - y₀) with hx
  have hρ0 : 0 ≤ ρ := by positivity
  refine ⟨‖x‖ * ρ + 1, by positivity, fun n ↦ ?_⟩
  have h1 := (p2Q_kernels_coeff_bound y₀ n).1
  rw [p2Q_calB, PowerSeries.coeff_mk] at h1
  rw [p2Q_mom, norm_mul, norm_mul, norm_pow, Complex.norm_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc ‖x‖ ^ n * ‖Polynomial.aeval y₀ (exAE_B n)‖ ≤ ‖x‖ ^ n * ρ ^ n :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (‖x‖ * ρ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (‖x‖ * ρ + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n

/-- The polynomial `1 - u² = -v(2 + v)` as a power series in `v = u - 1` has the expected
value. -/
theorem p2W_wSer_eval (z : ℂ) : BlockEqSeriesEval (p2Q_wSer ℂ) z (1 - (1 + z) ^ 2) := by
  have h2 : BlockEqSeriesEval (2 : ℂ⟦X⟧) z 2 := by
    have h := blockEq_series_eval_C 2 z
    rwa [map_ofNat] at h
  have h := blockEq_series_eval_neg (blockEq_series_eval_mul (blockEq_series_eval_X z)
    (blockEq_series_eval_add h2 (blockEq_series_eval_X z)))
  have hv : -(z * (2 + z)) = 1 - (1 + z) ^ 2 := by ring
  rwa [hv] at h

/-- For every complex `y₀` and all `z` near `0`, `Σ_n [v^n] p2Q_calK ℂ y₀ · z^n = 𝒦(y₀, 1 + z)`. -/
theorem p2W_kern_hasSum_complex (y₀ : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ PowerSeries.coeff n (p2Q_calK ℂ y₀) * z ^ n)
      (p2W_kern ℂ y₀ (1 + z)) := by
  obtain ⟨c, hc, hb⟩ := p2W_mom_bound y₀
  have hs : Summable fun n ↦ ‖PowerSeries.coeff n (p2Q_wSer ℂ)‖ * (1 : ℝ) ^ n := by
    simpa using (p2W_wSer_eval 1).1
  filter_upwards [blockEq_series_maj_small (p2Q_wSer_constantCoeff ℂ) one_pos hs
    (ε := 1 / (2 * c)) (by positivity)] with z hz
  set T : ℝ := ∑' n, ‖PowerSeries.coeff n (p2Q_wSer ℂ)‖ * ‖z‖ ^ n with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun n ↦ by positivity
  have hcT : c * T ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hz.2.le hc.le
    have h2 : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    rwa [h2] at h1
  have hf : Summable fun k ↦ ‖PowerSeries.coeff k
      (PowerSeries.mk fun j ↦ p2Q_mom ℂ y₀ (j + 1))‖ * T ^ k := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (hcT.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))).mul_left (2 * c))
    rw [PowerSeries.coeff_mk]
    calc ‖p2Q_mom ℂ y₀ (k + 1)‖ * T ^ k ≤ 2 * c ^ (k + 1) * T ^ k :=
          mul_le_mul_of_nonneg_right (hb (k + 1)) (by positivity)
      _ = 2 * c * (c * T) ^ k := by ring
  have h1 := blockEq_series_subst (p2Q_wSer_constantCoeff ℂ) hz.1 hf
  rw [(p2W_wSer_eval z).2.tsum_eq] at h1
  simp only [PowerSeries.coeff_mk] at h1
  exact (blockEq_series_eval_mul
    (blockEq_series_eval_add (blockEq_series_eval_one z) (blockEq_series_eval_X z)) h1).2

/-- **The germ of cor:KDT at a complex point.** For every complex `y₀` the function
`u ↦ 𝒦(y₀, u) = u Σ_{n ≥ 1} m_n(y₀) (1 - u²)^{n-1}` is holomorphic at `u = 1`, its Taylor series
there is `p2Q_calK ℂ y₀`, i.e. `𝒦^{(n)}(y₀, 1)/n! = [v^n] p2Q_calK ℂ y₀` for every `n`. -/
theorem p2W_kern_complex (y₀ : ℂ) :
    AnalyticAt ℂ (p2W_kern ℂ y₀) 1 ∧
      HasFPowerSeriesAt (p2W_kern ℂ y₀)
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (p2Q_calK ℂ y₀)) 1 ∧
      ∀ n, iteratedDeriv n (p2W_kern ℂ y₀) 1 / (n.factorial : ℂ) =
        PowerSeries.coeff n (p2Q_calK ℂ y₀) := by
  have h := (p2W_fps_iff _ _ _).2 (p2W_kern_hasSum_complex y₀)
  exact ⟨h.analyticAt, h, p2W_fps_coeff h⟩

/-- The moments commute with a change of the field. -/
theorem p2W_mom_map {E F : Type*} [CommRing E] [Algebra ℚ E] [CommRing F] [Algebra ℚ F]
    (φ : E →+* F) (y₀ : E) (n : ℕ) : φ (p2Q_mom E y₀ n) = p2Q_mom F (φ y₀) n := by
  have h1 : φ (algebraMap ℚ E (1 / 4)) = algebraMap ℚ F (1 / 4) := by
    rw [← RingHom.comp_apply, Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ F)]
  have h2 : φ (Polynomial.aeval y₀ (exAE_B n)) = Polynomial.aeval (φ y₀) (exAE_B n) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def,
      Subsingleton.elim (φ.comp (algebraMap ℤ E)) (algebraMap ℤ F)]
  rw [p2Q_mom, p2Q_mom, map_mul, map_mul, map_pow, map_mul, map_sub, map_one, map_ofNat, h1, h2]

/-- The formal germ commutes with a change of the field: `φ(p2Q_calK E y₀) = p2Q_calK F (φ y₀)`.
In particular the image in `ℂ⟦v⟧` of the germ at a real point is the germ at that point over
`ℂ`. -/
theorem p2W_calK_map {E F : Type*} [CommRing E] [Algebra ℚ E] [CommRing F] [Algebra ℚ F]
    (φ : E →+* F) (y₀ : E) : PowerSeries.map φ (p2Q_calK E y₀) = p2Q_calK F (φ y₀) := by
  have hw : PowerSeries.map φ (p2Q_wSer E) = p2Q_wSer F := by
    rw [p2Q_wSer, p2Q_wSer, map_neg, map_mul, map_add, map_ofNat, PowerSeries.map_X]
  have hm : PowerSeries.map φ (PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1)) =
      PowerSeries.mk fun j ↦ p2Q_mom F (φ y₀) (j + 1) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, p2W_mom_map]
  have hs : PowerSeries.map φ ((PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1)).subst
      (p2Q_wSer E) : E⟦X⟧) =
      (PowerSeries.map φ (PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1))).subst
        (PowerSeries.map φ (p2Q_wSer E)) :=
    PowerSeries.map_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero' (p2Q_wSer_constantCoeff E)) _
  rw [hm, hw] at hs
  change PowerSeries.map φ ((1 + PowerSeries.X) * (PowerSeries.mk fun j ↦
    p2Q_mom E y₀ (j + 1)).subst (p2Q_wSer E)) = _
  rw [map_mul, hs, map_add, map_one, PowerSeries.map_X]
  rfl

/-- **One germ for all values of `y`.** The germ with `y` indeterminate has polynomial coefficients,
and the germ at any point `y₀` of a commutative `ℚ`-algebra `E` is obtained by evaluating them:
`p2Q_calK E y₀` is the image of `p2Q_calK ℚ[y] y` under `y ↦ y₀`. This covers the germ of cor:KDT
(`E = k((y))`, `y₀ = y`) and the germs at the real and complex points of this file. -/
theorem p2W_calK_universal (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_calK E y₀ = PowerSeries.map (Polynomial.aeval y₀ : Polynomial ℚ →ₐ[ℚ] E).toRingHom
      (p2Q_calK (Polynomial ℚ) Polynomial.X) := by
  have h : (Polynomial.aeval y₀ : Polynomial ℚ →ₐ[ℚ] E).toRingHom Polynomial.X = y₀ :=
    Polynomial.aeval_X y₀
  rw [p2W_calK_map, h]

/-- At real points the complex kernel is the real kernel. -/
theorem p2W_kern_ofReal (y u : ℝ) : p2W_kern ℂ (y : ℂ) (u : ℂ) = (p2W_kern ℝ y u : ℂ) := by
  rw [p2W_kern, p2W_kern, Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have h := p2W_mom_map Complex.ofRealHom y (j + 1)
  simp only [Complex.ofRealHom_eq_coe] at h
  push_cast
  rw [h]

/-- **The germ of cor:KDT at a real point.** For every real `y₀` the real function
`u ↦ 𝒦(y₀, u) = u Σ_{n ≥ 1} m_n(y₀) (1 - u²)^{n-1}` is analytic at `u = 1` with Taylor series
`p2Q_calK ℝ y₀`. -/
theorem p2W_kern_real (y₀ : ℝ) :
    AnalyticAt ℝ (p2W_kern ℝ y₀) 1 ∧
      HasFPowerSeriesAt (p2W_kern ℝ y₀)
        (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n (p2Q_calK ℝ y₀)) 1 ∧
      ∀ n, iteratedDeriv n (p2W_kern ℝ y₀) 1 / (n.factorial : ℝ) =
        PowerSeries.coeff n (p2Q_calK ℝ y₀) := by
  have hT : Tendsto (fun v : ℝ ↦ (v : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have h : HasFPowerSeriesAt (p2W_kern ℝ y₀)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n (p2Q_calK ℝ y₀)) 1 := by
    refine (p2W_fps_iff _ _ _).2 ?_
    filter_upwards [hT.eventually (p2W_kern_hasSum_complex (y₀ : ℂ))] with v hv
    have hm := p2W_calK_map Complex.ofRealHom y₀
    simp only [Complex.ofRealHom_eq_coe] at hm
    rw [← hm, ← Complex.ofReal_one, ← Complex.ofReal_add, p2W_kern_ofReal] at hv
    rw [← Complex.hasSum_ofReal]
    refine hv.congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
    push_cast
    rfl
  exact ⟨h.analyticAt, h, p2W_fps_coeff h⟩

/-- Convergence of the kernel series at the physical couplings: for `K ≥ 0` (`0 < y ≤ 1`,
`y = e^{-4K}`) and `|1 - u²| < 1`, in particular for `0 < u < √2`, the series
`Σ_{n ≥ 1} m_n(y) (1 - u²)^{n-1}` converges absolutely. -/
theorem p2W_kern_hasSum (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu : |1 - u ^ 2| < 1) :
    (Summable fun j : ℕ ↦ |p2Q_mom ℝ (exAE_y K) (j + 1) * (1 - u ^ 2) ^ j|) ∧
      HasSum (fun j : ℕ ↦ u * (p2Q_mom ℝ (exAE_y K) (j + 1) * (1 - u ^ 2) ^ j))
        (p2W_kern ℝ (exAE_y K) u) := by
  have hm : ∀ j : ℕ, p2Q_mom ℝ (exAE_y K) (j + 1) = exAE_M (j + 1) K := fun j ↦ by
    rw [exAG_M_eq K (j + 1) (by omega), p2Q_mom, exAE_d]
    have h1 : (algebraMap ℚ ℝ) (1 / 4) = 1 / 4 := by norm_num
    rw [h1]
    ring
  have hs : Summable fun j : ℕ ↦ |p2Q_mom ℝ (exAE_y K) (j + 1) * (1 - u ^ 2) ^ j| := by
    refine Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _) (fun j ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg _) hu)
    rw [hm, abs_mul, abs_pow, abs_of_nonneg (exAP_M_nonneg K hK (j + 1))]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) j) (exAP_M_le_one K hK (j + 1))
  exact ⟨hs, (hs.of_abs.hasSum).mul_left u⟩

/-- The value at `u = 1` is the first moment `m_1(y)` (`06`, l.414-415). -/
theorem p2W_kern_one (K : ℝ) : p2W_kern ℝ (exAE_y K) 1 = exAE_M 1 K := by
  rw [p2W_kern, one_pow, sub_self, one_mul, tsum_eq_single 0 fun j hj ↦ by
    rw [zero_pow hj, mul_zero], pow_zero, mul_one, exAG_M_eq K 1 le_rfl, p2Q_mom, exAE_d]
  have h1 : (algebraMap ℚ ℝ) (1 / 4) = 1 / 4 := by norm_num
  rw [h1]
  ring

/-- **The formal germ of cor:KDT is the Taylor series at `u = 1` of the physical kernel**
((eq:regularized-kernel), (eq:Kpressure); App. I l.513-519). For every real `K`, with
`y = e^{-4K}` (`0 < y < 1` is `K > 0`, `y = 1` is `K = 0`), let `𝒦(y, u)` be the kernel
`exAG_kernel K u = (2u/(1-u²)) 𝓑((1-u²)ξ₀, y)` in the integral formula (eq:Kpressure) of the
library (`exAP_main_J53`).

1. `𝒦(y, u) = u Σ_{n ≥ 1} m_n(y) (1 - u²)^{n-1}` for every real `u` with `u² ≠ 1`, in particular
   for `0 < u < 1`.
2. The function on the right is analytic at `u = 1`; its Taylor coefficients there are the
   coefficients of the formal germ `p2Q_calK ℝ y` in `v = u - 1`.
3. The same holds for every function `f` analytic at `u = 1` that agrees with the physical kernel
   for `u < 1` close to `1`: the germ is the analytic continuation of `𝒦(y, ·)` from `0 < u < 1`
   to `u = 1`. -/
theorem p2W_kernel_germ (K : ℝ) :
    (∀ u : ℝ, u ^ 2 ≠ 1 → exAG_kernel K u = p2W_kern ℝ (exAE_y K) u) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, exAG_kernel K u = p2W_kern ℝ (exAE_y K) u) ∧
    (AnalyticAt ℝ (p2W_kern ℝ (exAE_y K)) 1 ∧
      ∀ n, iteratedDeriv n (p2W_kern ℝ (exAE_y K)) 1 / (n.factorial : ℝ) =
        PowerSeries.coeff n (p2Q_calK ℝ (exAE_y K))) ∧
    ∀ f : ℝ → ℝ, AnalyticAt ℝ f 1 → (∀ᶠ u in 𝓝[<] (1 : ℝ), f u = exAG_kernel K u) →
      f =ᶠ[𝓝 1] p2W_kern ℝ (exAE_y K) ∧
      ∀ n, iteratedDeriv n f 1 / (n.factorial : ℝ) =
        PowerSeries.coeff n (p2Q_calK ℝ (exAE_y K)) := by
  have h1 : ∀ u : ℝ, u ^ 2 ≠ 1 → exAG_kernel K u = p2W_kern ℝ (exAE_y K) u := fun u hu ↦ by
    rw [exAG_kernel_eq, p2Q_kernel_library K u hu, p2W_kern]
  have h2 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, exAG_kernel K u = p2W_kern ℝ (exAE_y K) u := fun u hu ↦
    h1 u (by nlinarith [hu.1, hu.2])
  obtain ⟨h3, -, h4⟩ := p2W_kern_real (exAE_y K)
  refine ⟨h1, h2, ⟨h3, h4⟩, fun f hf hfe ↦ ?_⟩
  have h5 : ∀ᶠ u in 𝓝[<] (1 : ℝ), f u = p2W_kern ℝ (exAE_y K) u := by
    have h6 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    filter_upwards [hfe, h6] with u h7 h8
    rw [h7, h2 u h8]
  have h6 : f =ᶠ[𝓝 1] p2W_kern ℝ (exAE_y K) :=
    (hf.frequently_eq_iff_eventually_eq h3).1
      (h5.frequently.filter_mono (nhdsWithin_mono _ fun u hu ↦ ne_of_lt hu))
  refine ⟨h6, fun n ↦ ?_⟩
  rw [h6.iteratedDeriv_eq n, h4]

/-- **The physical kernel is differentially transcendental at transcendental `y`.** If
`y = e^{-4K}` is transcendental over `ℚ`, the Taylor series at `u = 1` of any analytic extension
`f` of the physical kernel `u ↦ 𝒦(y, u)` from `u < 1` satisfies no algebraic differential equation
over `ℝ(u)` (cor:KDT at a point, with the germ identified by `p2W_kernel_germ`). -/
theorem p2W_kernel_transcendental (K : ℝ) (hy : Transcendental ℚ (exAE_y K)) (f : ℝ → ℝ)
    (hf : AnalyticAt ℝ f 1) (hfe : ∀ᶠ u in 𝓝[<] (1 : ℝ), f u = exAG_kernel K u) :
    ¬ p2Q_DAlg (PowerSeries.mk fun n ↦ iteratedDeriv n f 1 / (n.factorial : ℝ)) ∧
      ¬ p2Q_DAlgField (PowerSeries.mk fun n ↦ iteratedDeriv n f 1 / (n.factorial : ℝ)) := by
  have h : (PowerSeries.mk fun n ↦ iteratedDeriv n f 1 / (n.factorial : ℝ)) =
      p2Q_calK ℝ (exAE_y K) := by
    ext n
    rw [PowerSeries.coeff_mk, ((p2W_kernel_germ K).2.2.2 f hf hfe).2 n]
  rw [h]
  exact p2Q_calK_transcendental hy

end

end Ising3D
