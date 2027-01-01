import Ising.Shared.HighField.Scalar.Main
import Ising.PaperII.MagneticField.Overview.Main
import Ising.PaperII.ClosedForms.Moments.Definitions
import Ising.PaperII.Pressure.Uniqueness.Rows
import Ising.PaperII.Pressure.Uniqueness.Coefficients

/-!
# Paper II, stage P2D: the analytic germ `f_y`, the identity theorem, exact representations

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`, l.110-198): Theorem `thm:pressure-uniqueness` and its proof.

The paper's variables: for `0 < y ≤ 1`, `K = -¼ log y` (`p2D_K`), `ψ_{3D}(y, h)` is the pressure
of the library at the coupling `K` (`p2D_psi`), and `f_y` is the library's physical high-field
scalar `hfScalar K` (`p2D_f`); `t = e^{-2h}`.

* `p2D_physical_germ`: (eq:physical-germ), holomorphy on the disk and `f_y(0) = 0` (restated
  from `HfScalarMain.hfScalar_G1_physical`);
* `p2D_taylor_f`: the Taylor series of `f_y` at `0` is the series (eq:newton), `p2D_fser y`;
* `p2D_identity`: the identity theorem (l.156-157): a holomorphic function on the disk that
  agrees with `f_y` on a set accumulating in the disk, as a germ at zero, or on an open interval
  of positive fields, is `f_y`;
* `p2D_field_of_eqOn`, `p2D_taylor_determines`, `p2D_pressure_from_series`: the Taylor series at
  zero determines the pressure at every real field, `h = 0` included (spin reversal and
  (eq:unique-endpoint));
* `p2D_IsRep y F`: `F` is an exact representation of the normalized pressure near infinite
  field; `p2D_isRep_iff`, `p2D_rep_taylor`: it has the germ, and the Taylor series, of `f_y`;
* `p2D_universal_rows_rep`: (eq:universal-rows) for every exact representation;
* `p2D_local_inverse_exists`, `p2D_universal_rows_analytic`: the same with an analytic local
  inverse `t_y(ξ)` and the analytic function `log(1 + t_y(ξ)) - F(t_y(ξ))`;
* `p2D_rows_determined`, `p2D_array_determined`: the normalized pressures for `y` in an infinite
  subset of `(0, 1)` determine every `B_n` and every integer `a_{n,k}`;
* `p2D_interpolation`, `p2D_interpolation_rep`, `p2D_B_at_one`: `2n + 1` values of `y`
  interpolate `B_n`; the value `B_n(1)`;
* `p2D_array_gives_pressure`: conversely the array gives the pressure for `0 < y ≤ 1` and every
  real field.
-/

open Filter Topology Metric
open scoped Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The coupling `K = -¼ log y` of section 6.3 (l.115). For `0 < y ≤ 1` it is the `K ≥ 0` with
`e^{-4K} = y` (`p2D_K_spec`). -/
def p2D_K (y : ℝ) : ℝ := -Real.log y / 4

/-- The pressure `ψ_{3D}(y, h)` in the paper's variables: the pressure of the library at the
isotropic coupling `K = -¼ log y` in the field `h`. -/
def p2D_psi (y h : ℝ) : ℝ := pressure (fun _ ↦ p2D_K y) h

/-- The normalized pressure `f_y` on the Lee–Yang disk: the physical high-field scalar
`hfScalar K` of the library at `K = -¼ log y`. -/
def p2D_f (y : ℝ) : ℂ → ℂ := hfScalar (p2D_K y)

/-- The Taylor series at `0` of a function `F : ℂ → ℂ`, as a formal power series:
`Σ_m (F^{(m)}(0)/m!) t^m`. -/
def p2D_taylor (F : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ iteratedDeriv m F 0 / (m.factorial : ℂ)

/-- **An exact representation of the normalized pressure at `y`** (Theorem
`thm:pressure-uniqueness`, "every exact representation of this pressure"): a function `F` of
`t = e^{-2h}`, analytic at `t = 0`, with `F(e^{-2h}) = ψ_{3D}(y, h) - 3K - h` for arbitrarily
large fields `h`. (Agreement for all large `h`, near `t = 0`, or on an interval of positive
fields for a function holomorphic on the disk, all imply this: `p2D_isRep_iff`,
`p2D_identity`.) -/
def p2D_IsRep (y : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ᶠ h : ℝ in atTop,
    F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ)

/-- For `0 < y ≤ 1`: `K = -¼ log y ≥ 0`, `e^{-4K} = y`, and `K > 0` when `y < 1`. -/
theorem p2D_K_spec {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 ≤ p2D_K y ∧ exAE_y (p2D_K y) = y ∧ (y < 1 → 0 < p2D_K y) := by
  have hlog : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  refine ⟨by unfold p2D_K; linarith, ?_, fun h ↦ ?_⟩
  · unfold exAE_y p2D_K
    rw [show -4 * (-Real.log y / 4) = Real.log y by ring, Real.exp_log hy0]
  · have := Real.log_neg hy0 h
    unfold p2D_K
    linarith

/-- `K = -¼ log y` inverts `y = e^{-4K}`. -/
theorem p2D_K_exAE_y (K : ℝ) : p2D_K (exAE_y K) = K := by
  unfold p2D_K exAE_y
  rw [Real.log_exp]
  ring

/-- **Theorem `thm:pressure-uniqueness`, first sentence** ((eq:physical-germ), l.121-125), in
the paper's variables. For `0 < y ≤ 1` the normalized pressure `f_y` is holomorphic on the open
unit disk, `f_y(0) = 0`, and `f_y(e^{-2h}) = ψ_{3D}(y, h) - 3K - h` for every `h > 0`.
(`HfScalarMain.hfScalar_G1_physical`.) -/
theorem p2D_physical_germ {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    AnalyticOnNhd ℂ (p2D_f y) (ball 0 1) ∧ p2D_f y 0 = 0 ∧
      ∀ h : ℝ, 0 < h →
        p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ) := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  exact ⟨hfScalar_analyticOnNhd hK, hfScalar_zero hK, fun h hh ↦ hfScalar_exp hK hh⟩

/-- For `0 < y ≤ 1` the coefficients of the series (eq:newton) are the Mayer coefficients of
the library at `K = -¼ log y`: `-G_m(y)/m = b_m(K)`. -/
theorem p2D_fser_coeff_mayer {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (m : ℕ) :
    coeff m (p2D_fser y) = mayerCoeff m (p2D_K y) := by
  obtain ⟨hK, hyK, -⟩ := p2D_K_spec hy0 hy1
  rw [(p2D_fser_coeff y m).1]
  have h := exAE_q_eval m (p2D_K y)
  have hy : Real.exp (-4 * p2D_K y) = y := hyK
  rw [hy] at h
  rw [h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(mayerCoeff_spec _ hK).2.1]
  · have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- **The Taylor series of `f_y` at zero is the series (eq:newton)**: for `0 < y ≤ 1`,
`f_y^{(m)}(0)/m! = -G_m(y)/m` for every `m`. -/
theorem p2D_taylor_f {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    p2D_taylor (p2D_f y) = (p2D_fser y).map Complex.ofRealHom := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  ext m
  rw [coeff_map, p2D_fser_coeff_mayer hy0 hy1 m]
  unfold p2D_taylor p2D_f
  rw [coeff_mk, p2D_hfScalar_taylor hK m]
  rfl

/-- **The identity theorem for the normalized pressure** (section 6.3, l.156-157: "uniqueness on
`𝔻` from the germ at zero, or even from agreement on an open interval of positive fields").
Let `0 < y ≤ 1` and let `F` be holomorphic on the open unit disk. Then `F = f_y` on the disk in
each of the following cases: (i) `F = f_y` on a set accumulating at a point of the disk;
(ii) `F` and `f_y` have the same germ at zero; (iii) `F` and `f_y` have the same Taylor series
at zero; (iv) `F(e^{-2h}) = ψ_{3D}(y, h) - 3K - h` on an open interval of positive fields. -/
theorem p2D_identity {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) :
    (∀ z₀ : ℂ, ‖z₀‖ < 1 → (∃ᶠ z in 𝓝[≠] z₀, F z = p2D_f y z) →
      Set.EqOn F (p2D_f y) (ball 0 1)) ∧
    (F =ᶠ[𝓝 0] p2D_f y → Set.EqOn F (p2D_f y) (ball 0 1)) ∧
    (p2D_taylor F = (p2D_fser y).map Complex.ofRealHom → Set.EqOn F (p2D_f y) (ball 0 1)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      (∀ h : ℝ, a < h → h < b →
        F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ)) →
      Set.EqOn F (p2D_f y) (ball 0 1) := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hfa : AnalyticOnNhd ℂ (p2D_f y) (ball 0 1) := hfScalar_analyticOnNhd hK
  have hpc : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have h1 : ∀ z₀ : ℂ, ‖z₀‖ < 1 → (∃ᶠ z in 𝓝[≠] z₀, F z = p2D_f y z) →
      Set.EqOn F (p2D_f y) (ball 0 1) := fun z₀ hz₀ hfr ↦
    hFa.eqOn_of_preconnected_of_frequently_eq hfa hpc (mem_ball_zero_iff.2 hz₀) hfr
  have h2 : F =ᶠ[𝓝 0] p2D_f y → Set.EqOn F (p2D_f y) (ball 0 1) := fun h ↦
    hFa.eqOn_of_preconnected_of_eventuallyEq hfa hpc (mem_ball_self one_pos) h
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hT z hz
    have hz' := mem_ball_zero_iff.1 hz
    have hsF := p2D_hasSum_taylor hF hz'
    have hsf : HasSum (fun m : ℕ ↦ iteratedDeriv m (p2D_f y) 0 / (m.factorial : ℂ) * z ^ m)
        (p2D_f y z) := p2D_hasSum_taylor (hfScalar_differentiableOn hK) hz'
    have hco : ∀ m : ℕ, iteratedDeriv m F 0 / (m.factorial : ℂ) =
        iteratedDeriv m (p2D_f y) 0 / (m.factorial : ℂ) := by
      intro m
      have h := congrArg (coeff m) (hT.trans (p2D_taylor_f hy0 hy1).symm)
      unfold p2D_taylor at h
      rwa [coeff_mk, coeff_mk] at h
    simp only [hco] at hsF
    exact hsF.unique hsf
  · intro a b ha hab hfield
    have hc0 : 0 < (a + b) / 2 := by linarith
    refine h1 ((Real.exp (-2 * ((a + b) / 2)) : ℝ) : ℂ) ?_ ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_lt_one_iff]
      linarith
    · have hφc : Continuous fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ) := by fun_prop
      have hφinj : ∀ h : ℝ, h ≠ (a + b) / 2 → ((Real.exp (-2 * h) : ℝ) : ℂ) ≠
          ((Real.exp (-2 * ((a + b) / 2)) : ℝ) : ℂ) := by
        intro h hne heq
        have := Real.exp_injective (Complex.ofReal_injective heq)
        apply hne
        linarith
      have htend : Tendsto (fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ)) (𝓝[≠] ((a + b) / 2))
          (𝓝[≠] ((Real.exp (-2 * ((a + b) / 2)) : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hφc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun h hh ↦ hφinj h hh)
      refine htend.frequently ?_
      have hev : ∀ᶠ h in 𝓝[≠] ((a + b) / 2), F ((Real.exp (-2 * h) : ℝ) : ℂ) =
          p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) := by
        have hI : Set.Ioo a b ∈ 𝓝[≠] ((a + b) / 2) :=
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hI] with h hh
        rw [hfield h hh.1 hh.2]
        exact (hfScalar_exp hK (by linarith [hh.1])).symm
      exact hev.frequently

/-- Spin reversal in the paper's variables: `ψ_{3D}(y, |h|) = ψ_{3D}(y, h)`. -/
theorem p2D_psi_abs (y h : ℝ) : p2D_psi y |h| = p2D_psi y h := by
  unfold p2D_psi
  rcases abs_choice h with h1 | h1
  · rw [h1]
  · rw [h1, pressure_neg_field]

/-- **The pressure at every real field** (section 6.3, l.126-127 and l.158-163: "spin reversal
gives the negative fields", (eq:unique-endpoint)). If `F = f_y` on the open unit disk,
`0 < y ≤ 1`, then `ψ_{3D}(y, h) = 3K + |h| + F(e^{-2|h|})` for every real `h ≠ 0`, and
`ψ_{3D}(y, 0) = 3K + F(1⁻)`, the limit being taken along the real axis. -/
theorem p2D_field_of_eqOn {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ}
    (hF : Set.EqOn F (p2D_f y) (ball 0 1)) :
    (∀ h : ℝ, h ≠ 0 →
      F ((Real.exp (-2 * |h|) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - |h| : ℝ) : ℂ)) ∧
    Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((p2D_psi y 0 - 3 * p2D_K y : ℝ) : ℂ)) := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  refine ⟨fun h hh ↦ ?_, (hfScalar_radial_of_eqOn hK hF).1⟩
  have habs : 0 < |h| := abs_pos.mpr hh
  have hmem : ((Real.exp (-2 * |h|) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_lt_one_iff]
    linarith
  rw [hF hmem, ← p2D_psi_abs y h]
  exact hfScalar_exp hK habs

/-- **"Its Taylor series at zero determines the pressure at every real field, including
`h = 0`"** (Theorem `thm:pressure-uniqueness`, l.126-127). For `0 < y ≤ 1`: every function `F`
holomorphic on the open unit disk whose Taylor series at zero is the series (eq:newton) of
`f_y` gives the pressure at every real field: `ψ_{3D}(y, h) = 3K + |h| + F(e^{-2|h|})` for
`h ≠ 0` and `ψ_{3D}(y, 0) = 3K + F(1⁻)`. -/
theorem p2D_taylor_determines {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hT : p2D_taylor F = (p2D_fser y).map Complex.ofRealHom) :
    (∀ h : ℝ, h ≠ 0 →
      F ((Real.exp (-2 * |h|) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - |h| : ℝ) : ℂ)) ∧
    Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((p2D_psi y 0 - 3 * p2D_K y : ℝ) : ℂ)) :=
  p2D_field_of_eqOn hy0 hy1 ((p2D_identity hy0 hy1 hF).2.2.1 hT)

/-- **The pressure from the Taylor coefficients** (the same sentence, as a formula in the
coefficients `[t^m] f_y = -G_m(y)/m` alone). For `0 < y ≤ 1`:
`ψ_{3D}(y, h) = 3K + |h| + Σ_m [t^m] f_y · e^{-2|h|m}` for every real `h ≠ 0`, and
`ψ_{3D}(y, 0) = 3K + lim_{x ↑ 1} Σ_m [t^m] f_y · x^m`. -/
theorem p2D_pressure_from_series {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ h : ℝ, h ≠ 0 →
      HasSum (fun m : ℕ ↦ coeff m (p2D_fser y) * Real.exp (-2 * |h|) ^ m)
        (p2D_psi y h - 3 * p2D_K y - |h|)) ∧
    Tendsto (fun x : ℝ ↦ ∑' m : ℕ, coeff m (p2D_fser y) * x ^ m) (𝓝[<] 1)
      (𝓝 (p2D_psi y 0 - 3 * p2D_K y)) := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  simp only [p2D_fser_coeff_mayer hy0 hy1]
  constructor
  · intro h hh
    have habs : 0 < |h| := abs_pos.mpr hh
    have hs := (mayerCoeff_spec _ hK).2.2.2 (Real.exp (-2 * |h|)) (Real.exp_pos _)
      (Real.exp_lt_one_iff.2 (by linarith))
    rw [Real.log_exp, show -(-2 * |h|) / 2 = |h| by ring] at hs
    convert hs using 1
    rw [← p2D_psi_abs y h]
    unfold p2D_psi
    ring
  · have ht := (hfScalar_radial_of_eqOn hK
      (fun z _ ↦ rfl : Set.EqOn (hfScalar (p2D_K y)) (hfScalar (p2D_K y)) (ball 0 1))).1
    have hre := (Complex.continuous_re.tendsto _).comp ht
    rw [Complex.ofReal_re] at hre
    refine hre.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    have hs := (mayerCoeff_spec _ hK).2.2.2 x hx.1 hx.2
    rw [hs.tsum_eq]
    show (hfScalar (p2D_K y) (x : ℂ)).re = _
    rw [hfScalar_ofReal hK hx.1 hx.2, Complex.ofReal_re]

/-- **Exact representations have the germ of `f_y`.** For `0 < y ≤ 1`, a function `F` is an
exact representation of the normalized pressure at `y` if and only if it coincides with `f_y`
near `t = 0`. -/
theorem p2D_isRep_iff {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (F : ℂ → ℂ) :
    p2D_IsRep y F ↔ F =ᶠ[𝓝 0] p2D_f y := by
  obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
  have hfa : AnalyticAt ℂ (p2D_f y) 0 := hfScalar_analyticOnNhd hK 0 (mem_ball_self one_pos)
  have hφ : Tendsto (fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ -2 * h) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hφne : ∀ h : ℝ, ((Real.exp (-2 * h) : ℝ) : ℂ) ≠ 0 := fun h ↦
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hφ' : Tendsto (fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ (Eventually.of_forall hφne)
  have hval : ∀ᶠ h : ℝ in atTop, p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    exact hfScalar_exp hK hh
  constructor
  · rintro ⟨hFa, hfr⟩
    refine (hFa.frequently_eq_iff_eventually_eq hfa).1 (hφ'.frequently ?_)
    exact (hfr.and_eventually hval).mono fun h hh ↦ hh.1.trans hh.2.symm
  · intro hEq
    refine ⟨hfa.congr hEq.symm, ?_⟩
    have hev : ∀ᶠ h : ℝ in atTop, F ((Real.exp (-2 * h) : ℝ) : ℂ) =
        p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) := hφ.eventually hEq
    exact (hev.and hval).frequently.mono fun h hh ↦ hh.1.trans hh.2

/-- **Every exact representation has the Taylor series (eq:newton)**: for `0 < y ≤ 1` and an
exact representation `F` of the normalized pressure at `y`, `F^{(m)}(0)/m! = -G_m(y)/m`. -/
theorem p2D_rep_taylor {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ} (hF : p2D_IsRep y F) :
    p2D_taylor F = (p2D_fser y).map Complex.ofRealHom := by
  have hEq := (p2D_isRep_iff hy0 hy1 F).1 hF
  rw [← p2D_taylor_f hy0 hy1]
  unfold p2D_taylor
  ext m
  rw [coeff_mk, coeff_mk, hEq.iteratedDeriv_eq m]

/-- A function holomorphic on the disk that gives the normalized pressure on an open interval of
positive fields is an exact representation in the sense of `p2D_IsRep`. -/
theorem p2D_isRep_of_interval {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ h : ℝ, a < h → h < b →
      F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ)) :
    p2D_IsRep y F :=
  (p2D_isRep_iff hy0 hy1 F).2 (((p2D_identity hy0 hy1 hF).2.2.2 a b ha hab h).eventuallyEq_of_mem
    (ball_mem_nhds 0 one_pos))

/-- The moment transform commutes with ring homomorphisms. -/
theorem p2D_fwd_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (G : ℕ → R)
    (n : ℕ) : φ (p2D_fwd G n) = p2D_fwd (fun m ↦ φ (G m)) n := by
  unfold p2D_fwd
  rw [map_add, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_natCast]

/-- The extraction functional on the complexified series (eq:newton) is the complexification of
its real value. -/
theorem p2D_extract_ofReal (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    p2D_extract (((1 - y : ℝ)) : ℂ) ((p2D_fser y).map Complex.ofRealHom) n =
      ((p2D_extract (1 - y) (p2D_fser y) n : ℝ) : ℂ) := by
  have hser : (p2D_fser y).map Complex.ofRealHom =
      PowerSeries.mk fun m ↦ -(((Polynomial.aeval y (exAE_q m) : ℝ)) : ℂ) / (m : ℂ) := by
    ext m
    rw [coeff_map, (p2D_fser_coeff y m).1, coeff_mk]
    simp
  rw [hser, p2D_extract_generic _ _ n hn, p2D_extract_fser y n hn, p2D_C_eq_fwd, p2D_fwd_aeval,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  congr 1
  exact (p2D_fwd_map Complex.ofRealHom (fun m ↦ Polynomial.aeval y (exAE_q m)) n).symm

/-- **(eq:universal-rows) for every exact representation** (Theorem `thm:pressure-uniqueness`:
"for `0 < y < 1`, every exact representation of this pressure gives the same coefficients after
the change of variable `ξ = (1-y) t/(1+t)²`"). For `0 < y < 1`, every exact representation `F`
of the normalized pressure at `y` and every `n ≥ 1`:
`n [ξ^n] {log(1 + t_y(ξ)) - F(t_y(ξ))} = B_n(y)`, the bracket being formed with the Taylor
series of `F` at `t = 0` and the inverse series `t_y`. -/
theorem p2D_universal_rows_rep {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {F : ℂ → ℂ}
    (hF : p2D_IsRep y F) (n : ℕ) (hn : 1 ≤ n) :
    p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F) n =
      ((Polynomial.aeval y (exAE_B n) : ℝ) : ℂ) := by
  rw [p2D_rep_taylor hy0 hy1.le hF, p2D_extract_ofReal y n hn,
    p2D_universal_rows y hy1.ne n hn]

/-- **An analytic local inverse exists**: for every real `y ≠ 1` there is a function `τ`,
analytic at `0`, with `τ(0) = 0` and `(1-y) τ(ξ)/(1 + τ(ξ))² = ξ` near `ξ = 0`. -/
theorem p2D_local_inverse_exists {y : ℝ} (hy : y ≠ 1) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧
      ∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ := by
  have hc : ((1 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hy.symm)
  set c : ℂ := ((1 - y : ℝ) : ℂ) with hcdef
  set s : ℂ → ℂ := fun ξ ↦ (1 - 4 * ξ / c) ^ (((2 : ℕ) : ℂ)⁻¹) with hsdef
  have hs0 : s 0 = 1 := by simp [hsdef]
  have hsa : AnalyticAt ℂ s 0 := by
    refine AnalyticAt.cpow ?_ analyticAt_const ?_
    · exact analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div analyticAt_const hc)
    · simp
  have hsq : ∀ ξ : ℂ, s ξ ^ 2 = 1 - 4 * ξ / c := fun ξ ↦
    Complex.cpow_nat_inv_pow _ two_ne_zero
  have hden : (1 : ℂ) + s 0 ≠ 0 := by rw [hs0]; norm_num
  refine ⟨fun ξ ↦ (1 - s ξ) / (1 + s ξ), ?_, by simp [hs0], ?_⟩
  · exact (analyticAt_const.sub hsa).div (analyticAt_const.add hsa) hden
  · have hev : ∀ᶠ ξ in 𝓝 (0 : ℂ), (1 : ℂ) + s ξ ≠ 0 :=
      (continuousAt_const.add hsa.continuousAt).eventually_ne hden
    filter_upwards [hev] with ξ hξ
    have h1 : 1 + (1 - s ξ) / (1 + s ξ) = 2 / (1 + s ξ) := by
      field_simp
      ring
    rw [h1]
    have h2 := hsq ξ
    field_simp
    field_simp at h2
    linear_combination (-1 : ℂ) * h2

/-- **(eq:universal-rows), analytic form.** Let `0 < y < 1`, let `F` be an exact representation
of the normalized pressure at `y`, and let `τ = t_y` be an analytic local inverse of
`ξ = (1-y) t/(1+t)²` with `τ(0) = 0`. Then the function
`ξ ↦ log(1 + t_y(ξ)) - F(t_y(ξ))` has at `ξ = 0` the convergent expansion
`Σ_n (B_n(y)/n) ξ^n`; in particular `n` times its `n`-th Taylor coefficient is `B_n(y)`. -/
theorem p2D_universal_rows_analytic {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {F : ℂ → ℂ}
    (hF : p2D_IsRep y F) {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hinv : ∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ) :
    HasFPowerSeriesAt (fun ξ : ℂ ↦ Complex.log (1 + τ ξ) - F (τ ξ))
        (FormalMultilinearSeries.ofScalars ℂ
          fun n : ℕ ↦ ((Polynomial.aeval y (exAE_B n) / (n : ℝ) : ℝ) : ℂ)) 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℂ) * coeff n (p2D_taylor fun ξ : ℂ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) =
          ((Polynomial.aeval y (exAE_B n) : ℝ) : ℂ) := by
  obtain ⟨hK, hyK, -⟩ := p2D_K_spec hy0 hy1.le
  set cs : ℕ → ℂ := fun n : ℕ ↦ ((Polynomial.aeval y (exAE_B n) / (n : ℝ) : ℝ) : ℂ) with hcs
  set p := FormalMultilinearSeries.ofScalars ℂ cs with hp
  have hd : exAE_d (p2D_K y) = (1 - y) / 4 := by
    unfold exAE_d
    rw [hyK]
  -- the library series at a real field `h`
  have hlib : ∀ h : ℝ, HasSum (fun n : ℕ ↦
      Polynomial.aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
        ((1 - y) / 4 / Real.cosh h ^ 2) ^ (n + 1))
      (3 * p2D_K y + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ p2D_K y) h) := by
    intro h
    have h0 := exAQ_field_global.2.1 (p2D_K y) hK h
    rw [hyK, hd] at h0
    convert h0 using 3
    push_cast
    ring
  -- the series over all `n`
  have hlib2 : ∀ h : ℝ, HasSum (fun n : ℕ ↦ Polynomial.aeval y (exAE_B n) / (n : ℝ) *
        ((1 - y) / 4 / Real.cosh h ^ 2) ^ n)
      (3 * p2D_K y + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ p2D_K y) h) := by
    intro h
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ Polynomial.aeval y (exAE_B n) / (n : ℝ) *
        ((1 - y) / 4 / Real.cosh h ^ 2) ^ n) 1).1 (by simpa using hlib h)
    simpa using h1
  have hr0 : (0 : ℝ) < (1 - y) / 4 := by linarith
  -- radius of convergence
  have hrad : ENNReal.ofReal ((1 - y) / 4) ≤ p.radius := by
    rw [ENNReal.ofReal, ← show ((⟨(1 - y) / 4, hr0.le⟩ : NNReal)) = ((1 - y) / 4).toNNReal from
      (Real.toNNReal_of_nonneg hr0.le).symm]
    refine p.le_radius_of_summable_norm ?_
    have hs := (hlib2 0).summable.abs
    refine hs.congr fun n ↦ ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hcs]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.cosh_zero, one_pow,
      div_one, abs_mul, abs_pow]
    rw [abs_of_pos hr0]
    rfl
  have hpos : 0 < p.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr0) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have hΦa : AnalyticAt ℂ p.sum 0 := hball.analyticAt
  -- the value of the sum at a real point of the disk of convergence
  have hval : ∀ h : ℝ, 0 < h → p.sum ((((1 - y) / 4 / Real.cosh h ^ 2 : ℝ)) : ℂ) =
      ((3 * p2D_K y + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ p2D_K y) h : ℝ) : ℂ) := by
    intro h hh
    have hcosh : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh.ne'
    have hx0 : 0 < (1 - y) / 4 / Real.cosh h ^ 2 := by positivity
    have hx1 : (1 - y) / 4 / Real.cosh h ^ 2 < (1 - y) / 4 := by
      apply div_lt_self hr0
      nlinarith
    have hmem : ((((1 - y) / 4 / Real.cosh h ^ 2 : ℝ)) : ℂ) ∈
        Metric.eball (0 : ℂ) p.radius := by
      refine Metric.eball_subset_eball hrad ?_
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx0]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hx1
    have h1 := hball.hasSum hmem
    rw [zero_add] at h1
    have h2 := Complex.hasSum_ofReal.mpr (hlib2 h)
    have h3 : HasSum (fun n : ℕ ↦ (p n) fun _ : Fin n ↦
        ((((1 - y) / 4 / Real.cosh h ^ 2 : ℝ)) : ℂ))
        ((3 * p2D_K y + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ p2D_K y) h : ℝ) : ℂ) := by
      have hfun : (fun n : ℕ ↦ (p n) fun _ : Fin n ↦
          ((((1 - y) / 4 / Real.cosh h ^ 2 : ℝ)) : ℂ)) = fun n : ℕ ↦
          ((Polynomial.aeval y (exAE_B n) / (n : ℝ) *
            ((1 - y) / 4 / Real.cosh h ^ 2) ^ n : ℝ) : ℂ) := by
        funext n
        rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hcs]
        push_cast
        ring
      rw [hfun]
      exact h2
    exact h1.unique h3
  -- the two sides of (eq:ftransform) as functions of `t`
  set c : ℂ := ((1 - y : ℝ) : ℂ) with hc
  have hLa : AnalyticAt ℂ (fun t : ℂ ↦ p.sum (c * t / (1 + t) ^ 2)) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ ↦ c * t) 0 := analyticAt_const.mul analyticAt_id
    have h2 : AnalyticAt ℂ (fun t : ℂ ↦ (1 + t) ^ 2) 0 :=
      (analyticAt_const.add analyticAt_id).pow 2
    have hin : AnalyticAt ℂ (fun t : ℂ ↦ c * t / (1 + t) ^ 2) 0 := h1.div h2 (by simp)
    have h0 : (fun t : ℂ ↦ c * t / (1 + t) ^ 2) 0 = 0 := by simp
    exact hΦa.comp_of_eq hin h0
  have hfa : AnalyticAt ℂ (p2D_f y) 0 := hfScalar_analyticOnNhd hK 0 (mem_ball_self one_pos)
  have hRa : AnalyticAt ℂ (fun t : ℂ ↦ Complex.log (1 + t) - p2D_f y t) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ ↦ 1 + t) 0 := analyticAt_const.add analyticAt_id
    have h2 : AnalyticAt ℂ (fun t : ℂ ↦ Complex.log (1 + t)) 0 := h1.clog (by simp)
    exact h2.sub hfa
  have hφ : Tendsto (fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ -2 * h) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hφne : ∀ h : ℝ, ((Real.exp (-2 * h) : ℝ) : ℂ) ≠ 0 := fun h ↦
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hφ' : Tendsto (fun h : ℝ ↦ ((Real.exp (-2 * h) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ (Eventually.of_forall hφne)
  have heq_h : ∀ h : ℝ, 0 < h →
      p.sum (c * ((Real.exp (-2 * h) : ℝ) : ℂ) / (1 + ((Real.exp (-2 * h) : ℝ) : ℂ)) ^ 2) =
        Complex.log (1 + ((Real.exp (-2 * h) : ℝ) : ℂ)) -
          p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) := by
    intro h hh
    have ht0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
    have he : 0 < Real.exp h := Real.exp_pos h
    have harg : c * ((Real.exp (-2 * h) : ℝ) : ℂ) / (1 + ((Real.exp (-2 * h) : ℝ) : ℂ)) ^ 2 =
        ((((1 - y) / 4 / Real.cosh h ^ 2 : ℝ)) : ℂ) := by
      have hreal : (1 - y) * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 =
          (1 - y) / 4 / Real.cosh h ^ 2 := by
        rw [Real.cosh_eq, show -2 * h = -h + -h by ring, Real.exp_add, Real.exp_neg]
        field_simp
        ring
      rw [hc, ← hreal]
      push_cast
      ring
    have hfv : p2D_f y ((Real.exp (-2 * h) : ℝ) : ℂ) =
        ((pressure (fun _ ↦ p2D_K y) h - 3 * p2D_K y - h : ℝ) : ℂ) := hfScalar_exp hK hh
    have hlog : Real.log (2 * Real.cosh h) = h + Real.log (1 + Real.exp (-2 * h)) := by
      have h2 : 2 * Real.cosh h = Real.exp h * (1 + Real.exp (-2 * h)) := by
        rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
        ring_nf
      rw [h2, Real.log_mul he.ne' (by positivity), Real.log_exp]
    rw [harg, hval h hh, hfv, show (1 : ℂ) + ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((1 + Real.exp (-2 * h) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_sub, hlog]
    congr 1
    ring
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), p.sum (c * t / (1 + t) ^ 2) =
      Complex.log (1 + t) - p2D_f y t := by
    refine hφ'.frequently ?_
    exact (eventually_gt_atTop (0 : ℝ)).frequently.mono fun h hh ↦ heq_h h hh
  have hLR : ∀ᶠ t in 𝓝 (0 : ℂ), p.sum (c * t / (1 + t) ^ 2) =
      Complex.log (1 + t) - p2D_f y t := (hLa.frequently_eq_iff_eventually_eq hRa).1 hfreq
  have hFf : F =ᶠ[𝓝 0] p2D_f y := (p2D_isRep_iff hy0 hy1.le F).1 hF
  have hτt : Tendsto τ (𝓝 0) (𝓝 0) := by
    have h := hτ.continuousAt.tendsto
    rwa [hτ0] at h
  have hfinal : p.sum =ᶠ[𝓝 0] fun ξ : ℂ ↦ Complex.log (1 + τ ξ) - F (τ ξ) := by
    filter_upwards [hinv, hτt.eventually hLR, hτt.eventually hFf] with ξ h1 h2 h3
    rw [h1] at h2
    rw [h2, h3]
  have hgps : HasFPowerSeriesAt (fun ξ : ℂ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) p 0 :=
    hball.hasFPowerSeriesAt.congr hfinal
  refine ⟨hgps, fun n hn ↦ ?_⟩
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hgps.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hgps)
  have hn2 := congrFun heq n
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold p2D_taylor
  rw [coeff_mk, hn2, hcs]
  push_cast
  field_simp

/-- Evaluation of the real image of an integer polynomial. -/
theorem p2D_eval_map_int (p : ℤ[X]) (y : ℝ) :
    (p.map (Int.castRingHom ℝ)).eval y = Polynomial.aeval y p := by
  rw [Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]

/-- A real polynomial that takes the values `B_n(y)` on an infinite set (with `1` possibly
removed) is `B_n`. -/
theorem p2D_poly_determined (S : Set ℝ) (hS : S.Infinite) (P : ℝ[X]) (n : ℕ)
    (h : ∀ y ∈ S, y ≠ 1 → P.eval y = Polynomial.aeval y (exAE_B n)) :
    P = (exAE_B n).map (Int.castRingHom ℝ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (hS.sdiff (Set.finite_singleton 1)).mono fun y hy ↦ ?_
  show P.eval y = ((exAE_B n).map (Int.castRingHom ℝ)).eval y
  rw [p2D_eval_map_int]
  exact h y hy.1 hy.2

/-- **The rows are determined by the values of the extraction formula on any infinite set.** If
`S` is an infinite set of real numbers and `P_n` are real polynomials with
`P_n(y) = n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))}` for all `y ∈ S`, `y ≠ 1`, then `P_n = B_n`
for every `n ≥ 1`. -/
theorem p2D_rows_determined (S : Set ℝ) (hS : S.Infinite) (P : ℕ → ℝ[X])
    (hP : ∀ n : ℕ, 1 ≤ n → ∀ y ∈ S, y ≠ 1 →
      (P n).eval y = p2D_extract (1 - y) (p2D_fser y) n) (n : ℕ) (hn : 1 ≤ n) :
    P n = (exAE_B n).map (Int.castRingHom ℝ) :=
  p2D_poly_determined S hS (P n) n fun y hy hy1 ↦ by
    rw [hP n hn y hy hy1, p2D_universal_rows y hy1 n hn]

/-- **"The normalized pressures for `y` in any infinite subset of `(0, 1)` determine every
integer `a_{n,k}`"** (Theorem `thm:pressure-uniqueness`, l.137-138). Let `S ⊆ (0, 1)` be
infinite and let `F_y`, `y ∈ S`, be exact representations of the normalized pressures. Then
(1) every family of real polynomials `P_n` whose values at the points of `S` are the numbers
`n [ξ^n] {log(1 + t_y(ξ)) - F_y(t_y(ξ))}` is the family `B_n`; (2) every real array `a(n, k)`
with `Σ_{k ≤ 2n} a(n, k) y^k` equal to these numbers on `S` is the integer array
`a_{n,k} = [y^k] B_n` of (eq:row-polynomial). -/
theorem p2D_array_determined (S : Set ℝ) (hS : S.Infinite) (hS01 : S ⊆ Set.Ioo 0 1)
    (F : ℝ → ℂ → ℂ) (hF : ∀ y ∈ S, p2D_IsRep y (F y)) :
    (∀ P : ℕ → ℝ[X],
      (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S, (((P n).eval y : ℝ) : ℂ) =
        p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n) →
      ∀ n : ℕ, 1 ≤ n → P n = (exAE_B n).map (Int.castRingHom ℝ)) ∧
    ∀ a : ℕ → ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
        ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
          p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n) →
      ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = (exAR_arr n k : ℝ) := by
  have hval : ∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
      p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n =
        ((Polynomial.aeval y (exAE_B n) : ℝ) : ℂ) := fun n hn y hy ↦
    p2D_universal_rows_rep (hS01 hy).1 (hS01 hy).2 (hF y hy) n hn
  have h1 : ∀ P : ℕ → ℝ[X],
      (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S, (((P n).eval y : ℝ) : ℂ) =
        p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n) →
      ∀ n : ℕ, 1 ≤ n → P n = (exAE_B n).map (Int.castRingHom ℝ) := by
    intro P hP n hn
    refine p2D_poly_determined S hS (P n) n fun y hy _ ↦ ?_
    exact Complex.ofReal_injective ((hP n hn y hy).trans (hval n hn y hy))
  refine ⟨h1, fun a ha n hn k hk ↦ ?_⟩
  have hP := h1 (fun n ↦ ∑ k ∈ Finset.range (2 * n + 1),
    Polynomial.C (a n k) * Polynomial.X ^ k) (fun n hn y hy ↦ by
      rw [← ha n hn y hy]
      congr 1
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]) n hn
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff k) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_map,
    eq_intCast] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, show k < 2 * n + 1 by omega, ↓reduceIte] at hc
  exact hc

/-- **Interpolation** (section 6.3, l.194-196: "`2n + 1` distinct values of `y` in `(0, 1)`
suffice to interpolate `B_n` and hence to recover `a_{n,k} = [y^k] B_n(y)`"). For `n ≥ 1` and
any `2n + 1` distinct real numbers different from `1`, the Lagrange interpolation polynomial of
the values `n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))}` is `B_n`; its coefficients are the
`a_{n,k}`, and its value at `y = 1` is `B_n(1)`. -/
theorem p2D_interpolation (n : ℕ) (hn : 1 ≤ n) (s : Finset ℝ) (hs : s.card = 2 * n + 1)
    (hs1 : ∀ y ∈ s, y ≠ 1) :
    Lagrange.interpolate s id (fun y ↦ p2D_extract (1 - y) (p2D_fser y) n) =
        (exAE_B n).map (Int.castRingHom ℝ) ∧
      (∀ k : ℕ, (Lagrange.interpolate s id
        (fun y ↦ p2D_extract (1 - y) (p2D_fser y) n)).coeff k = (exAR_arr n k : ℝ)) ∧
      (Lagrange.interpolate s id (fun y ↦ p2D_extract (1 - y) (p2D_fser y) n)).eval 1 =
        Polynomial.aeval (1 : ℝ) (exAE_B n) := by
  have hdeg : ((exAE_B n).map (Int.castRingHom ℝ)).degree < s.card := by
    rw [hs]
    refine (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_map_le.trans
      (exAE_main_J36 n hn).2.2)).trans_lt ?_
    exact_mod_cast Nat.lt_succ_self (2 * n)
  have h1 : Lagrange.interpolate s id (fun y ↦ p2D_extract (1 - y) (p2D_fser y) n) =
      (exAE_B n).map (Int.castRingHom ℝ) := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) hdeg fun y hy ↦ ?_).symm
    rw [id, p2D_eval_map_int, p2D_universal_rows y (hs1 y hy) n hn]
  refine ⟨h1, fun k ↦ ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map, eq_intCast]
    rfl
  · rw [h1, p2D_eval_map_int]

/-- **Interpolation from exact representations** (section 6.3, l.194-196). For `n ≥ 1`, any
`2n + 1` distinct values of `y` in `(0, 1)`, exact representations `F_y` of the normalized
pressures at these values, and real numbers `v(y)` equal to
`n [ξ^n] {log(1 + t_y(ξ)) - F_y(t_y(ξ))}`: the Lagrange interpolation polynomial of `v` is
`B_n`, and its coefficients are the integers `a_{n,k}`. -/
theorem p2D_interpolation_rep (n : ℕ) (hn : 1 ≤ n) (s : Finset ℝ) (hs : s.card = 2 * n + 1)
    (hs01 : ∀ y ∈ s, 0 < y ∧ y < 1) (F : ℝ → ℂ → ℂ) (hF : ∀ y ∈ s, p2D_IsRep y (F y))
    (v : ℝ → ℝ) (hv : ∀ y ∈ s, ((v y : ℝ) : ℂ) =
      p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor (F y)) n) :
    Lagrange.interpolate s id v = (exAE_B n).map (Int.castRingHom ℝ) ∧
      ∀ k : ℕ, (Lagrange.interpolate s id v).coeff k = (exAR_arr n k : ℝ) := by
  have hdeg : ((exAE_B n).map (Int.castRingHom ℝ)).degree < s.card := by
    rw [hs]
    refine (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_map_le.trans
      (exAE_main_J36 n hn).2.2)).trans_lt ?_
    exact_mod_cast Nat.lt_succ_self (2 * n)
  have h1 : Lagrange.interpolate s id v = (exAE_B n).map (Int.castRingHom ℝ) := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) hdeg fun y hy ↦ ?_).symm
    rw [id, p2D_eval_map_int]
    exact Complex.ofReal_injective ((p2D_universal_rows_rep (hs01 y hy).1 (hs01 y hy).2
      (hF y hy) n hn).symm.trans (hv y hy).symm)
  refine ⟨h1, fun k ↦ ?_⟩
  rw [h1, Polynomial.coeff_map, eq_intCast]
  rfl

/-- **"At `y = 1` the coordinate `ξ` degenerates, but the polynomial fixes `B_n(1)`"**
(section 6.3, l.196-197): `B_n(1)` is the limit as `y → 1` of the values
`n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))}` of the extraction formula at `y ≠ 1`. -/
theorem p2D_B_at_one (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun y : ℝ ↦ p2D_extract (1 - y) (p2D_fser y) n) (𝓝[≠] 1)
      (𝓝 (Polynomial.aeval (1 : ℝ) (exAE_B n))) := by
  have hc : Continuous fun y : ℝ ↦ Polynomial.aeval y (exAE_B n) :=
    Polynomial.continuous_aeval _
  refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (p2D_universal_rows y hy n hn).symm

/-- **"Conversely the full array `(a_{n,k})` determines the pressure at all `0 < y ≤ 1` and all
real fields"** (Theorem `thm:pressure-uniqueness`, l.139-140; (eq:field) of Theorem
`thm:pressureintro`). For `0 < y ≤ 1` and every real `h`,
`ψ_{3D}(y, h) = log(2 cosh h) - ¾ log y - Σ_{n ≥ 1} (Σ_{k=0}^{2n} a_{n,k} y^k)/n ·
((1-y)/(4 cosh² h))^n`, a convergent series, zero field included. -/
theorem p2D_array_gives_pressure {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    HasSum (fun n : ℕ ↦
        (∑ k ∈ Finset.range (2 * (n + 1) + 1), (exAR_arr (n + 1) k : ℝ) * y ^ k) / (n + 1) *
          ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1))
      (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - p2D_psi y h) := by
  obtain ⟨hK, hyK, -⟩ := p2D_K_spec hy0 hy1
  have h0 := exAQ_field_global.2.1 (p2D_K y) hK h
  have hd : exAE_d (p2D_K y) = (1 - y) / 4 := by
    unfold exAE_d
    rw [hyK]
  rw [hyK, hd] at h0
  have hfun : (fun n : ℕ ↦
      (∑ k ∈ Finset.range (2 * (n + 1) + 1), (exAR_arr (n + 1) k : ℝ) * y ^ k) / (n + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)) =
      fun n : ℕ ↦ Polynomial.aeval y (exAE_B (n + 1)) / (n + 1) *
        ((1 - y) / 4 / Real.cosh h ^ 2) ^ (n + 1) := by
    funext n
    have hdeg : (exAE_B (n + 1)).natDegree < 2 * (n + 1) + 1 :=
      Nat.lt_succ_of_le (exAE_main_J36 (n + 1) (by omega)).2.2
    rw [Polynomial.aeval_eq_sum_range' hdeg, div_div]
    simp only [zsmul_eq_mul, exAR_arr]
  rw [hfun]
  convert h0 using 1
  unfold p2D_psi p2D_K
  ring

end

end Ising3D
