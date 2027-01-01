import Ising.PaperII.Results.Definitions.Identification

set_option autoImplicit false

/-!
# Paper II challenge: C11 to C15, C18

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

/-- `B_{n+1}(y)` in both files, as a rewriting rule for every `n` and every real `y`. -/
theorem chP_aux_Bval_succ (n : ℕ) (y : ℝ) : Bval (n + 1) y = aeval y (Ising3D.exAE_B (n + 1)) :=
  ch_Bval_eq (n + 1) (Nat.le_add_left 1 n) y

/-- A sum over `1 ≤ n ≤ N` is the sum over `n < N` of the shifted terms. -/
theorem chP_aux_sum_Icc_eq (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The truncated pressure of the challenge is the library's `p2F_psiN`. -/
theorem chP_aux_truncatedPressure_eq (N : ℕ) (y h : ℝ) :
    truncatedPressure N y h = Ising3D.p2F_psiN N y h := by
  rw [truncatedPressure, Ising3D.p2F_psiN]
  congr 1
  rw [chP_aux_sum_Icc_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [chP_aux_Bval_succ, xiOf]
  push_cast
  rfl

/-- For `L + 1 ≥ 3` the finite-volume pressures of the two files agree, at `K = couplingOf y`. -/
theorem chP_aux_finitePressure_eventually (y h : ℝ) :
    (fun L : ℕ ↦ Ising3D.p2E_psi (L + 1) (Ising3D.p2F_K y) h) =ᶠ[atTop]
      fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h := by
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [ch_finitePressure_eq (L + 1) (by omega), ch_couplingOf_eq]

/-- The series `𝓑(ξ, y)` of the challenge is the library's `exAG_AisoB`. -/
theorem chP_aux_calBval_eq (y ξ : ℝ) : calBval y ξ = Ising3D.exAG_AisoB y ξ := by
  rw [calBval, Ising3D.exAG_AisoB]
  exact tsum_congr fun n ↦ by rw [chP_aux_Bval_succ, mul_comm]

/-- `ξ = (1 - y)/(4 cosh² h) = ξ₀ sech² h`. -/
theorem chP_aux_xiOf_eq (y h : ℝ) : xiOf y h = (1 - y) / 4 * (1 / Real.cosh h ^ 2) := by
  rw [xiOf]
  field_simp

/-- For `0 < y ≤ 1`, the thermal factor at `K = -¼ log y` is `(1 - y)/4`. -/
theorem chP_aux_d_eq (y : ℝ) (hy0 : 0 < y) :
    Ising3D.exAE_d (Ising3D.p2F_K y) = (1 - y) / 4 := by
  rw [Ising3D.exAE_d, Ising3D.p2F_y_K y hy0]

/-- For `0 < y ≤ 1` the challenge's magnetization is the library's `exAG_mag` at `K = -¼ log y`. -/
theorem chP_aux_magnetization_eq (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    magnetization y = Ising3D.exAG_mag (Ising3D.p2F_K y) := by
  have h : (fun h' : ℝ ↦ pressure3D y h') =
      fun h' : ℝ ↦ Ising3D.pressure (fun _ ↦ Ising3D.p2F_K y) h' :=
    funext fun h' ↦ ch_pressure3D_eq y hy0 hy1 h'
  funext h'
  rw [magnetization, Ising3D.exAG_mag, h]

/-- The moments of the challenge are the library's `exAE_M` for `n ≥ 1`. -/
theorem chP_aux_moment_eq (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy0 : 0 < y) :
    moment n y = Ising3D.exAE_M n (Ising3D.p2F_K y) := by
  rw [Ising3D.exAG_M_eq _ n hn, chP_aux_d_eq y hy0, Ising3D.p2F_y_K y hy0, moment,
    ch_Bval_eq n hn]

/-- For `0 < y ≤ 1` the kernel of the challenge is the library's `exAG_kernel`. -/
theorem chP_aux_kernel_eq (y : ℝ) (hy0 : 0 < y) :
    kernel y = Ising3D.exAG_kernel (Ising3D.p2F_K y) := by
  rw [Ising3D.exAG_kernel_eq]
  funext u
  rw [kernel, Ising3D.exAG_kernelB, chP_aux_calBval_eq, chP_aux_d_eq y hy0,
    Ising3D.p2F_y_K y hy0, mul_comm (1 - u ^ 2)]

/-- For `0 < y ≤ 1` and `n ≥ 1`, `m_n(y) = 2 C_n(y)/4^n` at `K = -¼ log y`. -/
theorem chP_aux_moment_C (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy0 : 0 < y) :
    moment n y = 2 * aeval (Ising3D.exAE_y (Ising3D.p2F_K y)) (Ising3D.exAE_C n) / 4 ^ n := by
  rw [Ising3D.p2F_y_K y hy0, Ising3D.exAE_C_eval n hn y, moment, ch_Bval_eq n hn, div_pow]
  field_simp

/-- For `L ≥ 3` and `y > 0`, the complex zeros of `Q_V(·, y)` are the library's torus zeros at
`K = -¼ log y`. -/
theorem chP_aux_roots_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y : ℝ) (hy0 : 0 < y) :
    ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots =
      Ising3D.exAH_zeros L (Ising3D.p2F_K y) := by
  rw [ch_QV_eq L hL, Ising3D.exAH_zeros, Ising3D.exAH_QR, Ising3D.p2F_y_K y hy0, aroots,
    Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · simp
  · simp

/-- On a torus zero, the challenge's folded value `(2 + r + r⁻¹)/4` is the library's fold. -/
theorem chP_aux_fold_eq (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (r : ℂ)
    (hr : r ∈ Ising3D.exAH_zeros L (Ising3D.p2F_K y)) :
    (2 + r + r⁻¹) / 4 = (Ising3D.exAH_fold r : ℂ) ∧ Ising3D.exAH_fold r ∈ Set.Icc (0 : ℝ) 1 := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hn := ((Ising3D.p2E_prop_roots L _ hK).2 r hr).1
  obtain ⟨-, h2, -, h4, h5⟩ := Ising3D.p2E_fold_circle r hn
  exact ⟨h2.symm, h4, h5⟩

/-- A bound for `|f|` on `[0, 1]`, for continuous `f`. -/
noncomputable def chP_aux_bound (f : ℝ → ℝ) (hf : Continuous f) : ℝ :=
  Classical.choose
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn)

/-- `chP_aux_bound f hf` bounds `|f|` on `[0, 1]`. -/
theorem chP_aux_bound_spec (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖f x‖ ≤ chP_aux_bound f hf :=
  Classical.choose_spec
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn) x hx

/-- A continuous function, made bounded by clamping its argument to `[0, 1]`. -/
noncomputable def chP_aux_clamp (f : ℝ → ℝ) (hf : Continuous f) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x),
      hf.comp (continuous_subtypeVal.comp continuous_projIcc)⟩
    (2 * chP_aux_bound f hf) fun x z ↦ by
    refine (dist_le_norm_add_norm _ _).trans ?_
    have h1 := chP_aux_bound_spec f hf _ (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
    have h2 := chP_aux_bound_spec f hf _ (Set.projIcc (0 : ℝ) 1 zero_le_one z).2
    simp only [ContinuousMap.coe_mk]
    linarith

/-- The clamped function agrees with `f` on `[0, 1]`. -/
theorem chP_aux_clamp_eq (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chP_aux_clamp f hf x = f x := by
  change f (Set.projIcc (0 : ℝ) 1 zero_le_one x) = f x
  rw [Set.projIcc_of_mem zero_le_one hx]

/-- The challenge's moment identity on a finite torus, `L > 2n`. -/
theorem chP_aux_torus_moment (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (n : ℕ) (hn : 1 ≤ n) (L : ℕ)
    [NeZero L] (hL : 2 * n < L) :
    ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
      fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum = ((moment n y : ℝ) : ℂ) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  rw [chP_aux_roots_eq L (by omega) y hy0, chP_aux_moment_eq n hn y hy0,
    ← Ising3D.p2E_mom_stable L _ hK n hL.le, Ising3D.p2E_mom,
    Multiset.map_congr rfl fun r hr ↦ by rw [(chP_aux_fold_eq L y hy0 hy1 r hr).1]]
  have h := map_multiset_sum Complex.ofRealHom
    ((Ising3D.exAH_zeros L (Ising3D.p2F_K y)).map fun ζ ↦ Ising3D.exAH_fold ζ ^ n)
  rw [Multiset.map_map] at h
  simp only [Complex.ofRealHom_eq_coe, Function.comp_def, Complex.ofReal_pow] at h
  rw [Complex.ofReal_div, h]
  push_cast
  ring

/-- **C11 (eq:moment-trace, eq:zero-polynomial and section 7.2, the Lee–Yang measure).** Let
`0 < y ≤ 1`, let `r_j(y)` be the zeros of `Q_V(t, y)` counted with multiplicity and
`λ_j = (2 + r_j + r_j⁻¹)/4 = cos²(θ_j/2)` (eq:folded-measure). For `n ≥ 1` and `L > 2n`,
`V⁻¹ Σ_j λ_j^n = 2 ξ₀^n B_n(y) = m_n(y)` (eq:zero-polynomial). The folded counting measures
`V⁻¹ Σ_j δ_{λ_j}` converge weakly to a probability measure `ν_y` on `[0, 1]` whose moments of order
`n ≥ 1` are `m_n(y)`, and `ν_y` is the only probability measure on `[0, 1]` with these moments. -/
theorem lee_yang_moments (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n < L →
      ((L : ℂ) ^ 3)⁻¹ * (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
        fun r ↦ ((2 + r + r⁻¹) / 4) ^ n).sum = ((moment n y : ℝ) : ℂ)) ∧
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun L : ℕ ↦ (((L + 1 : ℕ) : ℝ) ^ 3)⁻¹ *
          (((QV (L + 1)).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
            fun r ↦ f ((2 + r + r⁻¹) / 4).re).sum) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν = moment n y) ∧
      ∀ ν' : Measure ℝ, IsProbabilityMeasure ν' → ν' (Set.Icc 0 1)ᶜ = 0 →
        (∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν' = moment n y) → ν' = ν := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  obtain ⟨⟨hP, hS⟩, hW, -, hM, hU⟩ := Ising3D.exAH_main_J43 (Ising3D.p2F_K y) hK
  refine ⟨fun n hn L _ hL ↦ chP_aux_torus_moment y hy0 hy1 n hn L hL,
    Ising3D.exAH_nu (Ising3D.p2F_K y), hP, hS, fun f hf ↦ ?_, fun n hn ↦ ?_,
    fun ν' hν' hS' hM' ↦ ?_⟩
  · have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (hW (fun j ↦ j + 1) (tendsto_add_atTop_nat 1)) (chP_aux_clamp f hf)
    have hae : ∀ᵐ x ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_iff.2 hS
    have hlim : ∫ x, chP_aux_clamp f hf x ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)) =
        ∫ x, f x ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)) :=
      integral_congr_ae (hae.mono fun x hx ↦ chP_aux_clamp_eq f hf x hx)
    change Tendsto (fun j : ℕ ↦ ∫ x, chP_aux_clamp f hf x ∂(Ising3D.exAH_nuL (j + 1)
      (Ising3D.p2F_K y))) atTop
      (𝓝 (∫ x, chP_aux_clamp f hf x ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)))) at hw
    rw [hlim] at hw
    refine hw.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    rw [Ising3D.exAH_integral_nuL, chP_aux_roots_eq (L + 1) (by omega) y hy0, div_eq_inv_mul]
    congr 2
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    obtain ⟨h1, h2⟩ := chP_aux_fold_eq (L + 1) y hy0 hy1 r hr
    rw [h1, Complex.ofReal_re, chP_aux_clamp_eq f hf _ h2]
  · rw [hM n hn, chP_aux_moment_C n hn y hy0]
  · have := hν'
    refine hU ν' hS' fun n hn ↦ ?_
    rw [hM' n hn, chP_aux_moment_C n hn y hy0]

/-- **C12 (Theorem `cor:zero`, zero-field pressure).** For `0 < y ≤ 1` the thermodynamic limit of
`ψ_V(y, 0)` exists and `ψ_3D(y, 0) = log 2 - ¾ log y - Σ_{n ≥ 1} (1 - y)^n B_n(y)/(n 4^n)`
(eq:zero). The series converges absolutely and uniformly for `0 < y ≤ 1`, and
`0 ≤ ψ^{[N]}(y, 0) - ψ_3D(y, 0) ≤ 1/√N` for `N ≥ 1` (eq:error). -/
theorem zero_field_pressure :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) 0) atTop
        (𝓝 (pressure3D y 0))) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, pressure3D y 0 = Real.log 2 - 3 / 4 * Real.log y -
      ∑' n : ℕ, (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * Bval (n + 1) y) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, Summable fun n : ℕ ↦
      |(1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * Bval (n + 1) y|) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (y : ℝ) ↦ ∑ n ∈ Finset.range N,
        (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * Bval (n + 1) y)
      (fun y : ℝ ↦ ∑' n : ℕ, (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) * Bval (n + 1) y)
      atTop (Set.Ioc 0 1) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ truncatedPressure N y 0 - pressure3D y 0 ∧
        truncatedPressure N y 0 - pressure3D y 0 ≤ 1 / Real.sqrt N := by
  obtain ⟨h1, h2, -, ⟨h3, h4, -⟩, h5⟩ := Ising3D.p2F_cor_zero
  simp only [chP_aux_Bval_succ]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, h3, h4, fun N hN y hy ↦ ?_⟩
  · rw [ch_pressure3D_eq y hy.1 hy.2 0]
    exact (h1 y hy).congr' (chP_aux_finitePressure_eventually y 0)
  · rw [ch_pressure3D_eq y hy.1 hy.2 0, h2 y hy]
  · rw [ch_pressure3D_eq y hy.1 hy.2 0, chP_aux_truncatedPressure_eq]
    exact h5 N hN y hy

/-- **C13 (Theorem `thm:pressureintro`, pressure in a real magnetic field).** For `0 < y ≤ 1` and
`h ∈ ℝ` the thermodynamic limit exists and
`ψ_3D(y, h) = log(2 cosh h) - ¾ log y - Σ_{n ≥ 1} (B_n(y)/n) ((1 - y)/(4 cosh² h))^n`
(eq:field). The series converges absolutely and uniformly on this domain, and
`0 ≤ ψ^{[N]}(y, h) - ψ_3D(y, h) ≤ w^{N+1}/√N` for `N ≥ 1`, `w = sech² h` (eq:field-error). -/
theorem pressure_in_magnetic_field :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      Tendsto (fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h) atTop
        (𝓝 (pressure3D y h))) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      pressure3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
        ∑' n : ℕ, Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ, Summable fun n : ℕ ↦
      |Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)|) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      atTop (Set.Ioc 0 1 ×ˢ Set.univ) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ truncatedPressure N y h - pressure3D y h ∧
        truncatedPressure N y h - pressure3D y h ≤
          (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  obtain ⟨h1, h2, h3, ⟨h4, -⟩, h5⟩ := Ising3D.p2F_pressureintro
  simp only [chP_aux_Bval_succ, xiOf]
  refine ⟨fun y hy h ↦ ?_, fun y hy h ↦ ?_, h3, h4, fun N hN y hy h ↦ ?_⟩
  · rw [ch_pressure3D_eq y hy.1 hy.2 h]
    exact (h1 y hy h).congr' (chP_aux_finitePressure_eventually y h)
  · rw [ch_pressure3D_eq y hy.1 hy.2 h, h2 y hy h]
  · rw [ch_pressure3D_eq y hy.1 hy.2 h, chP_aux_truncatedPressure_eq]
    exact h5 N hN y hy h

/-- **C14 (eq:magnetization).** For `0 < y ≤ 1` and `h ≠ 0` the series `𝓑(ξ, y)` converges at
`ξ = (1 - y)/(4 cosh² h)` and the magnetization per spin is
`m(y, h) = ∂_h ψ_3D(y, h) = u [1 + 2𝓑(ξ, y)]`, `u = tanh h`. -/
theorem magnetization_formula (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) (hh : h ≠ 0) :
    Summable (fun n : ℕ ↦ Bval (n + 1) y * xiOf y h ^ (n + 1)) ∧
    HasDerivAt (fun h' : ℝ ↦ pressure3D y h')
      (Real.tanh h * (1 + 2 * calBval y (xiOf y h))) h := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  obtain ⟨h1, h2, h3⟩ := Ising3D.p2H_magnetization (Ising3D.p2F_K y) hK h hh
  rw [chP_aux_d_eq y hy0, Ising3D.p2F_y_K y hy0] at h1 h3
  have hfun : (fun h' : ℝ ↦ pressure3D y h') =
      fun h' : ℝ ↦ Ising3D.pressure (fun _ ↦ Ising3D.p2F_K y) h' :=
    funext fun h' ↦ ch_pressure3D_eq y hy0 hy1 h'
  refine ⟨?_, ?_⟩
  · refine h1.congr fun n ↦ ?_
    rw [chP_aux_Bval_succ, chP_aux_xiOf_eq, mul_comm]
  · rw [hfun, chP_aux_calBval_eq, chP_aux_xiOf_eq, ← h3]
    exact h2

/-- **C15 (eq:Kpressure, integral representation).** For `0 < y ≤ 1` and every real `h` the kernel
`𝓚(y, u)` is integrable on `[|tanh h|, 1]` and
`ψ_3D(y, h) = log(2 cosh h) - ¾ log y - ∫_{|tanh h|}^1 𝓚(y, u) du`; at `h = 0` the lower limit is
zero. -/
theorem kernel_representation (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    IntervalIntegrable (kernel y) volume |Real.tanh h| 1 ∧
    pressure3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
      ∫ u in |Real.tanh h|..1, kernel y u := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  obtain ⟨h1, h2⟩ := (Ising3D.exAP_main_J53).1 (Ising3D.p2F_K y) hK h
  have hle : |Real.tanh h| ≤ 1 := (Real.abs_tanh_lt_one h).le
  rw [← chP_aux_kernel_eq y hy0] at h1 h2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hle).2 h1, ?_⟩
  rw [ch_pressure3D_eq y hy0 hy1 h, Ising3D.p2F_psi3D, h2, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, Ising3D.p2F_K]
  ring

/-- **C18 (Corollary `cor:zero-field-remainder`).** For each fixed `0 < y ≤ 1` the magnetization
has a right limit `m_sp(y)` at zero field, and
`lim_{n → ∞} √n m_n(y) = lim_{N → ∞} √N [ψ^{[N]}(y, 0) - ψ_3D(y, 0)] = m_sp(y)/√π`
(eq:moment-amplitude), `m_n(y) = 2 ξ₀^n B_n(y)`. -/
theorem zero_field_remainder (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * moment n y) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (truncatedPressure N y 0 - pressure3D y 0)) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hlim := Ising3D.exAG_mag_tendsto (Ising3D.p2F_K y) hK
  rw [← chP_aux_magnetization_eq y hy0 hy1] at hlim
  have hsp : spontaneousMag y = Ising3D.spontaneousMagnetization (Ising3D.p2F_K y) :=
    hlim.limUnder_eq
  obtain ⟨h1, h2⟩ := Ising3D.p2F_zero_field_remainder_y y ⟨hy0, hy1⟩
  rw [hsp]
  refine ⟨hlim, h1.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [moment, ch_Bval_eq n hn]
  · refine h2.congr fun N ↦ ?_
    rw [chP_aux_truncatedPressure_eq, ch_pressure3D_eq y hy0 hy1 0, Ising3D.p2F_psi3D]

end IsingGalois
