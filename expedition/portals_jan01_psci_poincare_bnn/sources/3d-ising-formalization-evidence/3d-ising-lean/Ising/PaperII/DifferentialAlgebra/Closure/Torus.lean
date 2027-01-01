import Ising.PaperII.DifferentialAlgebra.Closure.Germ

set_option autoImplicit false

/-!
# Torus integrals of functions holomorphic near the torus (stage P2R)

Auxiliary file for the analytic convention of App. I l.341-354: "in the analytic case we use
single-valued branches holomorphic jointly in the parameter and the angular variables near the
fixed torus"; "both conventions permit differentiation with respect to `ξ` and integration by parts
in each angular variable".

A point of `ℂ^{1+m}` is a function `x : Option (Fin m) → ℂ`: `x none` is the parameter `ξ`,
`x (some j)` the angular variable `z_j`.

* `p2R_nbhd c ε m`: the neighbourhood `|ξ - c| < ε`, `1 - ε < |z_j| < 1 + ε` of `{c} × 𝕋^m`; it is
  open and connected. Every neighbourhood of the compact set `{c} × 𝕋^m` contains one of these.
* `p2R_pt ξ θ`: the point `(ξ, e^{iθ_1}, …, e^{iθ_m})`.
* `p2R_resInt F ξ = (2π)^{-m} ∫_{[0,2π]^m} F(ξ, e^{iθ}) e^{iθ_1} ⋯ e^{iθ_m} dθ`, the iterated
  contour integral `∮ F dz_1/(2πi) ⋯ dz_m/(2πi)` over `𝕋^m`: the residue `Res_z F`.
* `p2R_resInt_hasDerivAt`: differentiation with respect to `ξ` under the integral.
* `p2R_resInt_dz`: the integral of a `z_j`-derivative is zero.
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

variable {m : ℕ}

/-! ## The neighbourhood of the torus -/

/-- The neighbourhood `{|ξ - c| < ε, 1 - ε < |z_j| < 1 + ε}` of `{c} × 𝕋^m`. -/
def p2R_nbhd (c : ℂ) (ε : ℝ) (m : ℕ) : Set (Option (Fin m) → ℂ) :=
  Set.pi Set.univ fun o ↦ o.elim (Metric.ball c ε) fun _ ↦ {z | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}

/-- Membership in the neighbourhood. -/
theorem p2R_mem_nbhd {c : ℂ} {ε : ℝ} {x : Option (Fin m) → ℂ} :
    x ∈ p2R_nbhd c ε m ↔ x none ∈ Metric.ball c ε ∧
      ∀ j, 1 - ε < ‖x (some j)‖ ∧ ‖x (some j)‖ < 1 + ε := by
  rw [p2R_nbhd, Set.mem_univ_pi]
  constructor
  · exact fun h ↦ ⟨h none, fun j ↦ h (some j)⟩
  · rintro ⟨h1, h2⟩ (_ | j)
    · exact h1
    · exact h2 j

/-- The neighbourhood is open. -/
theorem p2R_isOpen_nbhd (c : ℂ) (ε : ℝ) (m : ℕ) : IsOpen (p2R_nbhd c ε m) := by
  refine isOpen_set_pi Set.finite_univ ?_
  rintro (_ | j) -
  · exact Metric.isOpen_ball
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

/-- An annulus `0 < 1 - ε < |z| < 1 + ε` is connected: it is the image of a strip under the
exponential function. -/
theorem p2R_annulus_preconnected {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsPreconnected {z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε} := by
  have hset : {z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε} =
      Complex.exp '' (Complex.re ⁻¹' Set.Ioo (Real.log (1 - ε)) (Real.log (1 + ε))) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨h2, h3⟩
      have hz : 0 < ‖z‖ := lt_trans (by linarith) h2
      refine ⟨Complex.log z, ?_, Complex.exp_log (norm_pos_iff.mp hz)⟩
      rw [Complex.log_re]
      exact ⟨Real.log_lt_log (by linarith) h2, Real.log_lt_log hz h3⟩
    · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
      change 1 - ε < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1 + ε
      rw [Complex.norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp (by linarith)).mp h2,
        (Real.lt_log_iff_exp_lt (by linarith)).mp h3⟩
  rw [hset]
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  exact ((convex_Ioo _ _).is_linear_preimage Complex.reLm.isLinear).isPreconnected

/-- The neighbourhood is connected. -/
theorem p2R_nbhd_preconnected (c : ℂ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    IsPreconnected (p2R_nbhd c ε m) := by
  refine isPreconnected_univ_pi ?_
  rintro (_ | j)
  · exact (convex_ball c ε).isPreconnected
  · exact p2R_annulus_preconnected h0 h1

/-! ## Points of the torus -/

/-- The point `(ξ, e^{iθ_1}, …, e^{iθ_m})`. -/
def p2R_pt (ξ : ℂ) (θ : Fin m → ℝ) : Option (Fin m) → ℂ :=
  fun o ↦ o.elim ξ fun j ↦ Complex.exp (θ j * Complex.I)

/-- The points of the torus over `ξ` lie in the neighbourhood. -/
theorem p2R_pt_mem {c ξ : ℂ} {ε : ℝ} (h0 : 0 < ε) (hξ : ξ ∈ Metric.ball c ε) (θ : Fin m → ℝ) :
    p2R_pt ξ θ ∈ p2R_nbhd c ε m := by
  refine p2R_mem_nbhd.mpr ⟨hξ, fun j ↦ ?_⟩
  have h1 : ‖p2R_pt ξ θ (some j)‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ j)
  rw [h1]
  constructor <;> linarith

/-- The point depends continuously on `ξ` and `θ`. -/
theorem p2R_continuous_pt : Continuous fun p : ℂ × (Fin m → ℝ) ↦ p2R_pt p.1 p.2 := by
  refine continuous_pi ?_
  rintro (_ | j)
  · exact continuous_fst
  · change Continuous fun p : ℂ × (Fin m → ℝ) ↦ Complex.exp (p.2 j * Complex.I)
    fun_prop

/-- The weight `e^{iθ_1} ⋯ e^{iθ_m}`. -/
def p2R_wt (θ : Fin m → ℝ) : ℂ := ∏ j, Complex.exp (θ j * Complex.I)

/-- The weight is continuous. -/
theorem p2R_continuous_wt : Continuous (p2R_wt : (Fin m → ℝ) → ℂ) := by
  unfold p2R_wt
  fun_prop

/-- The cube `[0, 2π]^m`. -/
def p2R_cube (m : ℕ) : Set (Fin m → ℝ) := Set.Icc 0 fun _ ↦ 2 * Real.pi

/-- **The residue `Res_z F` at the parameter `ξ`**:
`(2π)^{-m} ∫_{[0,2π]^m} F(ξ, e^{iθ}) ∏_j e^{iθ_j} dθ`. With `dz_j/(2πi) = e^{iθ_j} dθ_j/(2π)` this
is the integral of `F` over `𝕋^m` with respect to `∏_j dz_j/(2πi)`. -/
def p2R_resInt (F : (Option (Fin m) → ℂ) → ℂ) (ξ : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ m * ∫ θ in p2R_cube m, F (p2R_pt ξ θ) * p2R_wt θ

variable {c : ℂ} {ε : ℝ}

/-- The integrand is continuous in `θ`. -/
theorem p2R_integrand_continuous (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : ContinuousOn F (p2R_nbhd c ε m)) {ξ : ℂ} (hξ : ξ ∈ Metric.ball c ε) :
    Continuous fun θ : Fin m → ℝ ↦ F (p2R_pt ξ θ) * p2R_wt θ := by
  refine Continuous.mul ?_ p2R_continuous_wt
  exact hF.comp_continuous (p2R_continuous_pt.comp (Continuous.prodMk_right ξ))
    fun θ ↦ p2R_pt_mem h0 hξ θ

/-- The integrand is integrable. -/
theorem p2R_integrand_integrable (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : ContinuousOn F (p2R_nbhd c ε m)) {ξ : ℂ} (hξ : ξ ∈ Metric.ball c ε) :
    IntegrableOn (fun θ : Fin m → ℝ ↦ F (p2R_pt ξ θ) * p2R_wt θ) (p2R_cube m) :=
  (p2R_integrand_continuous h0 hF hξ).continuousOn.integrableOn_compact isCompact_Icc

/-- **Differentiation with respect to `ξ` under the torus integral.** -/
theorem p2R_resInt_hasDerivAt (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) {ξ : ℂ} (hξ : ξ ∈ Metric.ball c ε) :
    HasDerivAt (p2R_resInt F) (p2R_resInt (fun x ↦ fderiv ℂ F x (Pi.single none 1)) ξ) ξ := by
  set F' : (Option (Fin m) → ℂ) → ℂ := fun x ↦ fderiv ℂ F x (Pi.single none 1) with hF'
  have hF'a : ContinuousOn F' (p2R_nbhd c ε m) := fun x hx ↦
    (((hF.fderiv x hx).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  -- a compact neighbourhood of `ξ`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_ball.mem_nhds hξ |> Metric.nhds_basis_closedBall.mem_iff.mp
  have hcomp : IsCompact (Metric.closedBall ξ r ×ˢ p2R_cube m) :=
    (isCompact_closedBall ξ r).prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℂ × (Fin m → ℝ) ↦ F' (p2R_pt p.1 p.2) * p2R_wt p.2)
      (Metric.closedBall ξ r ×ˢ p2R_cube m) := by
    refine ContinuousOn.mul ?_ (p2R_continuous_wt.comp continuous_snd).continuousOn
    exact hF'a.comp p2R_continuous_pt.continuousOn fun p hp ↦ p2R_pt_mem h0 (hball hp.1) p.2
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (p2R_cube m)) (F := fun ζ θ ↦ F (p2R_pt ζ θ) * p2R_wt θ)
    (F' := fun ζ θ ↦ F' (p2R_pt ζ θ) * p2R_wt θ) (x₀ := ξ) (s := Metric.closedBall ξ r)
    (bound := fun _ ↦ B) (Metric.closedBall_mem_nhds ξ hr) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hderiv.2.const_mul _
  · filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with ζ hζ
    exact (p2R_integrand_continuous h0 hF.continuousOn hζ).aestronglyMeasurable
  · exact p2R_integrand_integrable h0 hF.continuousOn hξ
  · exact (p2R_integrand_continuous h0 hF'a hξ).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun θ hθ ζ hζ ↦ ?_)
    exact hB (ζ, θ) ⟨hζ, hθ⟩
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  · refine Eventually.of_forall fun θ ζ hζ ↦ HasDerivAt.mul_const ?_ _
    have h1 : HasFDerivAt F (fderiv ℂ F (p2R_pt ζ θ)) (p2R_pt ζ θ) :=
      (hF _ (p2R_pt_mem h0 (hball hζ) θ)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ p2R_pt z θ) (Pi.single none 1) ζ := by
      refine hasDerivAt_pi.mpr ?_
      rintro (_ | j)
      · rw [Pi.single_eq_same]
        exact hasDerivAt_id ζ
      · rw [Pi.single_eq_of_ne (Option.some_ne_none j)]
        exact hasDerivAt_const ζ _
    exact h1.comp_hasDerivAt ζ h2

/-- The residue is a holomorphic function of the parameter. -/
theorem p2R_resInt_analytic (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) :
    AnalyticOnNhd ℂ (p2R_resInt F) (Metric.ball c ε) := by
  refine DifferentiableOn.analyticOnNhd (fun ξ hξ ↦ ?_) Metric.isOpen_ball
  exact (p2R_resInt_hasDerivAt h0 hF hξ).differentiableAt.differentiableWithinAt

/-- The residue is additive. -/
theorem p2R_resInt_add (h0 : 0 < ε) {F G : (Option (Fin m) → ℂ) → ℂ}
    (hF : ContinuousOn F (p2R_nbhd c ε m)) (hG : ContinuousOn G (p2R_nbhd c ε m)) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball c ε) :
    p2R_resInt (fun x ↦ F x + G x) ξ = p2R_resInt F ξ + p2R_resInt G ξ := by
  rw [p2R_resInt, p2R_resInt, p2R_resInt, ← mul_add,
    ← integral_add (p2R_integrand_integrable h0 hF hξ) (p2R_integrand_integrable h0 hG hξ)]
  congr 2
  funext θ
  ring

/-- Functions of `ξ` come out of the integral. -/
theorem p2R_resInt_mul (a : ℂ → ℂ) (F : (Option (Fin m) → ℂ) → ℂ) (ξ : ℂ) :
    p2R_resInt (fun x ↦ a (x none) * F x) ξ = a ξ * p2R_resInt F ξ := by
  rw [p2R_resInt, p2R_resInt, mul_left_comm, ← integral_const_mul (a ξ)]
  congr 2
  funext θ
  change a ξ * F (p2R_pt ξ θ) * p2R_wt θ = _
  ring

/-- The residue at `ξ` depends only on the values on the torus over `ξ`. -/
theorem p2R_resInt_congr (h0 : 0 < ε) {F G : (Option (Fin m) → ℂ) → ℂ}
    (h : Set.EqOn F G (p2R_nbhd c ε m)) {ξ : ℂ} (hξ : ξ ∈ Metric.ball c ε) :
    p2R_resInt F ξ = p2R_resInt G ξ := by
  rw [p2R_resInt, p2R_resInt]
  congr 2
  funext θ
  rw [h (p2R_pt_mem h0 hξ θ)]

/-- The point `(ξ, e^{iθ})` moves with velocity `i e^{iθ_j}` in the direction of `z_j` when `θ_j` is
varied. -/
theorem p2R_pt_hasDerivAt (ξ : ℂ) (θ : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ p2R_pt ξ (θ + t • Pi.single j 1))
      (Pi.single (some j) (Complex.exp (θ j * Complex.I) * Complex.I)) 0 := by
  classical
  refine hasDerivAt_pi.mpr ?_
  rintro (_ | k)
  · rw [Pi.single_eq_of_ne (Option.some_ne_none j).symm]
    exact hasDerivAt_const 0 ξ
  · change HasDerivAt (fun t : ℝ ↦ Complex.exp (((θ + t • Pi.single j 1 : Fin m → ℝ) k : ℝ) *
      Complex.I)) _ 0
    by_cases hk : k = j
    · subst hk
      rw [Pi.single_eq_same]
      have h1 : HasDerivAt (fun t : ℝ ↦ ((θ + t • Pi.single k 1 : Fin m → ℝ) k : ℝ)) 1 0 := by
        have h2 : (fun t : ℝ ↦ ((θ + t • Pi.single k 1 : Fin m → ℝ) k : ℝ)) =
            fun t ↦ θ k + t := by
          funext t
          simp
        rw [h2]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ k)
      have h3 := (h1.ofReal_comp.mul_const Complex.I).cexp
      simpa using h3
    · have hne : (some k : Option (Fin m)) ≠ some j := fun h ↦ hk (Option.some_injective _ h)
      rw [Pi.single_eq_of_ne hne]
      have h1 : (fun t : ℝ ↦ Complex.exp (((θ + t • Pi.single j 1 : Fin m → ℝ) k : ℝ) *
          Complex.I)) = fun _ ↦ Complex.exp (θ k * Complex.I) := by
        funext t
        simp [Pi.single_eq_of_ne hk]
      rw [h1]
      exact hasDerivAt_const 0 _

/-- The weight without its `j`-th factor. -/
def p2R_wtj (j : Fin m) (θ : Fin m → ℝ) : ℂ :=
  ∏ k ∈ Finset.univ.erase j, Complex.exp (θ k * Complex.I)

/-- The weight without its `j`-th factor does not depend on `θ_j`. -/
theorem p2R_wtj_congr (j : Fin m) {θ θ' : Fin m → ℝ} (h : ∀ k, k ≠ j → θ k = θ' k) :
    p2R_wtj j θ = p2R_wtj j θ' :=
  Finset.prod_congr rfl fun k hk ↦ by rw [h k (Finset.ne_of_mem_erase hk)]

/-- The weight is its `j`-th factor times the rest. -/
theorem p2R_wt_eq (j : Fin m) (θ : Fin m → ℝ) :
    p2R_wt θ = Complex.exp (θ j * Complex.I) * p2R_wtj j θ :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

/-- The angular primitive `F(ξ, e^{iθ}) ∏_{k ≠ j} e^{iθ_k}`. -/
def p2R_angPrim (F : (Option (Fin m) → ℂ) → ℂ) (ξ : ℂ) (j : Fin m) (θ : Fin m → ℝ) : ℂ :=
  F (p2R_pt ξ θ) * p2R_wtj j θ

/-- The angular primitive is differentiable. -/
theorem p2R_angPrim_differentiable (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (j : Fin m) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball c ε) : Differentiable ℝ (p2R_angPrim F ξ j) := by
  have hptd : Differentiable ℝ fun θ : Fin m → ℝ ↦ p2R_pt ξ θ := by
    refine differentiable_pi.mpr ?_
    rintro (_ | k)
    · exact differentiable_const ξ
    · change Differentiable ℝ fun θ : Fin m → ℝ ↦ Complex.exp (θ k * Complex.I)
      fun_prop
  have hwd : Differentiable ℝ (p2R_wtj j : (Fin m → ℝ) → ℂ) := by
    unfold p2R_wtj
    fun_prop
  intro θ
  have h1 : DifferentiableAt ℝ F (p2R_pt ξ θ) :=
    (hF _ (p2R_pt_mem h0 hξ θ)).differentiableAt.restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (fun θ : Fin m → ℝ ↦ F (p2R_pt ξ θ)) θ :=
    DifferentiableAt.comp θ h1 (hptd θ)
  exact h2.mul (hwd θ)

/-- The derivative of `F(ξ, e^{iθ})` with respect to `θ_j` is `i e^{iθ_j} ∂_{z_j} F`. -/
theorem p2R_angle_hasDerivAt (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (j : Fin m) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball c ε) (θ : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (p2R_pt ξ (θ + t • Pi.single j 1)))
      (Complex.exp (θ j * Complex.I) * Complex.I *
        fderiv ℂ F (p2R_pt ξ θ) (Pi.single (some j) 1)) 0 := by
  classical
  have h4 : HasFDerivAt F ((fderiv ℂ F (p2R_pt ξ θ)).restrictScalars ℝ) (p2R_pt ξ θ) :=
    ((hF _ (p2R_pt_mem h0 hξ θ)).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hz : p2R_pt ξ (θ + (0 : ℝ) • Pi.single j 1) = p2R_pt ξ θ := by rw [zero_smul, add_zero]
  have h5 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (p2R_pt_hasDerivAt ξ θ j) hz.symm
  have h6 : (Pi.single (some j) (Complex.exp (θ j * Complex.I) * Complex.I) :
      Option (Fin m) → ℂ) =
        (Complex.exp (θ j * Complex.I) * Complex.I) • Pi.single (some j) 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h7 : ((fderiv ℂ F (p2R_pt ξ θ)).restrictScalars ℝ)
      (Pi.single (some j) (Complex.exp (θ j * Complex.I) * Complex.I)) =
        Complex.exp (θ j * Complex.I) * Complex.I *
          fderiv ℂ F (p2R_pt ξ θ) (Pi.single (some j) 1) := by
    rw [h6]
    exact (fderiv ℂ F (p2R_pt ξ θ)).map_smul _ _
  rw [h7] at h5
  exact h5

/-- The `θ_j`-derivative of the angular primitive is `i` times the integrand of the residue of
`∂_{z_j} F`. -/
theorem p2R_angPrim_fderiv (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (j : Fin m) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball c ε) (θ : Fin m → ℝ) :
    fderiv ℝ (p2R_angPrim F ξ j) θ (Pi.single j 1) =
      Complex.I * (fderiv ℂ F (p2R_pt ξ θ) (Pi.single (some j) 1) * p2R_wt θ) := by
  classical
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • (Pi.single j 1 : Fin m → ℝ))
      (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin m → ℝ)).const_add θ
  have hz : θ + (0 : ℝ) • (Pi.single j 1 : Fin m → ℝ) = θ := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun t : ℝ ↦ p2R_angPrim F ξ j (θ + t • Pi.single j 1))
      (fderiv ℝ (p2R_angPrim F ξ j) θ (Pi.single j 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (p2R_angPrim_differentiable h0 hF j hξ θ).hasFDerivAt hline hz.symm
  have h3 := (p2R_angle_hasDerivAt h0 hF j hξ θ).mul_const (p2R_wtj j θ)
  have h5 : (fun t : ℝ ↦ p2R_angPrim F ξ j (θ + t • Pi.single j 1)) =
      fun t : ℝ ↦ F (p2R_pt ξ (θ + t • Pi.single j 1)) * p2R_wtj j θ := by
    funext t
    rw [p2R_angPrim]
    congr 1
    refine p2R_wtj_congr j fun k hk ↦ ?_
    simp [Pi.single_eq_of_ne hk]
  rw [h5] at h1
  rw [h1.unique h3, p2R_wt_eq j]
  ring

/-- **Integration by parts in an angular variable**: the torus integral of `∂_{z_j} F` with respect
to `∏ dz_k/(2πi)` is zero. -/
theorem p2R_resInt_dz (h0 : 0 < ε) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (j : Fin m) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball c ε) :
    p2R_resInt (fun x ↦ fderiv ℂ F x (Pi.single (some j) 1)) ξ = 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := j.pos; omega⟩
  set F' : (Option (Fin (n + 1)) → ℂ) → ℂ := fun x ↦ fderiv ℂ F x (Pi.single (some j) 1) with hF'
  have hF'a : ContinuousOn F' (p2R_nbhd c ε (n + 1)) := fun x hx ↦
    (((hF.fderiv x hx).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  set G : (Fin (n + 1) → ℝ) → ℂ := p2R_angPrim F ξ j with hG
  have hGd : Differentiable ℝ G := p2R_angPrim_differentiable h0 hF j hξ
  have hder : ∀ θ, fderiv ℝ G θ (Pi.single j 1) = Complex.I * (F' (p2R_pt ξ θ) * p2R_wt θ) :=
    p2R_angPrim_fderiv h0 hF j hξ
  -- the divergence theorem on the cube
  have hpi : (0 : Fin (n + 1) → ℝ) ≤ fun _ ↦ 2 * Real.pi := fun _ ↦ by
    change (0 : ℝ) ≤ 2 * Real.pi
    positivity
  have hsum : ∀ θ, ∑ i, (if i = j then fderiv ℝ G θ else 0 :
      (Fin (n + 1) → ℝ) →L[ℝ] ℂ) (Pi.single i 1) = Complex.I * (F' (p2R_pt ξ θ) * p2R_wt θ) := by
    intro θ
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      exact hder θ
    · intro i _ hij
      simp only [hij, ↓reduceIte, zero_apply]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' 0 (fun _ ↦ 2 * Real.pi) hpi
    (fun i θ ↦ if i = j then G θ else 0)
    (fun i θ ↦ if i = j then fderiv ℝ G θ else 0) ∅ Set.countable_empty
    (fun i ↦ by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact hGd.continuous.continuousOn
      · simp only [hij, ↓reduceIte]
        exact continuousOn_const)
    (fun θ _ i ↦ by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact (hGd θ).hasFDerivAt
      · simp only [hij, ↓reduceIte]
        exact hasFDerivAt_const 0 θ)
    (by
      simp only [hsum]
      exact ((p2R_integrand_continuous h0 hF'a hξ).const_mul Complex.I
        |>.continuousOn).integrableOn_compact isCompact_Icc)
  simp only [hsum] at hdiv
  -- opposite faces cancel by periodicity
  have hfaces : ∀ (i : Fin (n + 1)) (x : Fin n → ℝ),
      (if i = j then G (i.insertNth (2 * Real.pi) x) else 0) =
        if i = j then G (i.insertNth ((0 : Fin (n + 1) → ℝ) i) x) else 0 := by
    intro i x
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.zero_apply]
      have h1 : p2R_pt ξ (i.insertNth (2 * Real.pi) x) = p2R_pt ξ (i.insertNth (0 : ℝ) x) := by
        funext o
        rcases o with _ | k
        · rfl
        · change Complex.exp (((i.insertNth (2 * Real.pi) x : Fin (n + 1) → ℝ) k : ℝ) *
            Complex.I) = Complex.exp (((i.insertNth (0 : ℝ) x : Fin (n + 1) → ℝ) k : ℝ) * Complex.I)
          refine Fin.succAboveCases i ?_ (fun l ↦ ?_) k
          · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            push_cast
            rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
          · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      have h2 : p2R_wtj i (i.insertNth (2 * Real.pi) x) = p2R_wtj i (i.insertNth (0 : ℝ) x) := by
        refine p2R_wtj_congr i fun k hk ↦ ?_
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [hG, p2R_angPrim, p2R_angPrim, h1, h2]
    · simp only [hij, ↓reduceIte]
  simp only [hfaces, sub_self, Finset.sum_const_zero] at hdiv
  rw [integral_const_mul] at hdiv
  have h7 := (mul_eq_zero.mp hdiv).resolve_left Complex.I_ne_zero
  rw [p2R_resInt]
  exact (congrArg _ h7).trans (mul_zero _)

end

end Ising3D
