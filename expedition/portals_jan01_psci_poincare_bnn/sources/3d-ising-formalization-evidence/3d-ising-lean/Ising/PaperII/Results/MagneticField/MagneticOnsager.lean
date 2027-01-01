import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.MagneticField.Classes
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.DifferentialAlgebra.Closure.Analytic
import Ising.PaperII.DifferentialAlgebra.Identifications.Analytic

set_option autoImplicit false

/-!
# Paper II challenge: C72 to C74 (section 6: the magnetic Onsager exclusion)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## Helpers: polynomial conventions and real derivatives -/

/-- Evaluating `P ∈ ℂ[Option S]` with the variable `none` at `z` is evaluating its image in
`ℂ[X][S]` with `X = z`. -/
theorem chMO_aux_eval_optionEquivRight {S : Type*} (z : ℂ) (v : S → ℂ)
    (P : MvPolynomial (Option S) ℂ) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom z) v (MvPolynomial.optionEquivRight ℂ S P) =
      MvPolynomial.eval (fun o ↦ o.elim z v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, MvPolynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp
    | some i => simp

/-- The derivative of a real function, read in `ℂ`. -/
theorem chMO_aux_deriv_ofReal (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t : ℝ ↦ (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have h2 : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (f t : ℂ)) x := by
      intro h3
      apply hf
      have h4 := Complex.reCLM.differentiableAt.comp x h3
      have h5 : (Complex.reCLM ∘ fun t : ℝ ↦ (f t : ℂ)) = f := by
        funext t
        simp
      rwa [h5] at h4
    rw [deriv_zero_of_not_differentiableAt h2, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

/-- The iterated derivatives of a real function, read in `ℂ`. -/
theorem chMO_aux_iteratedDeriv_ofReal (f : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k with
  | zero =>
    funext t
    simp
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, chMO_aux_deriv_ofReal]

/-- A D-finite real function is differentially algebraic. -/
theorem chMO_aux_diffAlg_of_dFinite {I : Set ℝ} {g : ℝ → ℝ} (h : IsDFiniteOnReal I g) :
    IsDiffAlgOnReal I g := by
  obtain ⟨r, p, hp0, hp⟩ := h
  set P' : MvPolynomial (Fin (r + 1)) ℂ[X] := ∑ j, MvPolynomial.C (p j) * MvPolynomial.X j
    with hP'def
  have hP' : P' ≠ 0 := by
    intro h0
    apply hp0
    funext j
    have h1 := congrArg (fun q ↦ q.coeff (Finsupp.single j 1)) h0
    simpa [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj] using h1
  refine ⟨r, (MvPolynomial.optionEquivRight ℂ _).symm P', fun h0 ↦ hP' ?_, fun x hx ↦ ?_⟩
  · rw [← (MvPolynomial.optionEquivRight ℂ _).apply_symm_apply P', h0, map_zero]
  · rw [← chMO_aux_eval_optionEquivRight, AlgEquiv.apply_symm_apply]
    simpa [P', MvPolynomial.eval₂_sum] using hp x hx

/-- A real differential equation on an open set gives a differentially algebraic germ of any
function analytic on the set that agrees with the real function there. -/
theorem chMO_aux_germ_DA_of_real {J : Set ℝ} (hJ : IsOpen J) {c : ℝ} (hc : c ∈ J)
    {F : ℂ → ℂ} (hF : ∀ x ∈ J, AnalyticAt ℂ F x) {g : ℝ → ℝ}
    (hg : ∀ x ∈ J, ((g x : ℝ) : ℂ) = F x) (hDA : IsDiffAlgOnReal J g) :
    Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ (c : ℂ)) (Ising3D.p2R_germAt c F) := by
  obtain ⟨r, P, hP0, hP⟩ := hDA
  have hder := Ising3D.p2R_iteratedDeriv_real hJ hF (h := fun x : ℝ ↦ (g x : ℂ)) hg
  refine Ising3D.p2R_ADE_germ (hF c hc) (MvPolynomial.optionEquivRight ℂ _ P)
    (fun h0 ↦ hP0 ((MvPolynomial.optionEquivRight ℂ _).injective (h0.trans (map_zero _).symm)))
    (Ising3D.p2R_frequently_real hJ hc fun x hx ↦ ?_)
  rw [Ising3D.p2R_ADEval, chMO_aux_eval_optionEquivRight, ← hP x hx]
  refine congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun o ↦ ?_)
  cases o with
  | none => rfl
  | some j =>
    simp only [Option.elim]
    rw [← hder j x hx, chMO_aux_iteratedDeriv_ofReal]

/-! ## Helpers: the pressure in the magnetic coordinate -/

/-- The pressure as a function of a complex `ξ` near `(0, ξ₀)`:
`log 2 + ½ log(ξ₀/ξ) - ¾ log y - 𝓕(ξ, y)`. -/
def chMO_aux_E (y : ℝ) (z : ℂ) : ℂ :=
  Ising3D.p2R_elementaryC y z - Ising3D.p2R_sum (Ising3D.p2Q_calF ℂ (y : ℂ)) z

/-- The complex coordinate `ξ(w) = ξ₀ / cosh² w`. -/
def chMO_aux_Xi (y : ℝ) (w : ℂ) : ℂ := (((1 - y) / 4 : ℝ) : ℂ) / Complex.cosh w ^ 2

/-- Its derivative `-2 ξ₀ sinh w / cosh³ w`. -/
def chMO_aux_dXi (y : ℝ) (w : ℂ) : ℂ :=
  -(2 * (((1 - y) / 4 : ℝ) : ℂ) * Complex.sinh w) / Complex.cosh w ^ 3

/-- On the real axis `ξ(h)` is `xiOf y h`. -/
theorem chMO_aux_Xi_ofReal (y h : ℝ) : chMO_aux_Xi y h = ((xiOf y h : ℝ) : ℂ) := by
  rw [chMO_aux_Xi, xiOf, ← Complex.ofReal_cosh]
  push_cast
  ring

/-- The derivative of `ξ(w)`. -/
theorem chMO_aux_Xi_hasDerivAt (y : ℝ) {w : ℂ} (hw : Complex.cosh w ≠ 0) :
    HasDerivAt (chMO_aux_Xi y) (chMO_aux_dXi y w) w := by
  have h2 := (hasDerivAt_const w (((1 - y) / 4 : ℝ) : ℂ)).div
    ((Complex.hasDerivAt_cosh w).pow 2) (pow_ne_zero 2 hw)
  convert h2 using 1
  · funext v
    simp only [chMO_aux_Xi, Pi.div_apply, Pi.pow_apply]
  · simp only [chMO_aux_dXi, Pi.pow_apply]
    field_simp
    ring

/-- `ξ(w)` is analytic where `cosh w ≠ 0`. -/
theorem chMO_aux_Xi_analytic (y : ℝ) {w : ℂ} (hw : Complex.cosh w ≠ 0) :
    AnalyticAt ℂ (chMO_aux_Xi y) w :=
  analyticAt_const.fun_div (Complex.analyticAt_cosh.fun_pow 2) (pow_ne_zero 2 hw)

/-- `ξ'(w)² ξ₀ = 4 ξ(w)² (ξ₀ - ξ(w))`. -/
theorem chMO_aux_dXi_sq (y : ℝ) {w : ℂ} (hw : Complex.cosh w ≠ 0) :
    chMO_aux_dXi y w ^ 2 * (((1 - y) / 4 : ℝ) : ℂ) =
      4 * chMO_aux_Xi y w ^ 2 * ((((1 - y) / 4 : ℝ) : ℂ) - chMO_aux_Xi y w) := by
  have hs : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := by
    have := Complex.cosh_sq_sub_sinh_sq w
    linear_combination -this
  rw [chMO_aux_dXi, chMO_aux_Xi]
  field_simp
  rw [hs]
  ring

/-- For real `h ≠ 0`, `ξ'(h) ≠ 0`. -/
theorem chMO_aux_dXi_ne_zero {y : ℝ} (h1 : y < 1) {h : ℝ} (hh : h ≠ 0) :
    chMO_aux_dXi y h ≠ 0 := by
  have hc : Complex.cosh h ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos h).ne'
  have hs : Complex.sinh h ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (by rwa [Ne, Real.sinh_eq_zero])
  have hy : (((1 - y) / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [chMO_aux_dXi]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hy) hs))
    (pow_ne_zero 3 hc)

/-- `cosh h ≠ 0` for real `h`. -/
theorem chMO_aux_cosh_ne_zero (h : ℝ) : Complex.cosh h ≠ 0 := by
  rw [← Complex.ofReal_cosh]
  exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos h).ne'

/-- `E` is analytic at the points of `(0, ξ₀)`. -/
theorem chMO_aux_E_analytic {y : ℝ} (h0 : 0 < y) (h1 : y < 1) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo 0 ((1 - y) / 4)) : AnalyticAt ℂ (chMO_aux_E y) ξ :=
  (Ising3D.p2R_elementaryC_analytic y hξ.1).1.sub
    ((Ising3D.p2R_physical_holomorphic h0 h1 _ (Set.mem_insert _ _)).1 _
      (Ising3D.p2R_ofReal_mem_ball hξ))

/-- At transcendental `y`, the germ of `E` at a point of `(0, ξ₀)` is not differentially
algebraic. -/
theorem chMO_aux_E_not_DA {y : ℝ} (h0 : 0 < y) (h1 : y < 1) (hy : Transcendental ℚ y) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo 0 ((1 - y) / 4)) :
    ¬ Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ (ξ : ℂ)) (Ising3D.p2R_germAt ξ (chMO_aux_E y)) := by
  intro h
  have hFmem : Ising3D.p2Q_calF ℂ (y : ℂ) ∈
      ({Ising3D.p2Q_calF ℂ (y : ℂ), Ising3D.p2Q_calB ℂ (y : ℂ)} : Set ℂ⟦X⟧) :=
    Set.mem_insert _ _
  obtain ⟨hana, -, -⟩ := Ising3D.p2R_physical_holomorphic h0 h1 _ hFmem
  have hb := Ising3D.p2R_ofReal_mem_ball hξ
  have hfc := hana _ hb
  have hec := (Ising3D.p2R_elementaryC_analytic y hξ.1).1
  refine Ising3D.p2R_physical_germ_transcendental h0 h1 hy _ hFmem ξ hb ?_
  have h2 : Ising3D.p2R_taylor ξ (chMO_aux_E y) = Ising3D.p2R_taylor ξ
      (Ising3D.p2R_elementaryC y) - Ising3D.p2R_taylor ξ
        (Ising3D.p2R_sum (Ising3D.p2Q_calF ℂ (y : ℂ))) :=
    Ising3D.p2R_taylor_sub hec hfc
  have h3 : Ising3D.p2R_germAt ξ (Ising3D.p2R_sum (Ising3D.p2Q_calF ℂ (y : ℂ))) =
      Ising3D.p2R_germAt ξ (Ising3D.p2R_elementaryC y) - Ising3D.p2R_germAt ξ (chMO_aux_E y) := by
    rw [Ising3D.p2R_germAt, Ising3D.p2R_germAt, Ising3D.p2R_germAt, h2, map_sub,
      sub_sub_cancel]
  rw [h3]
  exact Ising3D.p2R_DA_sub (Ising3D.p2R_rat_stable _)
    ((Ising3D.p2R_elementary_ADE h1).2 ξ hξ.1) h

/-- For a real field `h ≠ 0`, `ψ_3D(y, h) = E(ξ(h))` with `ξ(h) ∈ (0, ξ₀)`. -/
theorem chMO_aux_psi_eq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) {h : ℝ} (hh : h ≠ 0) :
    xiOf y h ∈ Set.Ioo 0 ((1 - y) / 4) ∧
      ((pressure3D y h : ℝ) : ℂ) = chMO_aux_E y ((xiOf y h : ℝ) : ℂ) := by
  obtain ⟨hmem, heq⟩ := (Ising3D.p2R_pressure_coordinate h0 h1).1 h hh
  have hx : xiOf y h = (1 - y) / 4 / Real.cosh h ^ 2 := by rw [xiOf, div_div]
  rw [hx]
  refine ⟨hmem, ?_⟩
  rw [chU_aux_psi h0 h1.le, heq, chMO_aux_E, Ising3D.p2R_elementaryC_ofReal h1 hmem.1]

/-- On `(0, ξ₀)`, `pressureXi y ξ = E(ξ)`. -/
theorem chMO_aux_pressureXi_eq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo 0 ((1 - y) / 4)) :
    ((pressureXi y ξ : ℝ) : ℂ) = chMO_aux_E y ξ := by
  have harg : 0 < (1 - y) / (4 * ξ) - 1 := by
    rw [sub_pos, one_lt_div (by linarith [hξ.1])]
    linarith [hξ.2]
  have hs : 0 < Real.sqrt ((1 - y) / (4 * ξ) - 1) := Real.sqrt_pos.mpr harg
  have hh : 0 < Real.arsinh (Real.sqrt ((1 - y) / (4 * ξ) - 1)) := Real.arsinh_pos_iff.mpr hs
  have hxi : xiOf y (Real.arsinh (Real.sqrt ((1 - y) / (4 * ξ) - 1))) = ξ := by
    rw [xiOf, Real.cosh_sq, Real.sinh_arsinh, Real.sq_sqrt harg.le, sub_add_cancel]
    have hξ0 : ξ ≠ 0 := hξ.1.ne'
    have hy : 1 - y ≠ 0 := by linarith
    field_simp
  rw [pressureXi, (chMO_aux_psi_eq h0 h1 hh.ne').2, hxi]

/-- The composite `E(ξ(w))` is analytic at real `h ≠ 0`. -/
theorem chMO_aux_G_analytic {y : ℝ} (h0 : 0 < y) (h1 : y < 1) {h : ℝ} (hh : h ≠ 0) :
    AnalyticAt ℂ (fun w ↦ chMO_aux_E y (chMO_aux_Xi y w)) h := by
  have hE := chMO_aux_E_analytic h0 h1 (chMO_aux_psi_eq h0 h1 hh).1
  rw [← chMO_aux_Xi_ofReal] at hE
  exact hE.comp (chMO_aux_Xi_analytic y (chMO_aux_cosh_ne_zero h))

/-! ## Helpers: the local inverse `h(ξ)` and the change of variables -/

/-- Near `ξ(h₀)`, `h₀ ≠ 0` real, the coordinate `ξ(w)` has an analytic local inverse `r` with
`r(ξ(h₀)) = h₀`. -/
theorem chMO_aux_inverse {y : ℝ} (h1 : y < 1) {h₀ : ℝ} (hh : h₀ ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r ((xiOf y h₀ : ℝ) : ℂ) ∧ r ((xiOf y h₀ : ℝ) : ℂ) = h₀ ∧
      ∀ᶠ z in 𝓝 ((xiOf y h₀ : ℝ) : ℂ), chMO_aux_Xi y (r z) = z := by
  have hXa : AnalyticAt ℂ (chMO_aux_Xi y) (h₀ : ℂ) :=
    chMO_aux_Xi_analytic y (chMO_aux_cosh_ne_zero h₀)
  have hd : deriv (chMO_aux_Xi y) h₀ ≠ 0 := by
    rw [(chMO_aux_Xi_hasDerivAt y (chMO_aux_cosh_ne_zero h₀)).deriv]
    exact chMO_aux_dXi_ne_zero h1 hh
  rw [← chMO_aux_Xi_ofReal]
  exact ⟨hXa.hasStrictDerivAt.localInverse _ _ _ hd, hXa.analyticAt_localInverse hd,
    HasStrictFDerivAt.localInverse_apply_image .., HasStrictDerivAt.eventually_right_inverse ..⟩

/-- The polynomial `4 ξ² (ξ₀ - ξ) Y₁² - ξ₀`. -/
def chMO_aux_invPoly (y : ℝ) : MvPolynomial (Fin 2) ℂ[X] :=
  MvPolynomial.C (4 * Polynomial.X ^ 2 * (Polynomial.C (((1 - y) / 4 : ℝ) : ℂ) - Polynomial.X)) *
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C (Polynomial.C (((1 - y) / 4 : ℝ) : ℂ))

/-- The local inverse is differentially algebraic: `4 ξ² (ξ₀ - ξ) r'(ξ)² = ξ₀`. -/
theorem chMO_aux_inverse_DA {y : ℝ} (h1 : y < 1) {ξc : ℂ} {r : ℂ → ℂ} (hr : AnalyticAt ℂ r ξc)
    (hcosh : Complex.cosh (r ξc) ≠ 0) (hinv : ∀ᶠ z in 𝓝 ξc, chMO_aux_Xi y (r z) = z) :
    Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ ξc) (Ising3D.p2R_germAt ξc r) := by
  have hy : (((1 - y) / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hP0 : chMO_aux_invPoly y ≠ 0 := by
    intro h
    have h2 := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℂ[X])) h
    simp only [chMO_aux_invPoly, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_eq_zero,
      Polynomial.C_eq_zero] at h2
    exact hy h2
  have hc : ∀ᶠ z in 𝓝 ξc, Complex.cosh (r z) ≠ 0 :=
    hr.continuousAt.eventually (Complex.continuous_cosh.continuousAt.eventually_ne hcosh)
  refine Ising3D.p2R_ADE_germ hr _ hP0 (Eventually.frequently ?_)
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [hr.eventually_analyticAt, hc, hinv.eventually_nhds, hinv] with z hza hzc hzn hz
  have hD : HasDerivAt (fun z ↦ chMO_aux_Xi y (r z)) (chMO_aux_dXi y (r z) * deriv r z) z :=
    (chMO_aux_Xi_hasDerivAt y hzc).comp z hza.differentiableAt.hasDerivAt
  have hI : HasDerivAt (fun z ↦ chMO_aux_Xi y (r z)) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq hzn
  have h3 := hD.unique hI
  have h4 := chMO_aux_dXi_sq y hzc
  rw [hz] at h4
  simp only [Ising3D.p2R_ADEval, chMO_aux_invPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_ofNat, Fin.val_one, iteratedDeriv_one]
  linear_combination (-(deriv r z) ^ 2) * h4 + ((((1 - y) / 4 : ℝ) : ℂ) *
    (chMO_aux_dXi y (r z) * deriv r z + 1)) * h3

/-- At transcendental `y` and real `h₀ ≠ 0`, the germ of `E(ξ(w))` at `h₀` is not differentially
algebraic over `ℂ(w)`: composing with the local inverse would make `E` differentially
algebraic. -/
theorem chMO_aux_comp_not_DA {y : ℝ} (h0 : 0 < y) (h1 : y < 1) (hy : Transcendental ℚ y)
    {h₀ : ℝ} (hh : h₀ ≠ 0) :
    ¬ Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ (h₀ : ℂ))
      (Ising3D.p2R_germAt h₀ fun w ↦ chMO_aux_E y (chMO_aux_Xi y w)) := by
  intro hG
  obtain ⟨r, hra, hr0, hrinv⟩ := chMO_aux_inverse h1 hh
  have hGa : AnalyticAt ℂ (fun w ↦ chMO_aux_E y (chMO_aux_Xi y w))
      (r ((xiOf y h₀ : ℝ) : ℂ)) := by
    rw [hr0]
    exact chMO_aux_G_analytic h0 h1 hh
  obtain ⟨φ, a', ha1, ha2, ha3⟩ := Ising3D.p2I_comp_germ hGa hra
  have hrDA := chMO_aux_inverse_DA h1 hra (by rw [hr0]; exact chMO_aux_cosh_ne_zero h₀) hrinv
  have haDA : Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ (r ((xiOf y h₀ : ℝ) : ℂ)))
      (a' : (Ising3D.p2R_laurent ℂ (r ((xiOf y h₀ : ℝ) : ℂ))).K) := by
    rw [ha1, hr0]
    exact hG
  have hDA := Ising3D.p2R_DA_comp φ a' haDA (by rw [ha2]; exact hrDA)
  rw [ha3] at hDA
  have heq : (fun z ↦ chMO_aux_E y (chMO_aux_Xi y (r z))) =ᶠ[𝓝 ((xiOf y h₀ : ℝ) : ℂ)]
      chMO_aux_E y := hrinv.mono fun z hz ↦ by simp only [hz]
  have hEq : Ising3D.p2R_germAt ((xiOf y h₀ : ℝ) : ℂ)
      (fun z ↦ chMO_aux_E y (chMO_aux_Xi y (r z))) =
        Ising3D.p2R_germAt ((xiOf y h₀ : ℝ) : ℂ) (chMO_aux_E y) :=
    congrArg (Ising3D.p2R_ofPS ℂ _) (Ising3D.p2R_taylor_congr heq)
  rw [hEq] at hDA
  exact chMO_aux_E_not_DA h0 h1 hy (chMO_aux_psi_eq h0 h1 hh).1 hDA

/-! ## Helpers: representations (eq:excluded-onsager) are differentially algebraic -/

/-- Under the hypotheses `ValidAt ξc`, the representation is analytic at `ξc` and its germ there
is differentially algebraic over `ℂ(ξ)`: `A` is, each logarithmic angular integral is D-finite,
and differential algebraicity is closed under sums and products. -/
theorem chMO_aux_onsager_DA {R : OnsagerData} {ξc : ℂ} (hR : R.ValidAt ξc) :
    AnalyticAt ℂ R.eval ξc ∧
      Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ ξc) (Ising3D.p2R_germAt ξc R.eval) := by
  obtain ⟨hA, ⟨r, Q, hQ0, hQ⟩, ε, h0, h1, hl⟩ := hR
  have hT : ∀ l, AnalyticAt ℂ (Ising3D.p2R_torusMean (R.m l) (R.Λ l)) ξc := fun l ↦
    Ising3D.p2R_torusMean_analytic h0 h1 (R.Λ l) (hl l).2.1
  let F : Ising3D.p2R_anAlg ξc :=
    ⟨R.A, hA⟩ + ∑ l, R.coef l • ⟨Ising3D.p2R_torusMean (R.m l) (R.Λ l), hT l⟩
  have hF : (F : ℂ → ℂ) = R.eval := by
    funext ξ
    let ev : Ising3D.p2R_anAlg ξc →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ : ℂ ↦ ℂ) ξ).comp (Ising3D.p2R_anAlg ξc).val
    have h2 : ev F = R.eval ξ := by
      rw [map_add, map_sum]
      exact congrArg (R.A ξ + ·) (Finset.sum_congr rfl fun l _ ↦ map_smul ev _ _)
    exact h2
  have hgerm : Ising3D.p2R_germAt ξc R.eval = Ising3D.p2R_germAt ξc R.A +
      ∑ l, R.coef l • Ising3D.p2R_germAt ξc (Ising3D.p2R_torusMean (R.m l) (R.Λ l)) := by
    rw [← hF]
    change Ising3D.p2R_ofPS ℂ ξc (Ising3D.p2R_taylorHom ξc F) = _
    rw [map_add, map_add, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul]
    rfl
  refine ⟨hF ▸ F.2, ?_⟩
  rw [hgerm]
  have hst := Ising3D.p2R_rat_stable (Ising3D.p2R_laurent ℂ ξc)
  refine Ising3D.p2R_DA_add hst ?_ ?_
  · refine Ising3D.p2R_ADE_germ hA (MvPolynomial.optionEquivRight ℂ _ Q)
      (fun h0 ↦ hQ0 ((MvPolynomial.optionEquivRight ℂ _).injective
        (h0.trans (map_zero _).symm))) (Eventually.frequently ?_)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hQ] with ξ hξ
    rw [Ising3D.p2R_ADEval, chMO_aux_eval_optionEquivRight, ← hξ]
  · refine Finset.sum_induction _ (Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ ξc))
      (fun f g hf hg ↦ Ising3D.p2R_DA_add hst hf hg) (Ising3D.p2R_DA_of_mem hst (zero_mem _))
      fun l _ ↦ ?_
    obtain ⟨hP, hΛ, hexp, Qa, hQa0, hQa⟩ := hl l
    rw [Algebra.smul_def, ← Ising3D.p2R_analytic_mean h0 h1 (R.Λ l) hΛ]
    exact Ising3D.p2R_DA_mul hst
      (Ising3D.p2R_DA_of_mem hst ((Ising3D.p2R_rat _).algebraMap_mem _))
      (Ising3D.p2R_DA_of_DFin (Ising3D.p2R_log_mean_dfinite _ _ _
        (Ising3D.p2R_algFun_analytic h0 h1 _ hP Qa hQa0 hQa)
        (Ising3D.p2R_isLog_of_exp h0 h1 _ _ hP hΛ hexp)))

/-- **C72 (Theorem `thm:magnetic-onsager`, first two paragraphs).** Fix `0 < y < 1`
transcendental over `ℚ`. On every nonempty open interval of fields of one sign the pressure is
differentially transcendental, hence non-holonomic, over `ℂ(h)`; on every nonempty open
subinterval of `(0, ξ₀)` the pressure is differentially transcendental, hence non-holonomic, over
`ℂ(ξ)`; and on an interval of fields of one sign no representation (eq:excluded-onsager), with
`A` differentially algebraic and `P_ℓ` algebraic, holomorphic branches near the tori over one
field value `c` of the interval, any `N` and any numbers `m_ℓ` of angles, gives the pressure. -/
theorem onsager_exclusion_fixed_temperature (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : Transcendental ℚ y) :
    (∀ a b : ℝ, a < b → (0 ≤ a ∨ b ≤ 0) →
      ¬ IsDiffAlgOnReal (Set.Ioo a b) (pressure3D y) ∧
        ¬ IsDFiniteOnReal (Set.Ioo a b) (pressure3D y)) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (1 - y) / 4 →
      ¬ IsDiffAlgOnReal (Set.Ioo a b) (pressureXi y) ∧
        ¬ IsDFiniteOnReal (Set.Ioo a b) (pressureXi y)) ∧
    ∀ a b : ℝ, a < b → (0 ≤ a ∨ b ≤ 0) → ∀ c ∈ Set.Ioo a b, ∀ R : OnsagerData,
      R.ValidAt ((xiOf y c : ℝ) : ℂ) →
        ¬ ∀ h ∈ Set.Ioo a b, ((pressure3D y h : ℝ) : ℂ) = R.eval ((xiOf y h : ℝ) : ℂ) := by
  have hne : ∀ a b : ℝ, (0 ≤ a ∨ b ≤ 0) → ∀ h ∈ Set.Ioo a b, h ≠ 0 := by
    rintro a b (ha | hb) h hh
    · exact (ha.trans_lt hh.1).ne'
    · exact (hh.2.trans_le hb).ne
  have hG : ∀ h : ℝ, h ≠ 0 →
      ((pressure3D y h : ℝ) : ℂ) = chMO_aux_E y (chMO_aux_Xi y h) := fun h hh ↦ by
    rw [chMO_aux_Xi_ofReal]
    exact (chMO_aux_psi_eq hy0 hy1 hh).2
  refine ⟨fun a b hab hs ↦ ?_, fun a b ha hab hb ↦ ?_, fun a b hab hs c hc R hR hrep ↦ ?_⟩
  · have hmain : ¬ IsDiffAlgOnReal (Set.Ioo a b) (pressure3D y) := by
      intro hDA
      obtain ⟨h₀, hh₀⟩ : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.mpr hab
      exact chMO_aux_comp_not_DA hy0 hy1 hy (hne a b hs h₀ hh₀)
        (chMO_aux_germ_DA_of_real isOpen_Ioo hh₀
          (fun x hx ↦ chMO_aux_G_analytic hy0 hy1 (hne a b hs x hx))
          (fun x hx ↦ hG x (hne a b hs x hx)) hDA)
    exact ⟨hmain, fun h ↦ hmain (chMO_aux_diffAlg_of_dFinite h)⟩
  · have hsub : Set.Ioo a b ⊆ Set.Ioo 0 ((1 - y) / 4) := Set.Ioo_subset_Ioo ha hb
    have hmain : ¬ IsDiffAlgOnReal (Set.Ioo a b) (pressureXi y) := by
      intro hDA
      obtain ⟨ξ₁, hξ₁⟩ : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.mpr hab
      exact chMO_aux_E_not_DA hy0 hy1 hy (hsub hξ₁)
        (chMO_aux_germ_DA_of_real isOpen_Ioo hξ₁
          (fun x hx ↦ chMO_aux_E_analytic hy0 hy1 (hsub hx))
          (fun x hx ↦ chMO_aux_pressureXi_eq hy0 hy1 (hsub hx)) hDA)
    exact ⟨hmain, fun h ↦ hmain (chMO_aux_diffAlg_of_dFinite h)⟩
  · have hc0 := hne a b hs c hc
    obtain ⟨hRa, hRDA⟩ := chMO_aux_onsager_DA hR
    have hXa := chMO_aux_Xi_analytic y (chMO_aux_cosh_ne_zero c)
    have hRX : AnalyticAt ℂ (fun w ↦ R.eval (chMO_aux_Xi y w)) c := by
      rw [← chMO_aux_Xi_ofReal] at hRa
      exact hRa.comp hXa
    have heq1 : (fun w ↦ chMO_aux_E y (chMO_aux_Xi y w)) =ᶠ[𝓝 (c : ℂ)]
        fun w ↦ R.eval (chMO_aux_Xi y w) :=
      Ising3D.p2R_eventually_eq_of_real isOpen_Ioo hc (chMO_aux_G_analytic hy0 hy1 hc0) hRX
        fun x hx ↦ by
          rw [← hG x (hne a b hs x hx), hrep x hx, chMO_aux_Xi_ofReal]
    obtain ⟨r, hra, hr0, hrinv⟩ := chMO_aux_inverse hy1 hc0
    have ht : Tendsto r (𝓝 ((xiOf y c : ℝ) : ℂ)) (𝓝 (c : ℂ)) := by
      have := hra.continuousAt.tendsto
      rwa [hr0] at this
    have heq2 : chMO_aux_E y =ᶠ[𝓝 ((xiOf y c : ℝ) : ℂ)] R.eval := by
      filter_upwards [hrinv, ht.eventually heq1] with z hz1 hz2
      simp only [hz1] at hz2
      exact hz2
    have hEq : Ising3D.p2R_germAt ((xiOf y c : ℝ) : ℂ) (chMO_aux_E y) =
        Ising3D.p2R_germAt ((xiOf y c : ℝ) : ℂ) R.eval :=
      congrArg (Ising3D.p2R_ofPS ℂ _) (Ising3D.p2R_taylor_congr heq2)
    rw [← hEq] at hRDA
    exact chMO_aux_E_not_DA hy0 hy1 hy (chMO_aux_psi_eq hy0 hy1 hc0).1 hRDA

/-- **C73 (Theorem `thm:magnetic-onsager`, last paragraph).** No representation
(eq:excluded-onsager) holds on a nonempty open set `U` of couplings `K > 0` and fields, even
when its data depend arbitrarily on the temperature (with the hypotheses at every point of `U`).
Revision `84385d0` asks for the formula only near each field value, with data that may change from
point to point; that stronger form is C86. -/
theorem onsager_exclusion_open_set (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : U ⊆ Set.Ioi 0 ×ˢ Set.univ) :
    ¬ ∃ R : ℝ → OnsagerData, ∀ p ∈ U,
      (R p.1).ValidAt ((xiOf (Real.exp (-4 * p.1)) p.2 : ℝ) : ℂ) ∧
      ((pressure3D (Real.exp (-4 * p.1)) p.2 : ℝ) : ℂ) =
        (R p.1).eval ((xiOf (Real.exp (-4 * p.1)) p.2 : ℝ) : ℂ) := by
  rintro ⟨R, hR⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hp1 : 0 < p.1 := (hpos hp).1
  obtain ⟨T, hT, htr, hy0, hy1⟩ := Ising3D.p2R_transcendental_temperature (J := 1) one_pos
    (a := 1 / (p.1 + ε)) (b := 1 / p.1) (by positivity)
    (one_div_lt_one_div_of_lt hp1 (by linarith))
  have hT0 : 0 < T := (by positivity : (0 : ℝ) < 1 / (p.1 + ε)).trans hT.1
  have hK1 : p.1 < 1 / T := by
    rw [lt_one_div hp1 hT0]
    exact hT.2
  have hK2 : 1 / T < p.1 + ε := by
    rw [one_div_lt hT0 (by linarith)]
    exact hT.1
  obtain ⟨a, b, hab, hsign, hsub⟩ : ∃ a b : ℝ, a < b ∧ (0 ≤ a ∨ b ≤ 0) ∧
      Set.Ioo a b ⊆ Set.Ioo (p.2 - ε) (p.2 + ε) := by
    rcases le_or_gt 0 p.2 with h | h
    · exact ⟨p.2, p.2 + ε, by linarith, Or.inl h, Set.Ioo_subset_Ioo (by linarith) le_rfl⟩
    · exact ⟨p.2 - ε, p.2, by linarith, Or.inr h.le, Set.Ioo_subset_Ioo le_rfl (by linarith)⟩
  have hmem : ∀ h ∈ Set.Ioo a b, ((1 / T, h) : ℝ × ℝ) ∈ U := by
    intro h hh
    refine hball ?_
    have hh' := hsub hh
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hh'.1], by linarith [hh'.2]⟩⟩
  have hc : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact (onsager_exclusion_fixed_temperature _ hy0 hy1 htr).2.2 a b hab hsign _ hc (R (1 / T))
    (hR _ (hmem _ hc)).1 fun h hh ↦ (hR _ (hmem h hh)).2

/-- **C74 (remark after `thm:magnetic-onsager`: the classes of appendix G for the
pressure, analytic convention; the analogue of C34 with the pressure in place of `𝓕`, `𝓑`).**
Fix `0 < y₀ < 1` transcendental, an open `J ⊆ (0, ξ₀)`, `c ∈ J`, and `R` analytic at `c` with
`R(ξ) = ψ_3D(y₀, h(ξ))` on `J`. A germ whose expansion at `c` is the Taylor series of `R` belongs
to none of the classes `𝒪`, `𝒢_H`, `𝒢_DA`. -/
theorem physical_exclusion_pressure_analytic {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1)
    (hy : Transcendental ℚ y₀) {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4))
    {c : ℝ} (hc : c ∈ J) {R : ℂ → ℂ} (hR : AnalyticAt ℂ R c)
    (hRG : ∀ ξ ∈ J, R ξ = ((pressureXi y₀ ξ : ℝ) : ℂ))
    (𝒦 : GermField ℂ) (τ : GermTaylor 𝒦 (c : ℂ)) (g : 𝒦.K)
    (hg : τ.map g = HahnSeries.ofPowerSeries ℤ ℂ (taylorAt c R)) :
    g ∉ classO 𝒦 ∧ g ∉ classGH 𝒦 ∧ ¬ ClassGDA 𝒦 g := by
  refine chC_aux_not_classes 𝒦 fun h ↦ ?_
  have hT : taylorAt c R = Ising3D.p2R_taylor c R := by
    ext m
    rw [taylorAt, Ising3D.p2R_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_mk, div_eq_inv_mul]
  rw [hT] at hg
  obtain ⟨Q, hQ0, hQ⟩ := chC_aux_relation_of_taylor τ hg h
  have hDA := chC_aux_DAx_germAt_of_relation R hQ0 hQ
  have hcJ := hJs hc
  have hEq : Ising3D.p2R_germAt c R = Ising3D.p2R_germAt c (chMO_aux_E y₀) :=
    congrArg (Ising3D.p2R_ofPS ℂ c) (Ising3D.p2R_taylor_congr
      (Ising3D.p2R_eventually_eq_of_real hJ hc hR (chMO_aux_E_analytic h0 h1 hcJ)
        fun ξ hξ ↦ (hRG ξ hξ).trans (chMO_aux_pressureXi_eq h0 h1 (hJs hξ))))
  rw [hEq] at hDA
  exact chMO_aux_E_not_DA h0 h1 hy hcJ hDA

end IsingGalois
