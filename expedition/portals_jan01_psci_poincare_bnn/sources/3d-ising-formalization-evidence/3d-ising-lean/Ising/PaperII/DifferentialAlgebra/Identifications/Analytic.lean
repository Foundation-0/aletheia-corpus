import Ising.PaperII.DifferentialAlgebra.Identifications.Range

set_option autoImplicit false

/-!
# Paper II, appendix I: Theorem B for functions

The class `𝒢_DA` is defined in `P2RDefs` for abstract germs. Here it is written out for functions
(`p2I_Built`): what is obtained near a point from polynomials and from angular integrals of
holomorphic, jointly D-finite integrands by sums, products, quotients, analytic branches of
algebraic equations, derivatives, antiderivatives and compositions. The step that is not formal is
that the Taylor series of `a(b(ξ))` is the Taylor series of `a` with the one of `b - b(c)`
substituted (`p2I_aux_taylor_comp`). Hence none of these functions is `𝓕(·, y₀)`, `𝓑(·, y₀)` or
the pressure. Statements and proofs by the closing audit of 2026-12-17, except
`p2I_pressure_not_built`.
-/

open Filter Topology
open scoped PowerSeries

namespace Ising3D

/-- The constant term of the Taylor series of `f` at `c` is `f(c)`. -/
theorem p2I_aux_taylor_zero (c : ℂ) (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (p2R_taylor c f) = f c := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p2R_taylor, PowerSeries.coeff_mk]
  simp

/-- A function analytic at `c` has an absolutely convergent Taylor series at some radius `r > 0`. -/
theorem p2I_aux_radius {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) :
    ∃ r : ℝ, 0 < r ∧ Summable fun n ↦ ‖PowerSeries.coeff n (p2R_taylor c f)‖ * r ^ n := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (p2R_taylor_eval hf)
  have hr : 0 < δ / 2 := half_pos hδ
  have h1 := (h (y := ((δ / 2 : ℝ) : ℂ)) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact half_lt_self hδ)).1
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
  exact ⟨δ / 2, hr, h1⟩

/-- The Taylor series of a composite `a(b(ξ))` at `c` is the Taylor series of `a` at `b(c)`, with
the Taylor series of `b - b(c)` at `c` substituted. -/
theorem p2I_aux_taylor_comp {a b : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ a (b c))
    (hb : AnalyticAt ℂ b c) :
    p2R_taylor c (fun ξ ↦ a (b ξ)) =
      ((p2R_taylor (b c) a).subst (p2R_taylor c b - PowerSeries.C (b c)) : ℂ⟦X⟧) := by
  set α := p2R_taylor (b c) a with hα
  set β := p2R_taylor c b - PowerSeries.C (b c) with hβ
  have hβ0 : PowerSeries.constantCoeff β = 0 := by
    rw [hβ, map_sub, p2I_aux_taylor_zero, PowerSeries.constantCoeff_C, sub_self]
  have hshift : AnalyticAt ℂ (fun ξ ↦ b ξ - b c) c := hb.sub analyticAt_const
  have hβt : p2R_taylor c (fun ξ ↦ b ξ - b c) = β := by
    refine p2R_taylor_unique hshift ?_
    filter_upwards [p2R_taylor_eval hb] with z hz
    exact (blockEq_series_eval_sub hz (blockEq_series_eval_C (b c) z)).2
  obtain ⟨r, hr, hβr⟩ := p2I_aux_radius hshift
  rw [hβt] at hβr
  obtain ⟨s, hs, hαs⟩ := p2I_aux_radius ha
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 (p2R_taylor_eval ha)
  refine p2R_taylor_unique (AnalyticAt.comp ha hb) ?_
  filter_upwards [blockEq_series_maj_small hβ0 hr hβr (lt_min hs hδ),
    p2R_taylor_eval hshift] with z hz hbz
  rw [hβt] at hbz
  obtain ⟨hz1, hz2⟩ := hz
  set M : ℝ := ∑' n, ‖PowerSeries.coeff n β‖ * ‖z‖ ^ n with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  have hf : Summable fun k ↦ ‖PowerSeries.coeff k α‖ * M ^ k :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hM0 (hz2.le.trans (min_le_left _ _)) k) (norm_nonneg _)) hαs
  have h1 := (blockEq_series_subst hβ0 hz1 hf).2
  have hw : ∑' n, PowerSeries.coeff n β * z ^ n = b (c + z) - b c := hbz.2.tsum_eq
  have hwn : ‖b (c + z) - b c‖ ≤ M := blockEq_series_eval_norm_le hbz
  have h2 := (hδa (y := b (c + z) - b c) (by
    rw [dist_zero_right]
    exact hwn.trans_lt (hz2.trans_le (min_le_right _ _)))).2
  rw [hw, h2.tsum_eq, add_sub_cancel] at h1
  exact h1

/-- The germ at `c` is additive on the functions analytic at `c`. -/
theorem p2I_aux_germ_add {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    p2R_germAt c (fun ξ ↦ f ξ + g ξ) = p2R_germAt c f + p2R_germAt c g := by
  have h := map_add (p2R_taylorHom c) ⟨f, hf⟩ ⟨g, hg⟩
  exact (congrArg (p2R_ofPS ℂ c) h).trans (map_add _ _ _)

/-- The germ at `c` is multiplicative on the functions analytic at `c`. -/
theorem p2I_aux_germ_mul {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    p2R_germAt c (fun ξ ↦ f ξ * g ξ) = p2R_germAt c f * p2R_germAt c g := by
  have h := map_mul (p2R_taylorHom c) ⟨f, hf⟩ ⟨g, hg⟩
  exact (congrArg (p2R_ofPS ℂ c) h).trans (map_mul _ _ _)

/-- The germ at `c` of a function analytic at `c` is zero only if the function vanishes near `c`. -/
theorem p2I_aux_germ_ne_zero {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c)
    (h : ¬ ∀ᶠ ξ in 𝓝 c, f ξ = 0) : p2R_germAt c f ≠ 0 := by
  intro h0
  refine h ((p2R_taylor_eq_zero_iff hf).1 ?_)
  exact p2R_ofPS_injective ℂ c (h0.trans (map_zero _).symm)

/-- Functions that agree near `c` have the same germ. -/
theorem p2I_aux_germ_congr {c : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 c] g) :
    p2R_germAt c f = p2R_germAt c g := by
  rw [p2R_germAt, p2R_germAt, p2R_taylor_congr h]

/-- The germ of `Σ_i a_i f^i`. -/
theorem p2I_aux_germ_poly {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) {n : ℕ}
    (a : Fin (n + 1) → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) c) :
    p2R_germAt c (fun ξ ↦ ∑ i, a i ξ * f ξ ^ (i : ℕ)) =
      ∑ i, p2R_germAt c (a i) * p2R_germAt c f ^ (i : ℕ) := by
  have h := map_sum (p2R_taylorHom c)
    (fun i ↦ (⟨a i, ha i⟩ : p2R_anAlg c) * (⟨f, hf⟩ : p2R_anAlg c) ^ (i : ℕ)) Finset.univ
  have h1 : ((∑ i, (⟨a i, ha i⟩ : p2R_anAlg c) * (⟨f, hf⟩ : p2R_anAlg c) ^ (i : ℕ) :
      p2R_anAlg c) : ℂ → ℂ) = fun ξ ↦ ∑ i, a i ξ * f ξ ^ (i : ℕ) := by
    funext ξ
    have h3 := map_sum (p2R_anAlg c).val
      (fun i ↦ (⟨a i, ha i⟩ : p2R_anAlg c) * (⟨f, hf⟩ : p2R_anAlg c) ^ (i : ℕ)) Finset.univ
    exact (congrFun h3 ξ).trans (Finset.sum_apply _ _ _)
  have h2 : p2R_germAt c (fun ξ ↦ ∑ i, a i ξ * f ξ ^ (i : ℕ)) = p2R_ofPS ℂ c (p2R_taylorHom c
      (∑ i, (⟨a i, ha i⟩ : p2R_anAlg c) * (⟨f, hf⟩ : p2R_anAlg c) ^ (i : ℕ))) := by
    rw [p2R_taylorHom_apply, h1]
    rfl
  rw [h2, h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  rfl

/-- **Composition of analytic functions is a composition of germs** in the sense of `p2R_Comp`. -/
theorem p2I_comp_germ {a b : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ a (b c)) (hb : AnalyticAt ℂ b c) :
    ∃ (φ : p2R_Comp (p2R_laurent ℂ (b c)) (p2R_laurent ℂ c)) (a' : φ.dom),
      (a' : (p2R_laurent ℂ (b c)).K) = p2R_germAt (b c) a ∧
      φ.map ⟨(p2R_laurent ℂ (b c)).x, φ.x_mem⟩ = p2R_germAt c b ∧
      φ.map a' = p2R_germAt c fun ξ ↦ a (b ξ) := by
  have hβ0 : PowerSeries.constantCoeff (p2R_taylor c b - PowerSeries.C (b c)) = 0 := by
    rw [map_sub, p2I_aux_taylor_zero, PowerSeries.constantCoeff_C, sub_self]
  refine ⟨p2R_compFormal ℂ (b c) c _ hβ0, ⟨p2R_ofPS ℂ (b c) (p2R_taylor (b c) a), _, rfl⟩, rfl,
    ?_, ?_⟩
  · have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hβ0
    have h1 := p2R_compFormal_map ℂ (b c) c _ hβ0 (PowerSeries.C (b c) + PowerSeries.X)
    have h2 : ((PowerSeries.C (b c) + PowerSeries.X : ℂ⟦X⟧).subst
        (p2R_taylor c b - PowerSeries.C (b c)) : ℂ⟦X⟧) = p2R_taylor c b := by
      have h3 : PowerSeries.substAlgHom hs (PowerSeries.C (b c)) = PowerSeries.C (b c) := by
        have h4 := (PowerSeries.substAlgHom hs).commutes (b c)
        rwa [← PowerSeries.C_eq_algebraMap] at h4
      rw [← PowerSeries.coe_substAlgHom hs, map_add, h3, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_X hs, add_sub_cancel]
    rw [h2] at h1
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) h1
    exact (p2R_ofPS_x ℂ (b c)).symm
  · rw [p2R_compFormal_map, p2R_germAt, p2I_aux_taylor_comp ha hb]

/-- **The generalized class `𝒢_DA` in the analytic case, written out for functions** (App. I
l.348-384): `p2I_Built c f` says that near the point `c` the function `f` is obtained from
polynomials in `ξ` and from the angular integrals `(2π)^{-m} ∫ Φ(ξ, e^{iθ}) dθ` of functions `Φ`
holomorphic near the torus and jointly D-finite, by finitely many sums, products, quotients
(`quot`: `h = f/g`, `g` not zero near `c`), adjunctions of algebraic elements (`alg`: an analytic
branch `f` of an algebraic equation), derivatives, antiderivatives (`prim`) and compositions
(`comp`: `a` is built near the point `b(c)`). No differential equation enters. -/
inductive p2I_Built : ℂ → (ℂ → ℂ) → Prop
  /-- Only the values near `c` matter. -/
  | congr {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_Built c f) (h : f =ᶠ[𝓝 c] g) : p2I_Built c g
  /-- Polynomials. -/
  | poly (c : ℂ) (p : Polynomial ℂ) : p2I_Built c fun ξ ↦ p.eval ξ
  /-- Periods. -/
  | period {c : ℂ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {m : ℕ} (Φ : (Option (Fin m) → ℂ) → ℂ)
      (hΦ : AnalyticOnNhd ℂ Φ (p2R_nbhd c ε m))
      (hD : p2R_JointDFin (p2R_analyticInt c ε h0 h1 m) (p2R_mkAn Φ hΦ)) :
      p2I_Built c (p2R_torusMean m Φ)
  /-- Sums. -/
  | add {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_Built c f) (hg : p2I_Built c g) :
      p2I_Built c fun ξ ↦ f ξ + g ξ
  /-- Products. -/
  | mul {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_Built c f) (hg : p2I_Built c g) :
      p2I_Built c fun ξ ↦ f ξ * g ξ
  /-- Quotients. -/
  | quot {c : ℂ} {f g h : ℂ → ℂ} (hf : p2I_Built c f) (hg : p2I_Built c g)
      (h0 : ¬ ∀ᶠ ξ in 𝓝 c, g ξ = 0) (hh : AnalyticAt ℂ h c)
      (e : ∀ᶠ ξ in 𝓝 c, g ξ * h ξ = f ξ) : p2I_Built c h
  /-- Algebraic elements. -/
  | alg {c : ℂ} {f : ℂ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℂ → ℂ) (ha : ∀ i, p2I_Built c (a i))
      (h0 : ∃ i, ¬ ∀ᶠ ξ in 𝓝 c, a i ξ = 0) (hf : AnalyticAt ℂ f c)
      (e : ∀ᶠ ξ in 𝓝 c, ∑ i, a i ξ * f ξ ^ (i : ℕ) = 0) : p2I_Built c f
  /-- Derivatives. -/
  | deriv {c : ℂ} {f : ℂ → ℂ} (hf : p2I_Built c f) : p2I_Built c (deriv f)
  /-- Antiderivatives. -/
  | prim {c : ℂ} {f : ℂ → ℂ} (ha : AnalyticAt ℂ f c) (hf : p2I_Built c (_root_.deriv f)) :
      p2I_Built c f
  /-- Compositions. -/
  | comp {c : ℂ} {a b : ℂ → ℂ} (ha : p2I_Built (b c) a) (hb : p2I_Built c b) :
      p2I_Built c fun ξ ↦ a (b ξ)

/-- The functions of the class are analytic and their germs belong to `𝒢_DA`. -/
theorem p2I_built_mem {c : ℂ} {f : ℂ → ℂ} (h : p2I_Built c f) :
    AnalyticAt ℂ f c ∧ p2R_GDA (p2R_laurent ℂ c) (p2R_germAt c f) := by
  induction h with
  | congr _ h ih => exact ⟨ih.1.congr h, p2I_aux_germ_congr h ▸ ih.2⟩
  | poly c p =>
    refine ⟨(Polynomial.differentiable p).analyticAt c, p2R_GDA.rat ?_⟩
    have h1 : p2R_germAt c (fun ξ ↦ p.eval ξ) = Polynomial.aeval (p2R_laurent ℂ c).x p :=
      p2R_germ_poly c p
    rw [h1]
    exact (IntermediateField.algebra_adjoin_le_adjoin ℂ _)
      (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  | period h0 h1 Φ hΦ hD =>
    exact ⟨p2R_torusMean_analytic h0 h1 Φ hΦ,
      p2R_GDA.period ⟨_, _, _, hD, (p2R_analytic_mean h0 h1 Φ hΦ).symm⟩⟩
  | add _ _ ihf ihg =>
    exact ⟨ihf.1.add ihg.1, p2I_aux_germ_add ihf.1 ihg.1 ▸ p2R_GDA.add ihf.2 ihg.2⟩
  | mul _ _ ihf ihg =>
    exact ⟨ihf.1.mul ihg.1, p2I_aux_germ_mul ihf.1 ihg.1 ▸ p2R_GDA.mul ihf.2 ihg.2⟩
  | quot _ _ h0 hh e ihf ihg =>
    refine ⟨hh, ?_⟩
    have h1 := p2I_aux_germ_ne_zero ihg.1 h0
    have h2 := (p2I_aux_germ_mul ihg.1 hh).symm.trans (p2I_aux_germ_congr e)
    rw [← eq_inv_mul_iff_mul_eq₀ h1] at h2
    rw [h2]
    exact p2R_GDA.mul (p2R_GDA.inv h1 ihg.2) ihf.2
  | @alg c f n a _ h0 hf e ih =>
    refine ⟨hf, ?_⟩
    set P : Polynomial (p2R_laurent ℂ c).K :=
      ∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (p2R_germAt c (a i)) with hP
    have hcoeff : ∀ i : Fin (n + 1), P.coeff i = p2R_germAt c (a i) := by
      intro i
      rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · exact Polynomial.coeff_monomial_same _ _
      · intro j _ hj
        exact Polynomial.coeff_monomial_of_ne _ fun h ↦ hj (Fin.ext h.symm)
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hzero : p2R_GDA (p2R_laurent ℂ c) 0 := p2R_GDA.rat (zero_mem _)
    refine p2R_GDA.alg P ?_ ?_ ?_
    · obtain ⟨i, hi⟩ := h0
      intro h
      have h1 := hcoeff i
      rw [h, Polynomial.coeff_zero] at h1
      exact p2I_aux_germ_ne_zero (ih i).1 hi h1.symm
    · intro k
      by_cases hk : k < n + 1
      · have h1 := hcoeff ⟨k, hk⟩
        rw [show P.coeff k = _ from h1]
        exact (ih ⟨k, hk⟩).2
      · have h1 : P.coeff k = 0 := by
          rw [hP, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ ↦ Polynomial.coeff_monomial_of_ne _ fun h ↦ hk ?_
          rw [h]
          exact j.2
        rw [h1]
        exact hzero
    · rw [hP, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial]
      rw [← p2I_aux_germ_poly hf a fun i ↦ (ih i).1, p2I_aux_germ_congr (g := fun _ ↦ 0) e]
      rw [p2R_germAt, (p2R_taylor_eq_zero_iff analyticAt_const).2 (Eventually.of_forall
        fun _ ↦ rfl), map_zero]
  | deriv _ ih =>
    refine ⟨ih.1.deriv, ?_⟩
    rw [p2R_germAt, p2R_taylor_deriv, p2R_ofPS_d]
    exact p2R_GDA.deriv ih.2
  | prim ha _ ih =>
    refine ⟨ha, p2R_GDA.prim ?_⟩
    have h1 := ih.2
    rw [p2R_germAt, p2R_taylor_deriv, p2R_ofPS_d] at h1
    exact h1
  | comp _ _ iha ihb =>
    refine ⟨AnalyticAt.comp iha.1 ihb.1, ?_⟩
    obtain ⟨φ, a', h1, h2, h3⟩ := p2I_comp_germ iha.1 ihb.1
    rw [← h3]
    exact p2R_GDA.comp φ a' (h1 ▸ iha.2) (h2 ▸ ihb.2)

/-- (Appendix I, l.348-384, I.41, I.43; Appendix I, l.458-470, I.48; Appendix I, l.493-511, I.51,
I.52; Appendix I, l.531-549, I.55) "The class `𝒢_DA` allows finitely many arithmetic operations
(including division by nonzero elements), adjunction of algebraic elements, differentiation,
antidifferentiation and composition of germs whenever defined", in the analytic case ("branches
holomorphic jointly in the parameter and the angular variables near the fixed torus"), and
Theorem B with its restriction to the physical interval for functions built by these operations:
the composite `a(b(ξ))` of functions analytic at `b(c)` and at `c` is the composition of their
germs; every function built by the listed operations has its germ in `𝒢_DA` and satisfies an
algebraic differential equation; hence none of them is `𝓕(·, y₀)` or `𝓑(·, y₀)` near `ξ = 0`
(`y₀` complex, transcendental) or on an open subset of `(0, ξ₀)` (`0 < y₀ < 1` transcendental).
-/
theorem p2I_analytic_exclusion :
    (∀ (a b : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ a (b c) → AnalyticAt ℂ b c →
      ∃ (φ : p2R_Comp (p2R_laurent ℂ (b c)) (p2R_laurent ℂ c)) (a' : φ.dom),
        (a' : (p2R_laurent ℂ (b c)).K) = p2R_germAt (b c) a ∧
        φ.map ⟨(p2R_laurent ℂ (b c)).x, φ.x_mem⟩ = p2R_germAt c b ∧
        φ.map a' = p2R_germAt c fun ξ ↦ a (b ξ)) ∧
    (∀ (c : ℂ) (f : ℂ → ℂ), p2I_Built c f →
      AnalyticAt ℂ f c ∧ p2R_GDA (p2R_laurent ℂ c) (p2R_germAt c f) ∧
      ∃ Q : MvPolynomial ℕ ℂ, Q ≠ 0 ∧
        ∀ᶠ ξ in 𝓝 c, MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q = 0) ∧
    (∀ y₀ : ℂ, Transcendental ℚ y₀ →
      ∀ G ∈ ({p2Q_calF ℂ y₀, p2Q_calB ℂ y₀} : Set ℂ⟦X⟧), ∀ R : ℂ → ℂ, p2I_Built 0 R →
        ¬ ∀ᶠ ξ in 𝓝 (0 : ℂ), R ξ = p2R_sum G ξ) ∧
    ∀ y₀ : ℝ, 0 < y₀ → y₀ < 1 → Transcendental ℚ y₀ →
      ∀ J : Set ℝ, IsOpen J → J ⊆ Set.Ioo 0 ((1 - y₀) / 4) → ∀ c ∈ J,
        ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
          ∀ R : ℂ → ℂ, p2I_Built (c : ℂ) R → ¬ ∀ ξ ∈ J, R ξ = p2R_sum G ξ := by
  refine ⟨fun a b c ha hb ↦ p2I_comp_germ ha hb, fun c f h ↦ ?_, fun y₀ hy G hG R hR h ↦ ?_,
    fun y₀ h0 h1 hy J hJ hJs c hc G hG R hR h ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := p2I_built_mem h
    exact ⟨h1, h2, p2R_germAt_DA h1 (p2R_GDA_da h2)⟩
  · obtain ⟨r, -, H⟩ := p2I_germ_of_sum y₀
    exact ((H G hG).2.2.2 R h).2 hy |>.2.2 (p2I_built_mem hR).2
  · obtain ⟨h2, h3⟩ := p2I_built_mem hR
    exact (p2R_physicalexclusion h0 h1 hy hJ hJs hc h2 G hG h).2.2 h3

/-- **(Appendix I, l.551-554) the same for the pressure in the magnetic coordinate.** Let
`0 < y₀ < 1` be transcendental and let `Ψ(ξ)` be the pressure at `y₀` as a function of
`ξ = ξ₀/cosh² h`. No function built near a point `c ∈ J` by the operations of `𝒢_DA` agrees with `Ψ`
on the open set `J ⊆ (0, ξ₀)`. -/
theorem p2I_pressure_not_built {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (hy : Transcendental ℚ y₀)
    {Ψ : ℝ → ℝ} (hΨ : ∀ h : ℝ, 0 < h → Ψ ((1 - y₀) / 4 / Real.cosh h ^ 2) = p2D_psi y₀ h)
    {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4)) {c : ℝ} (hc : c ∈ J)
    {R : ℂ → ℂ} (hR : p2I_Built (c : ℂ) R) : ¬ ∀ ξ ∈ J, R (ξ : ℂ) = (Ψ ξ : ℂ) := fun h ↦
  ((p2R_pressure_exclusion h0 h1 hy hΨ hJ hJs).1 c hc R (p2I_built_mem hR).1 h).2.2
    (p2I_built_mem hR).2

/-- `log(1 + ξ)`, a function with a logarithm, belongs to the class at `0`: an antiderivative of a
quotient of polynomials. -/
theorem p2I_built_log : p2I_Built 0 fun ξ ↦ Complex.log (1 + ξ) := by
  have hs : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, 1 + ξ ∈ Complex.slitPlane := fun ξ h ↦
    Complex.mem_slitPlane_of_norm_lt_one (by simpa using h)
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℂ), ξ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_mem_nhds _ one_pos
  have ha : AnalyticAt ℂ (fun ξ : ℂ ↦ Complex.log (1 + ξ)) 0 :=
    (analyticAt_const.add analyticAt_id).clog (by simp)
  refine .prim ha (.quot (f := fun ξ ↦ (1 : Polynomial ℂ).eval ξ)
    (g := fun ξ ↦ (1 + Polynomial.X : Polynomial ℂ).eval ξ) (.poly 0 _) (.poly 0 _) ?_ ha.deriv ?_)
  · intro h
    have := h.self_of_nhds
    simp at this
  · filter_upwards [hev] with ξ hξ
    have h1 : HasDerivAt (fun ξ : ℂ ↦ Complex.log (1 + ξ)) (1 / (1 + ξ)) ξ :=
      ((hasDerivAt_id ξ).const_add 1).clog (hs ξ hξ)
    have h2 : (1 + ξ) ≠ 0 := Complex.slitPlane_ne_zero (hs ξ hξ)
    rw [h1.deriv]
    simp [h2]

/-- The composite `log(1 + log(1 + ξ))` belongs to the class at `0`. So it satisfies an algebraic
differential equation, and it is none of the functions excluded above. -/
theorem p2I_built_log_log :
    p2I_Built 0 fun ξ ↦ Complex.log (1 + Complex.log (1 + ξ)) :=
  p2I_Built.comp (a := fun z ↦ Complex.log (1 + z)) (b := fun ξ ↦ Complex.log (1 + ξ))
    (by simpa using p2I_built_log) p2I_built_log

end Ising3D
