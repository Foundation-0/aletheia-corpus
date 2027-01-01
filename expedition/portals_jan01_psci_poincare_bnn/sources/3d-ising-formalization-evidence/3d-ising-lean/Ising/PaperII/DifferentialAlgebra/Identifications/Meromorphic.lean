import Ising.PaperII.DifferentialAlgebra.Identifications.Analytic

set_option autoImplicit false

open Filter Topology
open scoped PowerSeries

/-!
# Paper II, appendix I: Theorem B for functions with singular intermediate results

`p2I_Built` (file `P2IAnalytic`) asks every intermediate function to be analytic at the chosen
point. The paper's class `𝒢_DA` allows division by every nonzero element, so intermediate results
may have poles there (for instance `1/(ξ - c)`). `p2I_BuiltM` allows them, and the exclusions hold
for this larger class. Statements and proofs by the confirmation audit of 2026-12-17.
-/

namespace Ising3D

/-- The local property used to move the base point: `f` is analytic at `c` and satisfies an
algebraic differential equation with constant coefficients on a neighbourhood of `c`. -/
def p2I_aux_Pt (c : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f c ∧ ∃ Q : MvPolynomial ℕ ℂ, Q ≠ 0 ∧
    ∀ᶠ ξ in 𝓝 c, MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q = 0

/-- For a function analytic at `c` the local property is the differential algebraicity of its
germ at `c` over `ℂ(ξ)`. -/
theorem p2I_aux_Pt_iff {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) :
    p2I_aux_Pt c f ↔ p2R_DAx (p2R_laurent ℂ c) (p2R_germAt c f) := by
  constructor
  · rintro ⟨-, Q, hQ0, hQ⟩
    refine (p2R_DAx_iff _).mpr ⟨Q, hQ0, ?_⟩
    obtain ⟨h1, h2⟩ := p2R_taylor_aeval hf Q
    have h3 : p2R_taylor c (fun ξ ↦ MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q) = 0 :=
      (p2R_taylor_eq_zero_iff h1).mpr hQ
    rw [h2] at h3
    have h5 := congrArg (p2R_ofPS ℂ c) h3
    rw [MvPolynomial.comp_aeval_apply, map_zero] at h5
    have h6 : (fun n ↦ (⇑(p2R_laurent ℂ c).d)^[n] (p2R_germAt c f)) =
        fun i ↦ p2R_ofPS ℂ c (spread_iterDeriv i (p2R_taylor c f)) :=
      funext fun n ↦ p2R_germAt_iterate c f n
    rw [h6]
    exact h5
  · intro h
    exact ⟨hf, p2R_germAt_DA hf h⟩

/-- The local property is open: it holds at every point near `c` if it holds at `c`. -/
theorem p2I_aux_Pt_eventually {c : ℂ} {f : ℂ → ℂ} (h : p2I_aux_Pt c f) :
    ∀ᶠ c' in 𝓝 c, p2I_aux_Pt c' f := by
  obtain ⟨hf, Q, hQ0, hQ⟩ := h
  filter_upwards [hf.eventually_analyticAt, hQ.eventually_nhds] with c' h1 h2
  exact ⟨h1, Q, hQ0, h2⟩

/-- The local property depends only on the values near `c`. -/
theorem p2I_aux_Pt_congr {c : ℂ} {f g : ℂ → ℂ} (h : p2I_aux_Pt c f) (e : f =ᶠ[𝓝 c] g) :
    p2I_aux_Pt c g := by
  obtain ⟨hf, Q, hQ0, hQ⟩ := h
  refine ⟨hf.congr e, Q, hQ0, ?_⟩
  filter_upwards [hQ, e.eventually_nhds] with ξ h1 h2
  have h6 : (fun k ↦ iteratedDeriv k g ξ) = fun k ↦ iteratedDeriv k f ξ :=
    funext fun k ↦ ((show f =ᶠ[𝓝 ξ] g from h2).iteratedDeriv_eq k).symm
  rw [h6]
  exact h1

/-- A property that holds on a punctured neighbourhood of `c` holds near every point of a
punctured neighbourhood of `c`. -/
theorem p2I_aux_punct {c : ℂ} {p : ℂ → Prop} (h : ∀ᶠ ξ in 𝓝[≠] c, p ξ) :
    ∀ᶠ c' in 𝓝[≠] c, ∀ᶠ ξ in 𝓝 c', p ξ := by
  have h1 : ∀ᶠ ξ in 𝓝 c, ξ ≠ c → p ξ := eventually_nhdsWithin_iff.mp h
  have h2 := h1.eventually_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin]
    with c' h3 h4
  filter_upwards [h3, isOpen_ne.mem_nhds (show c' ≠ c from h4)] with ξ h5 h6
  exact h5 h6

/-- Sums. -/
theorem p2I_aux_Pt_add {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_aux_Pt c f) (hg : p2I_aux_Pt c g) :
    p2I_aux_Pt c fun ξ ↦ f ξ + g ξ := by
  have ha : AnalyticAt ℂ (fun ξ ↦ f ξ + g ξ) c := hf.1.add hg.1
  refine (p2I_aux_Pt_iff ha).mpr ?_
  rw [p2I_aux_germ_add hf.1 hg.1]
  exact ((p2R_closure (p2R_laurent ℂ c)).2.1 _ _ ((p2I_aux_Pt_iff hf.1).mp hf)
    ((p2I_aux_Pt_iff hg.1).mp hg)).1

/-- Products. -/
theorem p2I_aux_Pt_mul {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_aux_Pt c f) (hg : p2I_aux_Pt c g) :
    p2I_aux_Pt c fun ξ ↦ f ξ * g ξ := by
  have ha : AnalyticAt ℂ (fun ξ ↦ f ξ * g ξ) c := hf.1.mul hg.1
  refine (p2I_aux_Pt_iff ha).mpr ?_
  rw [p2I_aux_germ_mul hf.1 hg.1]
  exact ((p2R_closure (p2R_laurent ℂ c)).2.1 _ _ ((p2I_aux_Pt_iff hf.1).mp hf)
    ((p2I_aux_Pt_iff hg.1).mp hg)).2.2.1

/-- The germ of the constant function one is one. -/
theorem p2I_aux_germ_one (c : ℂ) : p2R_germAt c (fun _ : ℂ ↦ (1 : ℂ)) = 1 := by
  have h : p2R_taylorHom c 1 = 1 := map_one _
  rw [p2R_taylorHom_apply] at h
  have h' : p2R_taylor c (fun _ : ℂ ↦ (1 : ℂ)) = 1 := h
  rw [p2R_germAt, h', map_one]

/-- Inverses at a point where the function does not vanish. -/
theorem p2I_aux_Pt_inv {c : ℂ} {f : ℂ → ℂ} (hf : p2I_aux_Pt c f) (h0 : f c ≠ 0) :
    p2I_aux_Pt c fun ξ ↦ (f ξ)⁻¹ := by
  have hi : AnalyticAt ℂ (fun ξ ↦ (f ξ)⁻¹) c := hf.1.inv h0
  refine (p2I_aux_Pt_iff hi).mpr ?_
  have hne : ∀ᶠ ξ in 𝓝 c, f ξ ≠ 0 := hf.1.continuousAt.eventually_ne h0
  have h1 : p2R_germAt c (fun ξ ↦ f ξ * (f ξ)⁻¹) = 1 := by
    rw [← p2I_aux_germ_one c]
    refine p2I_aux_germ_congr ?_
    filter_upwards [hne] with ξ hξ
    exact mul_inv_cancel₀ hξ
  rw [p2I_aux_germ_mul hf.1 hi] at h1
  rw [eq_inv_of_mul_eq_one_right h1, inv_eq_one_div]
  have hcl := p2R_closure (p2R_laurent ℂ c)
  exact (hcl.2.1 _ _ (hcl.1 1 (one_mem _)) ((p2I_aux_Pt_iff hf.1).mp hf)).2.2.2

/-- Derivatives. -/
theorem p2I_aux_Pt_deriv {c : ℂ} {f : ℂ → ℂ} (hf : p2I_aux_Pt c f) : p2I_aux_Pt c (deriv f) := by
  refine (p2I_aux_Pt_iff hf.1.deriv).mpr ?_
  rw [p2R_germAt, p2R_taylor_deriv, p2R_ofPS_d]
  exact ((p2R_closure (p2R_laurent ℂ c)).2.2.2.1 _).mp ((p2I_aux_Pt_iff hf.1).mp hf)

/-- Antiderivatives. -/
theorem p2I_aux_Pt_prim {c : ℂ} {f : ℂ → ℂ} (ha : AnalyticAt ℂ f c)
    (hf : p2I_aux_Pt c (deriv f)) : p2I_aux_Pt c f := by
  refine (p2I_aux_Pt_iff ha).mpr (((p2R_closure (p2R_laurent ℂ c)).2.2.2.1 _).mpr ?_)
  have h := (p2I_aux_Pt_iff hf.1).mp hf
  rw [p2R_germAt, p2R_taylor_deriv, p2R_ofPS_d] at h
  exact h

/-- Compositions of functions analytic at `b(c)` and at `c`. -/
theorem p2I_aux_Pt_comp {c : ℂ} {a b : ℂ → ℂ} (ha : p2I_aux_Pt (b c) a) (hb : p2I_aux_Pt c b) :
    p2I_aux_Pt c fun ξ ↦ a (b ξ) := by
  have hab : AnalyticAt ℂ (fun ξ ↦ a (b ξ)) c := AnalyticAt.comp ha.1 hb.1
  refine (p2I_aux_Pt_iff hab).mpr ?_
  obtain ⟨φ, a', h1, h2, h3⟩ := p2I_comp_germ ha.1 hb.1
  rw [← h3]
  refine (p2R_closure (p2R_laurent ℂ c)).2.2.2.2.2 _ φ a' ?_ ?_
  · rw [h1]
    exact (p2I_aux_Pt_iff ha.1).mp ha
  · rw [h2]
    exact (p2I_aux_Pt_iff hb.1).mp hb

/-- Analytic roots of algebraic equations whose coefficients have the local property. -/
theorem p2I_aux_Pt_alg {c : ℂ} {f : ℂ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℂ → ℂ)
    (ha : ∀ i, p2I_aux_Pt c (a i)) (h0 : ∃ i, a i c ≠ 0) (hf : AnalyticAt ℂ f c)
    (e : ∀ᶠ ξ in 𝓝 c, ∑ i, a i ξ * f ξ ^ (i : ℕ) = 0) : p2I_aux_Pt c f := by
  refine (p2I_aux_Pt_iff hf).mpr ?_
  set P : Polynomial (p2R_laurent ℂ c).K :=
    ∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (p2R_germAt c (a i)) with hP
  have hcoeff : ∀ i : Fin (n + 1), P.coeff i = p2R_germAt c (a i) := by
    intro i
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ fun h ↦ hj (Fin.ext h.symm)
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hcl := p2R_closure (p2R_laurent ℂ c)
  refine hcl.2.2.1 P _ ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := h0
    intro h
    have h1 := hcoeff i
    rw [h, Polynomial.coeff_zero] at h1
    refine p2I_aux_germ_ne_zero (ha i).1 (fun h2 ↦ hi h2.self_of_nhds) h1.symm
  · intro k
    by_cases hk : k < n + 1
    · have h1 := hcoeff ⟨k, hk⟩
      rw [show P.coeff k = _ from h1]
      exact (p2I_aux_Pt_iff (ha ⟨k, hk⟩).1).mp (ha ⟨k, hk⟩)
    · have h1 : P.coeff k = 0 := by
        rw [hP, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ Polynomial.coeff_monomial_of_ne _ fun h ↦ hk ?_
        rw [h]
        exact j.2
      rw [h1]
      exact hcl.1 0 (zero_mem _)
  · rw [hP, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← p2I_aux_germ_poly hf a fun i ↦ (ha i).1, p2I_aux_germ_congr (g := fun _ ↦ 0) e]
    rw [p2R_germAt, (p2R_taylor_eq_zero_iff analyticAt_const).2 (Eventually.of_forall
      fun _ ↦ rfl), map_zero]

/-- **The class `𝒢_DA` in the analytic case with singular intermediate results.** `f` is
obtained near the point `c` from functions of the class `p2I_Built` (at `c`, or at every point
of a punctured neighbourhood of `c`) by finitely many sums, products, divisions by functions
that do not vanish on a punctured neighbourhood of `c` (nonzero meromorphic germs), adjunctions
of roots of algebraic equations, derivatives, antiderivatives and compositions with a
nonconstant inner function analytic at `c`. The intermediate functions need only be analytic on
a punctured neighbourhood of `c`: poles at `c` (for instance `1/(ξ - c) ∈ E'(ξ)`), and an outer
function singular at `b(c)`, are allowed. -/
inductive p2I_BuiltM : ℂ → (ℂ → ℂ) → Prop
  /-- Functions built near `c` with intermediates analytic at `c`. -/
  | built {c : ℂ} {f : ℂ → ℂ} (h : p2I_Built c f) : p2I_BuiltM c f
  /-- Functions built near every point of a punctured neighbourhood of `c`. -/
  | near {c : ℂ} {f : ℂ → ℂ} (h : ∀ᶠ c' in 𝓝[≠] c, p2I_Built c' f) : p2I_BuiltM c f
  /-- Only the values on a punctured neighbourhood matter. -/
  | congr {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_BuiltM c f) (h : f =ᶠ[𝓝[≠] c] g) :
      p2I_BuiltM c g
  /-- Sums. -/
  | add {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_BuiltM c f) (hg : p2I_BuiltM c g) :
      p2I_BuiltM c fun ξ ↦ f ξ + g ξ
  /-- Products. -/
  | mul {c : ℂ} {f g : ℂ → ℂ} (hf : p2I_BuiltM c f) (hg : p2I_BuiltM c g) :
      p2I_BuiltM c fun ξ ↦ f ξ * g ξ
  /-- Division by a nonzero element. -/
  | inv {c : ℂ} {f : ℂ → ℂ} (hf : p2I_BuiltM c f) (h0 : ∀ᶠ ξ in 𝓝[≠] c, f ξ ≠ 0) :
      p2I_BuiltM c fun ξ ↦ (f ξ)⁻¹
  /-- Algebraic elements. -/
  | alg {c : ℂ} {f : ℂ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℂ → ℂ) (ha : ∀ i, p2I_BuiltM c (a i))
      (h0 : ∃ i, ∀ᶠ ξ in 𝓝[≠] c, a i ξ ≠ 0) (hf : ∀ᶠ ξ in 𝓝[≠] c, AnalyticAt ℂ f ξ)
      (e : ∀ᶠ ξ in 𝓝[≠] c, ∑ i, a i ξ * f ξ ^ (i : ℕ) = 0) : p2I_BuiltM c f
  /-- Derivatives. -/
  | deriv {c : ℂ} {f : ℂ → ℂ} (hf : p2I_BuiltM c f) : p2I_BuiltM c (deriv f)
  /-- Antiderivatives. -/
  | prim {c : ℂ} {f : ℂ → ℂ} (ha : ∀ᶠ ξ in 𝓝[≠] c, AnalyticAt ℂ f ξ)
      (hf : p2I_BuiltM c (_root_.deriv f)) : p2I_BuiltM c f
  /-- Compositions. -/
  | comp {c : ℂ} {a b : ℂ → ℂ} (ha : p2I_BuiltM (b c) a) (hb : p2I_BuiltM c b)
      (hbc : AnalyticAt ℂ b c) (hne : ¬ ∀ᶠ ξ in 𝓝 c, b ξ = b c) :
      p2I_BuiltM c fun ξ ↦ a (b ξ)

/-- A function of `p2I_Built` has the local property. -/
theorem p2I_aux_Pt_of_built {c : ℂ} {f : ℂ → ℂ} (h : p2I_Built c f) : p2I_aux_Pt c f :=
  ⟨(p2I_built_mem h).1, (p2I_analytic_exclusion.2.1 c f h).2.2⟩

/-- **Moving the point.** Every function of `p2I_BuiltM` at `c` has the local property at every
point of a punctured neighbourhood of `c`. -/
theorem p2I_aux_BuiltM_punct {c : ℂ} {f : ℂ → ℂ} (h : p2I_BuiltM c f) :
    ∀ᶠ c' in 𝓝[≠] c, p2I_aux_Pt c' f := by
  induction h with
  | built h =>
    exact (p2I_aux_Pt_eventually (p2I_aux_Pt_of_built h)).filter_mono nhdsWithin_le_nhds
  | near h => exact h.mono fun _ h' ↦ p2I_aux_Pt_of_built h'
  | congr _ h ih =>
    filter_upwards [ih, p2I_aux_punct h] with c' h1 h2
    exact p2I_aux_Pt_congr h1 h2
  | add _ _ ihf ihg =>
    filter_upwards [ihf, ihg] with c' h1 h2
    exact p2I_aux_Pt_add h1 h2
  | mul _ _ ihf ihg =>
    filter_upwards [ihf, ihg] with c' h1 h2
    exact p2I_aux_Pt_mul h1 h2
  | inv _ h0 ih =>
    filter_upwards [ih, h0] with c' h1 h2
    exact p2I_aux_Pt_inv h1 h2
  | alg a _ h0 hf e ih =>
    obtain ⟨i, hi⟩ := h0
    filter_upwards [Filter.eventually_all.2 ih, hi, hf, p2I_aux_punct e] with c' h1 h2 h3 h4
    exact p2I_aux_Pt_alg a h1 ⟨i, h2⟩ h3 h4
  | deriv _ ih => exact ih.mono fun _ h' ↦ p2I_aux_Pt_deriv h'
  | prim ha _ ih =>
    filter_upwards [ha, ih] with c' h1 h2
    exact p2I_aux_Pt_prim h1 h2
  | @comp c a b _ _ hbc hne iha ihb =>
    have hT : Tendsto b (𝓝[≠] c) (𝓝[≠] (b c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hbc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      exact ((hbc.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hne).mono
        fun _ h' ↦ h'
    filter_upwards [hT.eventually iha, ihb] with c' h1 h2
    exact p2I_aux_Pt_comp h1 h2

/-- `1/(ξ - c)` is not analytic at `c`. -/
theorem p2I_aux_not_analytic (c : ℂ) : ¬ AnalyticAt ℂ (fun ξ : ℂ ↦ (ξ - c)⁻¹) c := by
  intro h
  have h1 : Tendsto (fun ξ : ℂ ↦ (ξ - c)⁻¹ * (ξ - c)) (𝓝[≠] c) (𝓝 ((c - c)⁻¹ * (c - c))) :=
    ((h.continuousAt.mul (continuousAt_id.sub continuousAt_const)).tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun ξ : ℂ ↦ (ξ - c)⁻¹ * (ξ - c)) (𝓝[≠] c) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (inv_mul_cancel₀ (sub_ne_zero.mpr hξ)).symm
  have h3 := tendsto_nhds_unique h1 h2
  simp at h3

/-- (Appendix I, l.347-384, I.41, I.43; Appendix I, l.458-470, I.48; Appendix I, l.493-511, I.51,
I.52; Appendix I, l.531-556, I.55, I.57) "The class `𝒢_DA` allows finitely many arithmetic
operations (including division by nonzero elements), adjunction of algebraic elements,
differentiation, antidifferentiation and composition of germs whenever defined", "These
operations act on the evaluated periods and elements of `E'(ξ)`", in the analytic case, with
intermediate results singular at the chosen point: (1) such functions (`p2I_BuiltM`, which
contains `p2I_Built` and, for instance, `1/(ξ - c)`, which is not in `p2I_Built c`) satisfy an
algebraic differential equation near every point of a punctured neighbourhood of `c`, so `c` can
be moved inside `J`; hence (2) none of them is `𝓕(·, y₀)` or `𝓑(·, y₀)` near `ξ = 0` (`y₀`
complex transcendental), (3) none agrees with them on an open `J ⊆ (0, ξ₀)`
(cor:physicalexclusion), (4) none agrees on `J` with the pressure in the magnetic coordinate
(l.551-554). -/
theorem p2I_meromorphic_exclusion :
    (∀ (c : ℂ) (f : ℂ → ℂ), p2I_Built c f → p2I_BuiltM c f) ∧
    (∀ c : ℂ, p2I_BuiltM c (fun ξ ↦ (ξ - c)⁻¹) ∧ ¬ p2I_Built c (fun ξ ↦ (ξ - c)⁻¹)) ∧
    (∀ (c : ℂ) (f : ℂ → ℂ), p2I_BuiltM c f → ∀ᶠ c' in 𝓝[≠] c, AnalyticAt ℂ f c' ∧
      ∃ Q : MvPolynomial ℕ ℂ, Q ≠ 0 ∧
        ∀ᶠ ξ in 𝓝 c', MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q = 0) ∧
    (∀ y₀ : ℂ, Transcendental ℚ y₀ →
      ∀ G ∈ ({p2Q_calF ℂ y₀, p2Q_calB ℂ y₀} : Set ℂ⟦X⟧), ∀ R : ℂ → ℂ, p2I_BuiltM 0 R →
        ¬ ∀ᶠ ξ in 𝓝 (0 : ℂ), R ξ = p2R_sum G ξ) ∧
    (∀ y₀ : ℝ, 0 < y₀ → y₀ < 1 → Transcendental ℚ y₀ →
      ∀ J : Set ℝ, IsOpen J → J ⊆ Set.Ioo 0 ((1 - y₀) / 4) → ∀ c ∈ J,
        ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧),
          ∀ R : ℂ → ℂ, p2I_BuiltM (c : ℂ) R → ¬ ∀ ξ ∈ J, R ξ = p2R_sum G ξ) ∧
    (∀ y₀ : ℝ, 0 < y₀ → y₀ < 1 → Transcendental ℚ y₀ →
      ∀ Ψ : ℝ → ℝ, (∀ h : ℝ, 0 < h → Ψ ((1 - y₀) / 4 / Real.cosh h ^ 2) = p2D_psi y₀ h) →
      ∀ J : Set ℝ, IsOpen J → J ⊆ Set.Ioo 0 ((1 - y₀) / 4) → ∀ c ∈ J,
        ∀ R : ℂ → ℂ, p2I_BuiltM (c : ℂ) R → ¬ ∀ ξ ∈ J, R (ξ : ℂ) = (Ψ ξ : ℂ)) := by
  -- a real point of `J` near `c` where the local property holds
  have hreal : ∀ (J : Set ℝ), IsOpen J → ∀ c ∈ J, ∀ R : ℂ → ℂ, p2I_BuiltM (c : ℂ) R →
      ∃ c' ∈ J, p2I_aux_Pt (c' : ℂ) R := by
    intro J hJ c hc R hR
    have hfr := p2R_frequently_real hJ hc (p := fun z ↦ ∃ x ∈ J, (x : ℂ) = z)
      fun ξ hξ ↦ ⟨ξ, hξ, rfl⟩
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := (hfr.and_eventually (p2I_aux_BuiltM_punct hR)).exists
    exact ⟨x, hx, hz⟩
  refine ⟨fun c f h ↦ p2I_BuiltM.built h, fun c ↦ ⟨?_, ?_⟩, fun c f h ↦ p2I_aux_BuiltM_punct h,
    ?_, ?_, ?_⟩
  · -- `1/(ξ - c)` is in the class: a polynomial, inverted on a punctured neighbourhood
    have hp : p2I_BuiltM c fun ξ ↦ (Polynomial.X - Polynomial.C c : Polynomial ℂ).eval ξ :=
      p2I_BuiltM.built (p2I_Built.poly c _)
    have hi := p2I_BuiltM.inv hp (by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      simpa [sub_eq_zero] using hξ)
    simpa using hi
  · intro h
    exact p2I_aux_not_analytic c (p2I_built_mem h).1
  · -- near `ξ = 0`
    intro y₀ hy G hG R hR hRG
    obtain ⟨r, hr, H⟩ := p2I_germ_of_sum y₀
    obtain ⟨hana, -, hser, -⟩ := H G hG
    have htay : p2R_taylor 0 (p2R_sum G) = G := p2R_ofPS_injective ℂ 0 hser
    have hnot : ¬ p2Q_DAlg G := by
      have h1 := p2Q_transcendental_y y₀ hy
      rcases hG with rfl | rfl
      · exact (p2Q_DAlgField_iff _).not.mp h1.1
      · exact (p2Q_DAlgField_iff _).not.mp h1.2
    have hball : ∀ᶠ c' in 𝓝[≠] (0 : ℂ), c' ∈ Metric.ball (0 : ℂ) r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)
    have hEq : ∀ᶠ c' in 𝓝[≠] (0 : ℂ), R =ᶠ[𝓝 c'] p2R_sum G :=
      (hRG.eventually_nhds).filter_mono nhdsWithin_le_nhds
    obtain ⟨c', h1, h2, h3⟩ := ((p2I_aux_BuiltM_punct hR).and (hball.and hEq)).exists
    have hDA := (p2I_aux_Pt_iff h1.1).mp h1
    rw [p2I_aux_germ_congr h3] at hDA
    have hnot' : ¬ p2Q_DAlg (p2R_taylor 0 (p2R_sum G)) := by
      rw [htay]
      exact hnot
    exact p2R_local_transcendence hana hnot' h2 hDA
  · -- on the physical interval
    intro y₀ h0 h1 hy J hJ hJs c hc G hG R hR hRG
    obtain ⟨c', hc', hP⟩ := hreal J hJ c hc R hR
    have hcb := p2R_ofReal_mem_ball (hJs hc')
    obtain ⟨hana, -, -⟩ := p2R_physical_holomorphic h0 h1 G hG
    have hEq : p2R_germAt c' R = p2R_germAt c' (p2R_sum G) :=
      p2I_aux_germ_congr (p2R_eventually_eq_of_real hJ hc' hP.1 (hana _ hcb) hRG)
    have hDA := (p2I_aux_Pt_iff hP.1).mp hP
    rw [hEq] at hDA
    exact p2R_physical_germ_transcendental h0 h1 hy G hG c' hcb hDA
  · -- the pressure
    intro y₀ h0 h1 hy Ψ hΨ J hJ hJs c hc R hR hRΨ
    obtain ⟨c', hc', hP⟩ := hreal J hJ c hc R hR
    set f : ℂ → ℂ := p2R_sum (p2Q_calF ℂ (y₀ : ℂ)) with hf
    have hFmem : p2Q_calF ℂ (y₀ : ℂ) ∈
        ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧) := Set.mem_insert _ _
    obtain ⟨hana, -, -⟩ := p2R_physical_holomorphic h0 h1 _ hFmem
    have hval : ∀ ξ ∈ J, (Ψ ξ : ℂ) = p2R_elementaryC y₀ ξ - f ξ := by
      intro ξ hξ
      obtain ⟨h, hh, hξh⟩ := (p2R_pressure_coordinate h0 h1).2 ξ (hJs hξ)
      rw [p2R_elementaryC_ofReal h1 (hJs hξ).1]
      rw [hξh, hΨ h hh]
      exact ((p2R_pressure_coordinate h0 h1).1 h hh.ne').2
    have hcb := p2R_ofReal_mem_ball (hJs hc')
    have hfc := hana _ hcb
    have hec := (p2R_elementaryC_analytic y₀ (hJs hc').1).1
    have hAn : AnalyticAt ℂ (fun z ↦ p2R_elementaryC y₀ z - f z) (c' : ℂ) := hec.sub hfc
    have hEq : p2R_germAt c' R = p2R_germAt c' fun z ↦ p2R_elementaryC y₀ z - f z :=
      p2I_aux_germ_congr (p2R_eventually_eq_of_real hJ hc' hP.1 hAn
        fun ξ hξ ↦ (hRΨ ξ hξ).trans (hval ξ hξ))
    have hDA := (p2I_aux_Pt_iff hP.1).mp hP
    rw [hEq] at hDA
    refine p2R_physical_germ_transcendental h0 h1 hy _ hFmem c' hcb ?_
    have h2 : p2R_taylor c' (fun z ↦ p2R_elementaryC y₀ z - f z) =
        p2R_taylor c' (p2R_elementaryC y₀) - p2R_taylor c' f := p2R_taylor_sub hec hfc
    have h3 : p2R_germAt c' f = p2R_germAt c' (p2R_elementaryC y₀) -
        p2R_germAt c' fun z ↦ p2R_elementaryC y₀ z - f z := by
      rw [p2R_germAt, p2R_germAt, p2R_germAt, h2, map_sub, sub_sub_cancel]
    rw [h3]
    exact p2R_DA_sub (p2R_rat_stable _) ((p2R_elementary_ADE h1).2 c' (hJs hc').1) hDA

end Ising3D
